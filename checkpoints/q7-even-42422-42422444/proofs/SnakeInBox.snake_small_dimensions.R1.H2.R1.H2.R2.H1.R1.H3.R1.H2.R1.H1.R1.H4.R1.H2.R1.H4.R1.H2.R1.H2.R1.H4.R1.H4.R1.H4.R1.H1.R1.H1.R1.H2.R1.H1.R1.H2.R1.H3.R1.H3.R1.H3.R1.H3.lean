import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s36284 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342661) (lf 90117) (lf 90117)) (node (lf 1318945) (lf 981884780365135896) (lf 1318945) (lf 1318945)) (node (lf 127007486189767) (lf 981901273039814740) (lf 127007486189767) (lf 127007486189767)) (node (lf 6913040483) (lf 7674755344256643710998) (lf 6913040483) (lf 6913040483))) (node (node (lf 79174032212100) (lf 3342703) (lf 79174032212100) (lf 79174032212100)) (node (lf 57727649128457) (lf 8412616103305648078876) (lf 57727649128457) (lf 57727649128457)) (node (lf 59928551710789) (lf 8191029983444245594120) (lf 59928551710789) (lf 59928551710789)) (node (lf 13355938164705535279146) (lf 8191327236412815376420) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 9731940489) (lf 109960223064104) (lf 9731940489) (lf 9731940489)) (node (lf 16040452263) (lf 1035944469373550632) (lf 16040452263) (lf 16040452263)) (node (lf 5704933443) (lf 5903624713299868942348) (lf 5704933443) (lf 5704933443)) (node (lf 991349) (lf 936857586492899398) (lf 991349) (lf 991349))) (node (node (lf 10404098780955983101962) (lf 1035944471588290644) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12819308705) (lf 8412634131997808754742) (lf 12819308705) (lf 12819308705)) (node (lf 16644776148) (lf 7969669061156398088212) (lf 16644776148) (lf 16644776148)) (lf 3260687))) (node (node (node (lf 1204359) (lf 3490125) (lf 1204359) (lf 1204359)) (node (lf 11476983971) (lf 116554004594712) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964745) (lf 1053962166686400598) (lf 48933166964745) (lf 48933166964745)) (node (lf 107598678076773038304280644) (lf 8191327230915257237530) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 1026906483659030556) (lf 1417261) (lf 1417261)) (node (lf 121510062301381) (lf 7674584199774221926408) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742765) (lf 1071957877524906022) (lf 7315742765) (lf 7315742765))) (node (node (lf 10403094675) (lf 136347495235595) (lf 10403094675) (lf 10403094675)) (node (lf 3691405331) (lf 1117019159478976552) (lf 3691405331) (lf 3691405331)) (node (lf 102762974726248130400632900) (lf 6051207673089068548108) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 136356019617974) (lf 7453376422963449479230) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 15944730714125) (lf 136348770959446) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 8486529194683838267446) (lf 15235326147) (lf 15235326147)) (node (lf 999920078253867210) (lf 7305793440084505690132) (lf 999920078253867210) (lf 999920078253867210)) (lf 3277083))) (node (node (node (lf 2483134469) (lf 3359067) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565637) (lf 1117018059967332376) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912455614601) (lf 9150639029324633423974) (lf 114912455614601) (lf 114912455614601)) (node (lf 61029808136231) (lf 101165808025632) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 385035) (lf 85770966892568) (lf 385035) (lf 385035)) (node (lf 130304007577771) (lf 954857684640038952) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449747535) (lf 828759097586614280) (lf 7449747535) (lf 7449747535)) (node (lf 7449960527) (lf 7305703380186586021930) (lf 7449960527) (lf 7449960527))) (node (node (lf 14295408773) (lf 900819990092513334) (lf 14295408773) (lf 14295408773)) (node (lf 135802102669463) (lf 8043699245025388494892) (lf 135802102669463) (lf 135802102669463)) (node (lf 990910679573102740) (lf 7305631306099873546252) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1941725) (lf 909835983359918150) (lf 1941725) (lf 1941725))) (node (node (lf 121506572230797) (lf 85764591550488) (lf 121506572230797) (lf 121506572230797)) (node (lf 97926090784102505085681668) (lf 1026930672914841672) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14832853205) (lf 828750302432985110) (lf 14832853205) (lf 14832853205)) (lf 3408169))) (node (node (node (lf 188423) (lf 3457381) (lf 188423) (lf 188423)) (node (lf 127005875298467) (lf 7527046286976412385308) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 7231790284410349322248) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 57731273498697) (lf 747687705076613156) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1695879) (lf 136348770959384) (lf 1695879) (lf 1695879)) (node (lf 4228259887) (lf 954873077803057192) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 7969876220142187741192) (lf 16040845519) (lf 16040845519)) (node (lf 15973843152) (lf 7969876242132420296752) (lf 15973843152) (lf 15973843152))) (node (node (lf 100066162565254) (lf 1035937874518523976) (lf 100066162565254) (lf 100066162565254)) (node (lf 1392794) (lf 8412697176895033917484) (lf 1392794) (lf 1392794)) (node (lf 66526426882121) (lf 909828289194442764) (lf 66526426882121) (lf 66526426882121)) (lf 3383707)) (node (node (lf 4228112411) (lf 126450682626072) (lf 4228112411) (lf 4228112411)) (node (lf 125908377182341) (lf 8634031101774372962380) (lf 125908377182341) (lf 125908377182341)) (node (lf 14967062734) (lf 882806692101259286) (lf 14967062734) (lf 14967062734)) (lf 3309873)))) (node (node (node (node (lf 155659) (lf 3260743) (lf 155659) (lf 155659)) (node (lf 2214797329) (lf 954873077803057176) (lf 2214797329) (lf 2214797329)) (node (lf 1035937878814244998) (lf 1117009263874195540) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15772459235) (lf 8191327228716233981974) (lf 15772459235) (lf 15772459235))) (node (node (lf 109960827576454) (lf 3506547) (lf 109960827576454) (lf 109960827576454)) (node (lf 58827026571307) (lf 918820091662532636) (lf 58827026571307) (lf 58827026571307)) (node (lf 59928551661581) (lf 6051252706886319079432) (lf 59928551661581) (lf 59928551661581)) (node (lf 131407411962059) (lf 828755801064947750) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10805715081) (lf 112155286634507) (lf 10805715081) (lf 10805715081)) (node (lf 26941055115281) (lf 125351037157416) (lf 26941055115281) (lf 26941055115281)) (node (lf 5839151123) (lf 6493920523659648335884) (lf 5839151123) (lf 5839151123)) (node (lf 991351) (lf 1071965575314260038) (lf 991351) (lf 991351))) (node (node (lf 10671595675) (lf 1053958868151468043) (lf 10671595675) (lf 10671595675)) (node (lf 12752191664) (lf 8486457137089800208438) (lf 12752191664) (lf 12752191664)) (node (lf 1794139) (lf 7969687075554907602964) (lf 1794139) (lf 1794139)) (lf 3227925))) (node (node (node (lf 1335435) (lf 3244369) (lf 1335435) (lf 1335435)) (node (lf 1351717) (lf 1117009263874179096) (lf 1351717) (lf 1351717)) (node (lf 57730333745221) (lf 1117018059967332438) (lf 57730333745221) (lf 57730333745221)) (node (lf 107598678076773038304034852) (lf 738678306798600224) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 112709673787525) (lf 3506557) (lf 112709673787525) (lf 112709673787525)) (node (lf 24741897609229) (lf 8412697168098940895260) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 6272640657369000624136) (lf 121509793800333) (lf 121509793800333)) (node (lf 1941739) (lf 882796793409601574) (lf 1941739) (lf 1941739))) (node (node (lf 14161240211) (lf 918828887084204043) (lf 14161240211) (lf 14161240211)) (node (lf 12349374612) (lf 8043600165833586163756) (lf 12349374612) (lf 12349374612)) (node (lf 119311307530389) (lf 7305586270103599759372) (lf 119311307530389) (lf 119311307530389)) (node (lf 1693419988264583256) (lf 7674737355146901635140) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 33537319477261) (lf 1117012563415990362) (lf 33537319477261) (lf 33537319477261)) (node (lf 14161633475) (lf 9150639002936354357302) (lf 14161633475) (lf 14161633475)) (node (lf 999919527894007962) (lf 7969885233938512265236) (lf 999919527894007962) (lf 999919527894007962)) (lf 3490077))) (node (node (node (lf 9463472261) (lf 3490139) (lf 9463472261) (lf 9463472261)) (node (lf 25841275035683) (lf 774704900767809564) (lf 25841275035683) (lf 25841275035683)) (node (lf 119310502109321) (lf 972859990736568342) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407143526567) (lf 7674728328156437577760) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647215) (lf 2684551179) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 1035922479140667432) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989319) (lf 855785093397463048) (lf 6375989319) (lf 6375989319)) (node (lf 13503516619794991923246) (lf 7969876238833885413418) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 30238650343447) (lf 100061329932299) (lf 30238650343447) (lf 30238650343447)) (node (lf 1107989974287311014) (lf 9150503889449974857772) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 52232641372183) (lf 7969732107153134878732) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640652350) (lf 8191327255104513048646) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 121506572181645) (lf 954848888546885656) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111478853827) (lf 8634058121173113978952) (lf 117111478853827) (lf 117111478853827)) (node (lf 14832803997) (lf 8191075027137100775446) (lf 14832803997) (lf 14832803997)) (lf 3195179))) (node (node (node (lf 1237127) (lf 3408231) (lf 1237127) (lf 1237127)) (node (lf 1035927981061849222) (lf 8412490002516081475612) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314784459) (lf 8191020976244990836744) (lf 129207314784459) (lf 129207314784459)) (node (lf 57731273269289) (lf 7969786163542802956324) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 7600842271574581133446) (lf 900805696441352220) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468971) (lf 1053952271081603112) (lf 7449468971) (lf 7449468971)) (node (lf 5436448785) (lf 8191246156226359771144) (lf 5436448785) (lf 5436448785)) (node (lf 15839396016) (lf 7969885249331675054128) (lf 15839396016) (lf 15839396016))) (node (node (lf 48929945346069) (lf 954875280248963148) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564735) (lf 8486529189186280128556) (lf 1564735) (lf 1564735)) (node (lf 8120901717) (lf 7305793435686459179020) (lf 8120901717) (lf 8120901717)) (lf 3260681)) (node (node (lf 6375858207) (lf 900814488306286616) (lf 6375858207) (lf 6375858207)) (node (lf 8412670170696942895236) (lf 1053954470104973388) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 14966964382) (lf 999900282413105174) (lf 14966964382) (lf 14966964382)) (lf 3522871)))) (node (node (node (node (lf 548883) (lf 3162443) (lf 548883) (lf 548883)) (node (lf 88521290514576) (lf 1053952271081603096) (lf 88521290514576) (lf 88521290514576)) (node (lf 44535120453701) (lf 9150566961834990714964) (lf 44535120453701) (lf 44535120453701)) (node (lf 15504007363) (lf 7231844337501482516506) (lf 15504007363) (lf 15504007363))) (node (node (lf 352267) (lf 3424633) (lf 352267) (lf 352267)) (node (lf 10994736874783047434250) (lf 8633995046589074866204) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 100344827939107644646129676) (lf 7231844327605877866504) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1071986469458690250) (lf 855785095410728998) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14027071633) (lf 5771689995) (lf 14027071633) (lf 14027071633)) (node (lf 1369121227842846736) (lf 1026940568519524392) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14295916739) (lf 7305577262904345001996) (lf 14295916739) (lf 14295916739)) (node (lf 974951) (lf 972891881070067792) (lf 974951) (lf 974951))) (node (node (lf 10671579283) (lf 119855827861590) (lf 10671579283) (lf 10671579283)) (node (lf 1597507) (lf 1026920777310191670) (lf 1597507) (lf 1597507)) (node (lf 12765570287955624935450) (lf 8191075026037589147668) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3277079))) (node (node (node (lf 1597603) (lf 3391829) (lf 1597603) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 128649974693912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852041) (lf 8486529214475047567450) (lf 48933703852041) (lf 48933703852041)) (node (lf 129757741858980) (lf 7305658338692754096160) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 112711552966797) (lf 3408255) (lf 112711552966797) (lf 112711552966797)) (node (lf 59926672416781) (lf 8486529180390187106332) (lf 59926672416781) (lf 59926672416781)) (node (lf 8707800064226900869260) (lf 7305658325498614562824) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941733) (lf 891803992664358950) (lf 1941733) (lf 1941733))) (node (node (lf 46731190542357) (lf 1026915279751708683) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638307680279) (lf 7822320301741961707564) (lf 34638307680279) (lf 34638307680279)) (node (lf 121510599237829) (lf 8191029985643268849676) (lf 121510599237829) (lf 121510599237829)) (node (lf 16712122552) (lf 7969903274725300846660) (lf 16712122552) (lf 16712122552))) (node (node (lf 85837127663781805736280076) (lf 1117018059967332363) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 55530505150531) (lf 8633995070778330677320) (lf 55530505150531) (lf 55530505150531)) (node (lf 6241869901) (lf 936830093333495828) (lf 6241869901) (lf 6241869901)) (lf 3195173))) (node (node (node (lf 10000375941) (lf 3408225) (lf 10000375941) (lf 10000375941)) (node (lf 56628540153895) (lf 954848888546983964) (lf 56628540153895) (lf 56628540153895)) (node (lf 936859236700815496) (lf 6124949611188743929864) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407143297191) (lf 7969885240535582031904) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302673) (lf 116557292929048) (lf 1302673) (lf 1302673)) (node (lf 792728653582860428) (lf 954863182198259752) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027448519) (lf 936849886690279432) (lf 14027448519) (lf 14027448519)) (node (lf 16040911055) (lf 8191264189316566958122) (lf 16040911055) (lf 16040911055))) (node (node (lf 84022336846697872777953286) (lf 1035927976698888203) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1515703) (lf 8486457131592242069548) (lf 1515703) (lf 1515703)) (node (lf 1777753) (lf 7305658327697637818380) (lf 1777753) (lf 1777753)) (node (lf 3195139) (lf 8191327257303536304202) (lf 3195139) (lf 3195139))) (node (node (lf 990878240020267148) (lf 94560953106456) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182403) (lf 9150611991234194735176) (lf 125908377182403) (lf 125908377182403)) (node (lf 6376087639) (lf 8191093041535610290198) (lf 6376087639) (lf 6376087639)) (lf 3375405))) (node (node (node (lf 40133852209157) (lf 3359083) (lf 40133852209157) (lf 40133852209157)) (node (lf 22542605918217) (lf 7379517370382741323804) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634004080183119200394) (lf 6051207670890045292552) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66527500509225) (lf 7969849213937586257956) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3288473613) (lf 1026906483658555403) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 981896874993221672) (lf 11879702699) (lf 11879702699)) (node (lf 14027432137) (lf 8191291192222633558024) (lf 14027432137) (lf 14027432137)) (node (lf 974899) (lf 891817192172601406) (lf 974899) (lf 974899))) (node (node (lf 18143619751945) (lf 1053954470104891399) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564855) (lf 9150620983040286703660) (lf 1564855) (lf 1564855)) (node (lf 66526426865689) (lf 7969885229540465754124) (lf 66526426865689) (lf 66526426865689)) (lf 3195149)) (node (node (lf 14966595743) (lf 981879282806915096) (lf 14966595743) (lf 14966595743)) (node (lf 47834058006599) (lf 8634058123372137234508) (lf 47834058006599) (lf 47834058006599)) (node (lf 6376005665) (lf 7453367393773962166294) (lf 6376005665) (lf 6376005665)) (lf 3244351)))) (node (node (node (node (lf 1138821) (lf 3375437) (lf 1138821) (lf 1138821)) (node (lf 2886000675) (lf 1026932871938015256) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852103) (lf 9150621005030519259220) (lf 48933703852103) (lf 48933703852103)) (node (lf 8634112179769926238370) (lf 7305793443383040573466) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1400971) (lf 3539321) (lf 1400971) (lf 1400971)) (node (lf 11745452195) (lf 8486457122796149047324) (lf 11745452195) (lf 11745452195)) (node (lf 121509793849541) (lf 720650714149552136) (lf 121509793849541) (lf 121509793849541)) (node (lf 1071985919098699946) (lf 936849888703545382) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1543675923) (lf 125351036780555) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 1035953265466703912) (lf 11879686289) (lf 11879686289)) (node (lf 981901281160872082) (lf 8191020978444014092300) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 7986667575) (lf 118759604682840) (lf 7986667575) (lf 7986667575))) (node (node (lf 1286173) (lf 128651921014870) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 8412697182392592056374) (lf 5033746499) (lf 5033746499)) (node (lf 122610379350171) (lf 747678908983590932) (lf 122610379350171) (lf 122610379350171)) (lf 3522841))) (node (node (node (lf 1409359877) (lf 3539285) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 1053962166686400536) (lf 125905692565667) (lf 125905692565667)) (node (lf 114912455614661) (lf 9150621008329054142554) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 792721502327144480) (lf 1892455) (lf 1892455))) (node (node (lf 7527046286980775231620) (lf 9059893259) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90673421238057828838834188) (lf 9150638988642703196188) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1695823) (lf 747672311913824264) (lf 1695823) (lf 1695823)) (node (lf 15906676909) (lf 8191327237512327004198) (lf 15906676909) (lf 15906676909))) (node (node (lf 117108525670547) (lf 1053936880133685292) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091751) (lf 8486403088396713525292) (lf 105015777091751) (lf 105015777091751)) (node (lf 990910679573217476) (lf 7453178237092054122508) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 893021) (lf 972885278631592004) (lf 893021) (lf 893021))) (node (node (lf 88521223397517) (lf 1117021358502264839) (lf 88521223397517) (lf 88521223397517)) (node (lf 55531042054213) (lf 8486457146985404858440) (lf 55531042054213) (lf 55531042054213)) (node (lf 761885) (lf 6125012669280108625942) (lf 761885) (lf 761885)) (lf 3227943))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (node (lf 88859811084653856798556166) (lf 1035913683047612444) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1663051) (lf 630578721601978376) (lf 1663051) (lf 1663051)) (node (lf 1071983720075411622) (lf 828753601907441700) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433739) (lf 126450682494987) (lf 1433739) (lf 1433739)) (node (lf 1062946280693858444) (lf 1035927976698888232) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972619) (lf 1071957875511640072) (lf 14966972619) (lf 14966972619)) (node (lf 16040960209) (lf 972878686393663536) (lf 16040960209) (lf 16040960209))) (node (node (lf 100615985488019) (lf 954873081225707592) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819194011) (lf 1026915279752052780) (lf 12819194011) (lf 12819194011)) (node (lf 48934106603545) (lf 765688909446594572) (lf 48934106603545) (lf 48934106603545)) (node (lf 3350935) (lf 999917871512141912) (lf 3350935) (lf 3350935))) (node (node (lf 2214846487) (lf 116553870016536) (lf 2214846487) (lf 2214846487)) (node (lf 117111478853765) (lf 954875276960628812) (lf 117111478853765) (lf 117111478853765)) (node (lf 778319) (lf 7969741119849947774998) (lf 778319) (lf 778319)) (lf 3522861))) (node (node (node (lf 79791760533807327459983364) (lf 3539307) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112241161) (lf 9150404801462079504412) (lf 57727112241161) (lf 57727112241161)) (node (lf 1679437) (lf 7231799291609604079624) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 891802893152731172) (lf 1925227) (lf 1925227))) (node (node (lf 5435957257) (lf 1116978477548142603) (lf 5435957257) (lf 5435957257)) (node (lf 11745452199) (lf 1117004865827602472) (lf 11745452199) (lf 11745452199)) (node (lf 941365585509941392) (lf 8781623031379431981064) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023651) (lf 909834889216999492) (lf 2023651) (lf 2023651))) (node (node (lf 10330573015638421454868) (lf 1117004865827602443) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12819292319) (lf 8486403093894271664182) (lf 12819292319) (lf 12819292319)) (node (lf 66526426767385) (lf 8191327223218675843084) (lf 66526426767385) (lf 66526426767385)) (lf 3326221)) (node (node (lf 12819095703) (lf 1116987273641295896) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 9150611993433217990732) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585318752055590944) (lf 7674737329858134196246) (lf 1585318752055590944) (lf 1585318752055590944)) (lf 3547567))))) (node (node (node (node (node (lf 155653) (lf 3162439) (lf 155653) (lf 155653)) (node (lf 2214846493) (lf 1026920777309929496) (lf 2214846493) (lf 2214846493)) (node (lf 127007486173379) (lf 1026937269984608340) (lf 127007486173379) (lf 127007486173379)) (node (lf 7181475939) (lf 8191264178321450680342) (lf 7181475939) (lf 7181475939))) (node (node (lf 900799099506311300) (lf 3482023) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10920940892388331929636) (lf 8486403079600620503068) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 42336231399437) (lf 675614717875765256) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355929156955920744490) (lf 972867686445547556) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 10805715085) (lf 109955994943499) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 1053958868151468072) (lf 16040583343) (lf 16040583343)) (node (lf 5704933395) (lf 6051198665889813790732) (lf 5704933395) (lf 5704933395)) (node (lf 958565) (lf 972886383511928902) (lf 958565) (lf 958565))) (node (node (lf 85232590831888008332066826) (lf 1035944469373550603) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819243169) (lf 8633995060882726027318) (lf 12819243169) (lf 12819243169)) (node (lf 136354006204616) (lf 8191029990041315360788) (lf 136354006204616) (lf 136354006204616)) (lf 3293455))) (node (node (node (lf 1335431) (lf 3539277) (lf 1335431) (lf 1335431)) (node (lf 15235080355) (lf 1026937269984591896) (lf 15235080355) (lf 15235080355)) (node (lf 57729259986953) (lf 1117012562409111638) (lf 57729259986953) (lf 57729259986953)) (node (lf 107598678076773038304280612) (lf 6125057710773940551712) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 1035913683047989276) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724033677) (lf 7969732104954111623176) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315693645) (lf 7305793449980110340134) (lf 7315693645) (lf 7315693645))) (node (node (lf 14161191059) (lf 900814492534374444) (lf 14161191059) (lf 14161191059)) (node (lf 12416491669) (lf 7379517379178834346028) (lf 12416491669) (lf 12416491669)) (node (lf 102762974726248130400632852) (lf 6124994649384040972300) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 7674737351848366751806) (lf 2039929) (lf 2039929))) (node (node (lf 33537051025421) (lf 1026940568519524363) (lf 33537051025421) (lf 33537051025421)) (node (lf 13624729795) (lf 8634103147273783115830) (lf 13624729795) (lf 13624729795)) (node (lf 999920078253867162) (lf 7969876226739257507860) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293467))) (node (node (node (lf 4630618117) (lf 3391835) (lf 4630618117) (lf 4630618117)) (node (lf 15369281669) (lf 1053968763756265496) (lf 15369281669) (lf 15369281669)) (node (lf 119310502125705) (lf 630578722474393608) (lf 119310502125705) (lf 119310502125705)) (node (lf 108203214782563847118798886) (lf 1071957877122252832) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 385031) (lf 85763786211339) (lf 385031) (lf 385031)) (node (lf 95119232770189) (lf 94563771711528) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214727) (lf 7231916385199915925512) (lf 5302214727) (lf 5302214727)) (node (lf 7449960495) (lf 7969786166841337839658) (lf 7449960495) (lf 7449960495))) (node (node (lf 954848892909928580) (lf 954863185621057590) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642742935) (lf 8412634126500250615852) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232775721031) (lf 7969714092754625363980) (lf 52232775721031) (lf 52232775721031)) (node (lf 1933532) (lf 7969930297422576746566) (lf 1933532) (lf 1933532))) (node (node (lf 88521223348365) (lf 774704900767711256) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681079912863791333380) (lf 1035937872303800392) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 14832853197) (lf 7305631311597431685142) (lf 14832853197) (lf 14832853197)) (lf 3457321))) (node (node (node (lf 319495) (lf 3506533) (lf 319495) (lf 319495)) (node (lf 127005875364007) (lf 7822194192156302082076) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291179273090748661770) (lf 7305577260705321746440) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 57731273498665) (lf 7969759141945038684196) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1433759) (lf 85770966990876) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 109956934729768) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 882780300735184904) (lf 1712209) (lf 1712209)) (node (lf 15973843120) (lf 882802290967740464) (lf 15973843120) (lf 15973843120))) (node (node (lf 819742003734659206) (lf 1035937872303685643) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12752076954) (lf 8486484153190006341676) (lf 12752076954) (lf 12752076954)) (node (lf 48934106505241) (lf 936849886958714892) (lf 48934106505241) (lf 48934106505241)) (lf 3178761)) (node (node (lf 6375596059) (lf 128649974317080) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172896167502018) (lf 9150539935839179931724) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 122610177917086) (lf 891813891356016662) (lf 122610177917086) (lf 122610177917086)) (lf 3326257)))) (node (node (node (node (lf 286731) (lf 3293511) (lf 286731) (lf 286731)) (node (lf 10625473221738958618640) (lf 109956934729752) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 1035941177416278150) (lf 8412697198885266473044) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15369789635) (lf 972859989864153110) (lf 15369789635) (lf 15369789635))) (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 58826892337187) (lf 8043699236229295472668) (lf 58826892337187) (lf 58826892337187)) (node (lf 100344827939109294114947140) (lf 6125039683181291503624) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131407411962027) (lf 828759099599880230) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 11879456905) (lf 116557292929064) (lf 11879456905) (lf 11879456905)) (node (lf 11215841098488869093392) (lf 126450683002920) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107586627) (lf 828743704692031500) (lf 6107586627) (lf 6107586627)) (node (lf 8121147495) (lf 936859785516154954) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537361555) (lf 1117009264881107028) (lf 10537361555) (lf 10537361555)) (node (lf 12752191648) (lf 8634031089679745056822) (lf 12752191648) (lf 12752191648)) (node (lf 52232909840411) (lf 6493974571253223391252) (lf 52232909840411) (lf 52232909840411)) (lf 3162391))) (node (node (node (lf 1597579) (lf 3293521) (lf 1597579) (lf 1597579)) (node (lf 55528088969251) (lf 119852807929880) (lf 55528088969251) (lf 55528088969251)) (node (lf 48933166948361) (lf 1053968763756265558) (lf 48933166948361) (lf 48933166948361)) (node (lf 125909316706469) (lf 6494001599448057430048) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112710479126669) (lf 3539325) (lf 112710479126669) (lf 112710479126669)) (node (lf 33538124898317) (lf 8486484144393913319452) (lf 33538124898317) (lf 33538124898317)) (node (lf 130305886822541) (lf 6494001586253917896712) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726117) (lf 7674737338654227218470) (lf 15906726117) (lf 15906726117))) (node (node (lf 945840594210685075) (lf 918828891312324652) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1343636) (lf 8412535047308448284716) (lf 1343636) (lf 1343636)) (node (lf 121510330785989) (lf 7453160222693544607756) (lf 121510330785989) (lf 121510330785989)) (node (lf 1693419988130267224) (lf 7969885260326791331908) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 33537050976269) (lf 1117012562409111563) (lf 33537050976269) (lf 33537050976269)) (node (lf 15235375299) (lf 7822338331533634011208) (lf 15235375299) (lf 15235375299)) (node (lf 1810525) (lf 891794097059708948) (lf 1810525) (lf 1810525)) (lf 3522845))) (node (node (node (lf 10000343173) (lf 3539291) (lf 10000343173) (lf 10000343173)) (node (lf 30239321546787) (lf 819740897712603164) (lf 30239321546787) (lf 30239321546787)) (node (lf 119311039013001) (lf 101166210785318) (lf 119311039013001) (lf 119311039013001)) (node (lf 127008828350631) (lf 7969876233336327274528) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81605370723245044590002182) (lf 100064618266648) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577765) (lf 1053936877918584872) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731143) (lf 882806691161735176) (lf 7449731143) (lf 7449731143)) (node (lf 16040943847) (lf 7453376411968333201450) (lf 16040943847) (lf 16040943847))) (node (node (lf 47830836387863) (lf 981884783385329718) (lf 47830836387863) (lf 47830836387863)) (node (lf 1107989974287310998) (lf 954857684774584364) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 103367511432038939215151174) (lf 8191093036038052151308) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 210014640521278) (lf 972886378143219782) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 720662262378037388) (lf 85767678558232) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907571876035) (lf 9150566955237920948296) (lf 125907571876035) (lf 125907571876035)) (node (lf 14832738461) (lf 720658410730946582) (lf 14832738461) (lf 14832738461)) (lf 3244331))) (node (node (node (lf 1368199) (lf 3457383) (lf 1368199) (lf 1368199)) (node (lf 1035927981531652230) (lf 8486276978811053899804) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 129207314800843) (lf 666607518621007880) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500738633) (lf 792723701350400036) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1187857) (lf 954848891969896476) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 1117002666804314152) (lf 4228243495) (lf 4228243495)) (node (lf 12396576851988690042896) (lf 891787499989942280) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958563) (lf 891809490222497840) (lf 958563) (lf 958563))) (node (node (lf 18143619768329) (lf 1026932871938015243) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228309039) (lf 8634103141776224976940) (lf 4228309039) (lf 4228309039)) (node (lf 5973385241) (lf 7674728317161321299980) (lf 5973385241) (lf 5973385241)) (lf 3293449)) (node (node (lf 10805829787) (lf 918828887084204056) (lf 10805829787) (lf 10805829787)) (node (lf 8412670172895966150788) (lf 1117004865827684428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 122610177917086) (lf 101165136936982) (lf 122610177917086) (lf 122610177917086)) (lf 3244349)))) (node (node (node (node (lf 548899) (lf 3195211) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 1117002666804314136) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 8486529211176512684116) (lf 48933166964805) (lf 48933166964805)) (node (lf 15504007331) (lf 7305631313796454940698) (lf 15504007331) (lf 15504007331))) (node (node (lf 614411) (lf 3449251) (lf 614411) (lf 614411)) (node (lf 11745468587) (lf 9150503880653881835548) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114897932) (lf 7305631303900850290696) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1071986469458690218) (lf 882806693175001126) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14027202705) (lf 119855827861544) (lf 14027202705) (lf 14027202705)) (node (lf 1369121227708629008) (lf 1035947767908483112) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14295916691) (lf 7453151215494289850380) (lf 14295916691) (lf 14295916691)) (node (lf 974935) (lf 114361558171728) (lf 974935) (lf 974935))) (node (node (lf 14698143899) (lf 126452897726550) (lf 14698143899) (lf 14698143899)) (node (lf 4765294659) (lf 1035927976699150390) (lf 4765294659) (lf 4765294659)) (node (lf 12765561280206010400794) (lf 720657311219318804) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3293463))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348921001831055364) (lf 136347495612440) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 57729796874249) (lf 8634103167064992415834) (lf 57729796874249) (lf 57729796874249)) (node (lf 125909249589412) (lf 7969741125347505913888) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 6346382602072256233604) (lf 3441023) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 33538124849165) (lf 8634103132980131954716) (lf 33538124849165) (lf 33538124849165)) (node (lf 8707854109071898132620) (lf 7674593206973476683784) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941709) (lf 7969930279830390702118) (lf 1941709) (lf 1941709))) (node (node (lf 10182728842672787832836) (lf 1026915282369413164) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 34638307581975) (lf 900814489246040108) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510599237781) (lf 675616916899020812) (lf 121510599237781) (lf 121510599237781)) (node (lf 136905708208312) (lf 7969930296323065118788) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 85837127663780156267462668) (lf 1053968763756265483) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 55531042021443) (lf 954873077937373256) (lf 55531042021443) (lf 55531042021443)) (node (lf 6241869853) (lf 972858890352525332) (lf 6241869853) (lf 6241869853)) (lf 3227941))) (node (node (node (lf 11074117765) (lf 3440993) (lf 11074117765) (lf 11074117765)) (node (lf 30239724199971) (lf 85767678656540) (lf 30239724199971) (lf 30239724199971)) (node (lf 972888033719779464) (lf 6493884492663606050824) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 135805189808295) (lf 8191327234213792120864) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433745) (lf 9060401176) (lf 1433745) (lf 1433745)) (node (lf 1062946280693907620) (lf 100061329932328) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966989007) (lf 972878683709308936) (lf 14966989007) (lf 14966989007)) (node (lf 16040911023) (lf 972870984980430890) (lf 16040911023) (lf 16040911023))) (node (node (lf 84023517438318590189256710) (lf 1116992772206690358) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711622839) (lf 8634031084182186917932) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 7969741114352389636108) (lf 5973401685) (lf 5973401685)) (node (lf 3227907) (lf 972888577166475338) (lf 3227907) (lf 3227907))) (node (node (lf 990879889489035404) (lf 100059182333976) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111747322053) (lf 8634112164368642523208) (lf 117111747322053) (lf 117111747322053)) (node (lf 778331) (lf 738672809240461334) (lf 778331) (lf 778331)) (lf 3391789))) (node (node (node (lf 40134926016521) (lf 3391851) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241189) (lf 7527091322972686172188) (lf 57727112241189) (lf 57727112241189)) (node (lf 8634058124478226456714) (lf 6124994647185017716744) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 13282128667113555558440) (lf 7674728330355460833316) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5435957261) (lf 1035913685262712860) (lf 5435957261) (lf 5435957261)) (node (lf 11879702695) (lf 1026932871938015272) (lf 11879702695) (lf 11879702695)) (node (lf 114912724066449) (lf 936823496263729160) (lf 114912724066449) (lf 114912724066449)) (node (lf 811091) (lf 104465953521726) (lf 811091) (lf 811091))) (node (node (lf 48930482233365) (lf 1053954470104891403) (lf 48930482233365) (lf 48930482233365)) (node (lf 1564847) (lf 9150638997438796218412) (lf 1564847) (lf 1564847)) (node (lf 8120901705) (lf 891789699013197836) (lf 8120901705) (lf 8120901705)) (lf 3244301)) (node (node (lf 10671579287) (lf 1026915279751708696) (lf 10671579287) (lf 10671579287)) (node (lf 56630687899719) (lf 9150566957436944203852) (lf 56630687899719) (lf 56630687899719)) (node (lf 5973352481) (lf 7674728322658879438870) (lf 5973352481) (lf 5973352481)) (lf 3277119)))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1204357) (lf 1204357)) (node (lf 11208532131) (lf 1035940071326973976) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874311) (lf 9150639019429028773972) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876069) (lf 7969876230037792391194) (lf 1876069) (lf 1876069))) (node (node (lf 1663115) (lf 3187075) (lf 1663115) (lf 1663115)) (node (lf 15772016811) (lf 8634031075386093895708) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871749) (lf 6125057697579801018376) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941613) (lf 972878685722574886) (lf 1941613) (lf 1941613))) (node (node (lf 1812111379) (lf 126452897726504) (lf 1812111379) (lf 1812111379)) (node (lf 1450157) (lf 1053967664244621352) (lf 1450157) (lf 1450157)) (node (lf 1744981) (lf 666609717644263436) (lf 1744981) (lf 1744981)) (node (lf 16712130791) (lf 122058139566174) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888236565) (lf 136347495612423) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 8486484158687564480566) (lf 13356277955) (lf 13356277955)) (node (lf 121510733373595) (lf 792714905257377812) (lf 121510733373595) (lf 121510733373595)) (lf 3162395))) (node (node (node (lf 2483101701) (lf 3359063) (lf 2483101701) (lf 2483101701)) (node (lf 15369281699) (lf 1117012562409111576) (lf 15369281699) (lf 15369281699)) (node (lf 119310502125765) (lf 9150639022727563657306) (lf 119310502125765) (lf 119310502125765)) (node (lf 61029942616135) (lf 891813892027105312) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 253969) (lf 85770966892555) (lf 253969) (lf 253969)) (node (lf 90673421238059478307602444) (lf 819749693805658152) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 5436465227) (lf 8781397851398063046664) (lf 5436465227) (lf 5436465227)) (node (lf 15906480301) (lf 972868785957175334) (lf 15906480301) (lf 15906480301))) (node (node (lf 14295408787) (lf 1116987273641295879) (lf 14295408787) (lf 14295408787)) (node (lf 105015777091735) (lf 8633977040986658373676) (lf 105015777091735) (lf 105015777091735)) (node (lf 990910679573217428) (lf 7969687071156861091852) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 892989) (lf 8781623064364780814404) (lf 892989) (lf 892989))) (node (node (lf 121506840682651) (lf 1117021359509012586) (lf 121506840682651) (lf 121506840682651)) (node (lf 55531042086981) (lf 8634031099575349706824) (lf 55531042086981) (lf 55531042086981)) (node (lf 6241820749) (lf 7969687076654419230742) (lf 6241820749) (lf 6241820749)) (lf 3260711))) (node (node (node (lf 13221798021) (lf 3375461) (lf 13221798021) (lf 13221798021)) (node (lf 88859811120682653817520134) (lf 1053928081825529884) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829174317131) (lf 6124985639985762959368) (lf 58829174317131) (lf 58829174317131)) (node (lf 1108012517094375590) (lf 7305658340891777351716) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695883) (lf 136347495104519) (lf 1695883) (lf 1695883)) (node (lf 1433647) (lf 1053942375476805672) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 7969849198544423469064) (lf 16040714443) (lf 16040714443)) (node (lf 16040960177) (lf 101166881767472) (lf 16040960177) (lf 16040960177))) (node (node (lf 819742003734659206) (lf 109960223178824) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1556650) (lf 1035922479141011500) (lf 1556650) (lf 1556650)) (node (lf 5973401673) (lf 7969786150348663422988) (lf 5973401673) (lf 5973401673)) (node (lf 3449251) (lf 1071975465952804952) (lf 3449251) (lf 3449251))) (node (node (lf 4228128799) (lf 5771690008) (lf 4228128799) (lf 4228128799)) (node (lf 125907571875973) (lf 8043735291414593568844) (lf 125907571875973) (lf 125907571875973)) (node (lf 778271) (lf 8191102048734865047574) (lf 778271) (lf 778271)) (lf 3178801))) (node (node (node (lf 79791760605864921497911300) (lf 3162479) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 7527172387765978988572) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921925) (lf 7305586267904576503816) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076604459) (lf 7969903257133114802212) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3288604689) (lf 94560953106443) (lf 3288604689) (lf 3288604689)) (node (lf 12819226795) (lf 116554004594728) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 999873891047030792) (lf 1728595) (lf 1728595)) (node (lf 2023635) (lf 936856486981271620) (lf 2023635) (lf 2023635))) (node (node (lf 10330573015638421438472) (lf 116557292945492) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12819292335) (lf 9150485880549023481910) (lf 12819292335) (lf 12819292335)) (node (lf 136903762026697) (lf 972854492306014220) (lf 136903762026697) (lf 136903762026697)) (lf 3162383)) (node (node (lf 14966579351) (lf 918834384642424856) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821732469624815622) (lf 8634112166567665778764) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1585318751787155488) (lf 7969885235038023893014) (lf 1585318751787155488) (lf 1585318751787155488)) (lf 3178821))))) (node (node (node (node (node (lf 286725) (lf 3211591) (lf 286725) (lf 286725)) (node (lf 2214846489) (lf 1116992771199516696) (lf 2214846489) (lf 2214846489)) (node (lf 927851487757353094) (lf 1035944469373567060) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7181492323) (lf 7969930271034297679894) (lf 7181492323) (lf 7181492323))) (node (node (lf 900799099506311300) (lf 3359091) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10920940888539839889416) (lf 9150485866255372320796) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 59928820162629) (lf 5903651732698609958920) (lf 59928820162629) (lf 59928820162629)) (node (lf 131407546245291) (lf 8781623046772594769956) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 11879456909) (lf 112155286634503) (lf 11879456909) (lf 11879456909)) (node (lf 8781505959783715651750) (lf 1117009263874179112) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 6124985642184786214924) (lf 6107619411) (lf 6107619411)) (node (lf 958549) (lf 999907981276201030) (lf 958549) (lf 958549))) (node (node (lf 10404368998033136959498) (lf 1053958868151468039) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12416589985) (lf 9150503894947532996662) (lf 12416589985) (lf 12416589985)) (node (lf 16644776136) (lf 675621314945531924) (lf 16644776136) (lf 16644776136)) (lf 3326223))) (node (node (node (lf 1597575) (lf 3178833) (lf 1597575) (lf 1597575)) (node (lf 15235113123) (lf 1035944469373550616) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874309) (lf 1035953265466703958) (lf 57729796874309) (lf 57729796874309)) (node (lf 107598678058756990325784612) (lf 6493992592248802672672) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 81000833945388945089052676) (lf 3441021) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055131661) (lf 1053928081825906716) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301325) (lf 8191093033839028895752) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693613) (lf 7674728331454972461094) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403111059) (lf 918828887084204039) (lf 10403111059) (lf 10403111059)) (node (lf 1507492) (lf 7527091331768779194412) (lf 1507492) (lf 1507492)) (node (lf 102762974726246480931749908) (lf 828744804203675660) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13872496543863466164312) (lf 891817186803892286) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 18143888187405) (lf 1035947767908483083) (lf 18143888187405) (lf 18143888187405)) (node (lf 14161600707) (lf 9150611981338590085174) (lf 14161600707) (lf 14161600707)) (node (lf 999920078253801626) (lf 882786897804951572) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326235))) (node (node (node (lf 4630683653) (lf 3440987) (lf 4630683653) (lf 4630683653)) (node (lf 1026915284114751620) (lf 1117019159478976536) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013061) (lf 720652914045222924) (lf 119311039013061) (lf 119311039013061)) (node (lf 108203214755541699262988326) (lf 7305766425083811184672) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 385055) (lf 2684551175) (lf 385055) (lf 385055)) (node (lf 130303739125925) (lf 981879282806915112) (lf 130303739125925) (lf 130303739125925)) (node (lf 6375989323) (lf 7969786148149640167432) (lf 6375989323) (lf 6375989323)) (node (lf 7449927759) (lf 936849888971980842) (lf 7449927759) (lf 7449927759))) (node (node (lf 1237015) (lf 954863182198259723) (lf 1237015) (lf 1237015)) (node (lf 135801968320663) (lf 8486421102795223040044) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232775720983) (lf 6125057699778824273932) (lf 52232775720983) (lf 52232775720983)) (node (lf 7449862207) (lf 8191291226307494019142) (lf 7449862207) (lf 7449862207))) (node (node (lf 121506840682645) (lf 900805692213133336) (lf 121506840682645) (lf 121506840682645)) (node (lf 97926681115941660810297348) (lf 1053952271081717832) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14832853149) (lf 7453205264187376533526) (lf 14832853149) (lf 14832853149)) (lf 3522857))) (node (node (node (lf 581639) (lf 3539301) (lf 581639) (lf 581639)) (node (lf 819750800901554310) (lf 774704903586414620) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 99740291233317385788735498) (lf 7674512142180183867400) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66527500755017) (lf 828759099465662500) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1695903) (lf 85764591550475) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 1026930672914726952) (lf 3154468903) (lf 3154468903)) (node (lf 5436465229) (lf 7674737322161552801800) (lf 5436465229) (lf 5436465229)) (node (lf 130857723101360) (lf 7453376415266868084784) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 18143619768341) (lf 1053952273028038728) (lf 18143619768341) (lf 18143619768341)) (node (lf 4094009373) (lf 8634058105779951190060) (lf 4094009373) (lf 4094009373)) (node (lf 66526426882073) (lf 999900281742016524) (lf 66526426882073) (lf 66526426882073)) (lf 3211529)) (node (node (lf 4228112407) (lf 136347495235608) (lf 4228112407) (lf 4228112407)) (node (lf 7822338331541218279556) (lf 981896874993303628) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14967062686) (lf 936849887629803542) (lf 14967062686) (lf 14967062686)) (lf 3359031)))) (node (node (node (node (lf 548875) (lf 3342663) (lf 548875) (lf 548875)) (node (lf 10805829789) (lf 1026930672914726936) (lf 10805829789) (lf 10805829789)) (node (lf 1035941177349128326) (lf 8486484175180238897236) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15369789603) (lf 999881587628425238) (lf 15369789603) (lf 15369789603))) (node (node (lf 106507) (lf 3375481) (lf 106507) (lf 106507)) (node (lf 10994466657705893576714) (lf 8412634117704157593628) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 100344237589254090412032012) (lf 6493974564656153624584) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 131407411765419) (lf 7305703377987562766374) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14026940553) (lf 116553870016523) (lf 14026940553) (lf 14026940553)) (node (lf 11215841098488869093392) (lf 128649974693928) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6107586579) (lf 7010429357724455305228) (lf 6107586579) (lf 6107586579)) (node (lf 8121147479) (lf 999910180299456586) (lf 8121147479) (lf 8121147479))) (node (node (lf 120407060603027) (lf 1117009263874179083) (lf 120407060603027) (lf 120407060603027)) (node (lf 12752126112) (lf 9150539923744552026166) (lf 12752126112) (lf 12752126112)) (node (lf 12765570287955625001034) (lf 7305631310497920057364) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3211543))) (node (node (node (lf 1335443) (lf 3342673) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 125351037157400) (lf 55528357437477) (lf 55528357437477)) (node (lf 57729259970569) (lf 1117019159478976598) (lf 57729259970569) (lf 57729259970569)) (node (lf 130307497435301) (lf 828753601639006240) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112711552868493) (lf 3359103) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055082509) (lf 8634058096983858167836) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 828753600028393480) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726093) (lf 7969885243834116915238) (lf 15906726093) (lf 15906726093))) (node (node (lf 1220629) (lf 954857684640038923) (lf 1220629) (lf 1220629)) (node (lf 12349374612) (lf 9150404810258172526636) (lf 12349374612) (lf 12349374612)) (node (lf 121510330785941) (lf 7674521151578461880332) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905775325369) (lf 8191246189211708604484) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 85837127537679366701088780) (lf 1035953265466703883) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1613893) (lf 8412634141893413404744) (lf 1613893) (lf 1613893)) (node (lf 761947) (lf 7674755343157132083220) (lf 761947) (lf 761947)) (lf 3244321))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 30239724216359) (lf 900805692213231644) (lf 30239724216359) (lf 30239724216359)) (node (lf 972891882211819716) (lf 5460866824533992112136) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 135805726941383) (lf 882793494874718240) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187979) (lf 109960223064088) (lf 1187979) (lf 1187979)) (node (lf 130304007577741) (lf 1116987273641295912) (lf 130304007577741) (lf 130304007577741)) (node (lf 7449862223) (lf 891813890416492552) (lf 7449862223) (lf 7449862223)) (node (lf 16040943823) (lf 7674737340853250474026) (lf 16040943823) (lf 16040943823))) (node (node (lf 47832447000599) (lf 1026920777309929483) (lf 47832447000599) (lf 47832447000599)) (node (lf 1107986675685179542) (lf 8043735273822407524396) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 103367511432038939215151126) (lf 6494001588452941152268) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162371) (lf 999907975907491910) (lf 3162371) (lf 3162371))) (node (node (lf 990879889489084564) (lf 1026906483658555416) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 117111747289283) (lf 8486529204579442917448) (lf 117111747289283) (lf 117111747289283)) (node (lf 995415378645057692) (lf 6125057705276382412822) (lf 995415378645057692) (lf 995415378645057692)) (lf 3309867))) (node (node (node (lf 1630343) (lf 3309929) (lf 1630343) (lf 1630343)) (node (lf 8486322024707295297670) (lf 8633850931400998748188) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129207314768067) (lf 5682272789415183171592) (lf 129207314768067) (lf 129207314768067)) (node (lf 66527500738601) (lf 855785095276511268) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1140957193) (lf 981870489734168604) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 954875276826345512) (lf 7449468967) (lf 7449468967)) (node (lf 14027448525) (lf 7969903241739952013320) (lf 14027448525) (lf 14027448525)) (node (lf 974947) (lf 8191327243009885143088) (lf 974947) (lf 974947))) (node (node (lf 48930482233367) (lf 1026932874555457612) (lf 48930482233367) (lf 48930482233367)) (node (lf 4228309023) (lf 9150611975841031946284) (lf 4228309023) (lf 4228309023)) (node (lf 66526426865737) (lf 7969876222341210996748) (lf 66526426865737) (lf 66526426865737)) (lf 3326217)) (node (node (lf 10805829783) (lf 954857684640038936) (lf 10805829783) (lf 10805829783)) (node (lf 8412670172896167501956) (lf 8412697194487219961932) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 6376071249) (lf 1071957876451164182) (lf 6376071249) (lf 6376071249)) (lf 3277117)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 954875276826345496) (lf 2617548835) (lf 2617548835)) (node (lf 57729259987013) (lf 8634103163766457532500) (lf 57729259987013) (lf 57729259987013)) (node (lf 15772442819) (lf 7969714100451206758426) (lf 15772442819) (lf 15772442819))) (node (node (lf 1155211) (lf 3473785) (lf 1155211) (lf 1155211)) (node (lf 11611234467) (lf 8043735265026314502172) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082885) (lf 7969714090555602108424) (lf 114912724082885) (lf 114912724082885)) (node (lf 1071986469458493610) (lf 891813892429758502) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7674638256168252833928) (lf 125351036780551) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879702701) (lf 1053962166686400552) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 7674512144379207122956) (lf 14698569923) (lf 14698569923)) (node (lf 974903) (lf 1071971072872398928) (lf 974903) (lf 974903))) (node (node (lf 14698111123) (lf 126450683002891) (lf 14698111123) (lf 14698111123)) (node (lf 5033730115) (lf 1053942375477067830) (lf 5033730115) (lf 5033730115)) (node (lf 12765570287405265141786) (lf 6494001592850987663380) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326231))) (node (node (node (lf 1089541) (lf 3473749) (lf 1089541) (lf 1089541)) (node (lf 10773348923201055662084) (lf 1026940568519524376) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 57730333745161) (lf 9150612001129799385178) (lf 57730333745161) (lf 57730333745161)) (node (lf 1062975421309026468) (lf 747685506053357600) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 7526974222789667537028) (lf 3473791) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90673421238059478307651620) (lf 9150611967044938924060) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854107422429315212) (lf 7969741112153366380552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941677) (lf 8191291208715307974694) (lf 1941677) (lf 1941677))) (node (node (lf 83418980732527781374738436) (lf 1035922479140667403) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512784544503578662) (lf 8043681230626878980140) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311307415701) (lf 7231817308207136849932) (lf 119311307415701) (lf 119311307415701)) (node (lf 136905708208312) (lf 936856481612562500) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 85837127663781805736230924) (lf 1117019159478976523) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 46734412161093) (lf 8043735289215570313288) (lf 46734412161093) (lf 46734412161093)) (node (lf 761941) (lf 999880488116797460) (lf 761941) (lf 761941)) (lf 3162407))) (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (node (lf 56628540203047) (lf 981870486713860124) (lf 56628540203047) (lf 56628540203047)) (node (lf 972891882211819656) (lf 828739306377019400) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1108016365720846534) (lf 972865487422292000) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695889) (lf 119855827861528) (lf 1695889) (lf 1695889)) (node (lf 1062946280693907596) (lf 981884780365135912) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040730831) (lf 999900281473581064) (lf 16040730831) (lf 16040730831)) (node (lf 131407411994831) (lf 855785096081817648) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 84023517546408279848181766) (lf 1116992771199516683) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16711622839) (lf 9150539918246993887276) (lf 16711622839) (lf 16711622839)) (node (lf 48934106603593) (lf 747674510937079820) (lf 48934106603593) (lf 48934106603593)) (node (lf 3252619) (lf 972891875701358672) (lf 3252619) (lf 3252619))) (node (node (lf 1302559) (lf 109955994943512) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 9150620998433449492552) (lf 125907840344261) (lf 125907840344261)) (node (lf 6376054863) (lf 828753600967917590) (lf 6376054863) (lf 6376054863)) (lf 3457325))) (node (node (node (lf 40134926082057) (lf 3457387) (lf 40134926082057) (lf 40134926082057)) (node (lf 26940786663433) (lf 8043600157037493141532) (lf 26940786663433) (lf 26940786663433)) (node (lf 8634058123378647646346) (lf 6493929528659879837704) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 108807751456828358694338600) (lf 7674737337554715590692) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 2214731785) (lf 1035913683047514123) (lf 2214731785) (lf 2214731785)) (node (lf 12819243183) (lf 1035940071326973992) (lf 12819243183) (lf 12819243183)) (node (lf 14027432081) (lf 8191327221019652587528) (lf 14027432081) (lf 14027432081)) (node (lf 679987) (lf 1071961177267748926) (lf 679987) (lf 679987))) (node (node (lf 48929945329673) (lf 1053954472319729740) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564831) (lf 7822320307239519846454) (lf 1564831) (lf 1564831)) (node (lf 5973286937) (lf 7969903243938975268876) (lf 5973286937) (lf 5973286937)) (lf 3260685)) (node (node (lf 12819095707) (lf 1035922479140667416) (lf 12819095707) (lf 12819095707)) (node (lf 56630687948871) (lf 8486529206778466173004) (lf 56630687948871) (lf 56630687948871)) (node (lf 1585318752055656528) (lf 8191237156723686408214) (lf 1585318752055656528) (lf 1585318752055656528)) (lf 3309887)))) (node (node (node (node (lf 1335429) (lf 3440973) (lf 1335429) (lf 1335429)) (node (lf 11476967587) (lf 1053954470104891416) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453641) (lf 1026940568519524438) (lf 44535120453641) (lf 44535120453641)) (node (lf 57731139018789) (lf 7674737332057157451802) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1155085) (lf 3219847) (lf 1155085) (lf 1155085)) (node (lf 15771984035) (lf 9150539909450900865052) (lf 15771984035) (lf 15771984035)) (node (lf 112713566560397) (lf 6493992579054663139336) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742821) (lf 999900283486847014) (lf 7315742821) (lf 7315742821))) (node (node (lf 1812127763) (lf 126450682626059) (lf 1812127763) (lf 1812127763)) (node (lf 1450129) (lf 1117018059967332392) (lf 1450129) (lf 1450129)) (node (lf 46734814781461) (lf 8781316788803793485836) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130743) (lf 130854232637544) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236557) (lf 136348502523990) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 8634058111277509328950) (lf 13624713411) (lf 13624713411)) (node (lf 122610245066955) (lf 972878684514615316) (lf 122610245066955) (lf 122610245066955)) (lf 3195163))) (node (node (node (lf 4630585349) (lf 3424599) (lf 4630585349) (lf 4630585349)) (node (lf 11611185285) (lf 1035953265466703896) (lf 11611185285) (lf 11611185285)) (node (lf 110514274869385) (lf 9150621013826612281444) (lf 110514274869385) (lf 110514274869385)) (node (lf 61029942616103) (lf 972878685319921696) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 385041) (lf 9060024331) (lf 385041) (lf 385041)) (node (lf 97318390292645) (lf 900814488306286632) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 828755799051681800) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 999890383721447462) (lf 1957999) (lf 1957999))) (node (node (lf 10537312389) (lf 1116987274648551468) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 7822338316140471222316) (lf 101717107859607) (lf 101717107859607)) (node (lf 972894631594852500) (lf 6125039685380314759180) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 761917) (lf 1071964470836527172) (lf 761917) (lf 761917))) (node (node (lf 86322065875085) (lf 1117021358502264843) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505150469) (lf 9150539933640156676168) (lf 55530505150469) (lf 55530505150469)) (node (lf 6241820701) (lf 6125039690877872898070) (lf 6241820701) (lf 6241820701)) (lf 3309863))) (node (node (node (lf 1105927) (lf 3391845) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952419553286) (lf 1116978477548240924) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 50032947060803) (lf 6493920521460625080328) (lf 50032947060803) (lf 50032947060803)) (node (lf 1108016365720617126) (lf 7674593222366639472676) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1302663) (lf 136348502523928) (lf 1302663) (lf 1302663)) (node (lf 3288719403) (lf 1116992771199516712) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 7305793433487435923464) (lf 14966972615) (lf 14966972615)) (node (lf 16040730801) (lf 7305766433879904206896) (lf 16040730801) (lf 16040730801))) (node (node (lf 86871553228934) (lf 981894678989979720) (lf 86871553228934) (lf 86871553228934)) (node (lf 1556634) (lf 1053936877918928940) (lf 1556634) (lf 1556634)) (node (lf 8120901719) (lf 792710507210866700) (lf 8120901719) (lf 8120901719)) (node (lf 3514795) (lf 1071978764487688286) (lf 3514795) (lf 3514795))) (node (node (lf 6375612447) (lf 119852807553048) (lf 6375612447) (lf 6375612447)) (node (lf 125908377247941) (lf 8412670172889455689804) (lf 125908377247941) (lf 125908377247941)) (node (lf 6376087639) (lf 7969786155846221561878) (lf 6376087639) (lf 6376087639)) (lf 3211569))) (node (node (node (lf 79791760605869319544422404) (lf 3285391) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727649128485) (lf 7822320292945868685340) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928820162635) (lf 7674521149379438624776) (lf 59928820162635) (lf 59928820162635)) (node (lf 13355938164705535475786) (lf 7969930278730879074340) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 5436088337) (lf 100064618266664) (lf 5436088337) (lf 5436088337)) (node (lf 16040452267) (lf 981901273039798312) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 5534689831825006821388) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 999906881764573252) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 116557561380948) (lf 1269787) (lf 1269787)) (node (lf 12819292319) (lf 7822338321638029361206) (lf 12819292319) (lf 12819292319)) (node (lf 136354006204616) (lf 6493929535256949604372) (lf 136354006204616) (lf 136354006204616)) (lf 3211535)) (node (node (lf 14966841503) (lf 954863182198259736) (lf 14966841503) (lf 14966841503)) (node (lf 98531217821735768226848774) (lf 9150621000632472748108) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1585317652275527712) (lf 8191246163922941165590) (lf 1585317652275527712) (lf 1585317652275527712)) (lf 3195205))))) (node (node (node (node (node (lf 548869) (lf 3227975) (lf 548869) (lf 548869)) (node (lf 2214830105) (lf 918844280247222296) (lf 2214830105) (lf 2214830105)) (node (lf 8486430125394151096454) (lf 1053958868151484500) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15504023779) (lf 936831192845123606) (lf 15504023779) (lf 15504023779))) (node (node (lf 109960357789828) (lf 3424627) (lf 109960357789828) (lf 109960357789828)) (node (lf 1400875) (lf 7822338307344378200092) (lf 1400875) (lf 1400875)) (node (lf 44535388872717) (lf 7969687068957837836296) (lf 44535388872717) (lf 44535388872717)) (node (lf 130307900137643) (lf 999889284209819684) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14026940557) (lf 112159246352424) (lf 14026940557) (lf 14026940557)) (node (lf 1450033) (lf 119852807929896) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 6272559594774731063308) (lf 5839151171) (lf 5839151171)) (node (lf 2023543) (lf 108864000032838) (lf 2023543) (lf 2023543))) (node (node (lf 87421711769747) (lf 1053958870097805396) (lf 87421711769747) (lf 87421711769747)) (node (lf 104465954111648) (lf 8412670160794827784246) (lf 104465954111648) (lf 104465954111648)) (node (lf 136354006204616) (lf 5903651739295679725588) (lf 136354006204616) (lf 136354006204616)) (lf 3195157))) (node (node (node (lf 1204363) (lf 3211601) (lf 1204363) (lf 1204363)) (node (lf 1017906985415508131) (lf 1053958868151468056) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 44535120437257) (lf 1053967664244621398) (lf 44535120437257) (lf 44535120437257)) (node (lf 107598678076771388835266596) (lf 7969732118148251156512) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538124898341) (lf 1116978477548617756) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306155323533) (lf 738665112659066888) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315497005) (lf 7969876236634862157862) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161207443) (lf 918828891043889196) (lf 14161207443) (lf 14161207443)) (node (lf 1507476) (lf 7822239236948668891180) (lf 1507476) (lf 1507476)) (node (lf 102762974726248130400518164) (lf 7231799293808627335180) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988264583272) (lf 972881980096708670) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 33537319477269) (lf 1053962168632688730) (lf 33537319477269) (lf 33537319477269)) (node (lf 15235342531) (lf 9150620988537844842550) (lf 15235342531) (lf 15235342531)) (node (lf 990912328639266970) (lf 7674737328758622568468) (lf 990912328639266970) (lf 990912328639266970)) (lf 3391773))) (node (node (node (lf 4630814725) (lf 3473755) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 1117021358502264856) (lf 1368103) (lf 1368103)) (node (lf 114912455598217) (lf 999876090942701580) (lf 114912455598217) (lf 114912455598217)) (node (lf 131407143526599) (lf 7305793446681575456800) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 647199) (lf 9060024344) (lf 647199) (lf 647199)) (node (lf 130303739125901) (lf 1026915279751708712) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731147) (lf 792708308187611144) (lf 7449731147) (lf 7449731147)) (node (lf 7449927727) (lf 101166479114282) (lf 7449927727) (lf 7449927727))) (node (node (lf 30238247673875) (lf 100064618528822) (lf 30238247673875) (lf 30238247673875)) (node (lf 855785096552431766) (lf 8633995055385167888428) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 48934106488855) (lf 7453223273088327909388) (lf 48934106488855) (lf 48934106488855)) (node (lf 210014640652382) (lf 936857581124190278) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 121506840682637) (lf 918820090991050776) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926681115943860034904068) (lf 1117002666804428872) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 14832804045) (lf 7969714098252183502870) (lf 14832804045) (lf 14832804045)) (lf 3162411))) (node (node (node (lf 1122439) (lf 3359079) (lf 1122439) (lf 1122439)) (node (lf 1035923583015338118) (lf 8043555121041219354652) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 7969660047360073564168) (lf 120410416455883) (lf 120410416455883)) (node (lf 66527500754985) (lf 7305703376888051138596) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1695919) (lf 819740903148535836) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 1035937872303685672) (lf 4228243499) (lf 4228243499)) (node (lf 5436448841) (lf 7969885227341442498568) (lf 5436448841) (lf 5436448841)) (node (lf 15973613744) (lf 7674737344151785357360) (lf 15973613744) (lf 15973613744))) (node (node (lf 13745439023113) (lf 1117002667811340360) (lf 13745439023113) (lf 13745439023113)) (node (lf 173726931189788) (lf 9150566939844758159404) (lf 173726931189788) (lf 173726931189788)) (node (lf 5973385289) (lf 101164465848332) (lf 5973385289) (lf 5973385289)) (lf 3227913)) (node (node (lf 6375596055) (lf 819749693805658136) (lf 6375596055) (lf 6375596055)) (node (lf 8412634141899923931268) (lf 1026932871938097228) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 122610177917086) (lf 972878684648833046) (lf 122610177917086) (lf 122610177917086)) (lf 3424567)))) (node (node (node (node (lf 286739) (lf 3457353) (lf 286739) (lf 286739)) (node (lf 10805813393) (lf 1035937872303685656) (lf 10805813393) (lf 10805813393)) (node (lf 1646665) (lf 8634058127770183745620) (lf 1646665) (lf 1646665)) (node (lf 15772475619) (lf 6125039693076896153626) (lf 15772475619) (lf 15772475619))) (node (node (lf 221195) (lf 3408249) (lf 221195) (lf 221195)) (node (lf 90068884478223274941366282) (lf 8486421093999130017820) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939109294114947084) (lf 828750301493461000) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 129207851638955) (lf 792724800862027814) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 11879587985) (lf 9060401192) (lf 11879587985) (lf 11879587985)) (node (lf 1369121227842879504) (lf 136347495612456) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698586323) (lf 7231790286609372577804) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 111063023288394) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698127515) (lf 1117009265149542484) (lf 14698127515) (lf 14698127515)) (node (lf 12349472928) (lf 981884780365398070) (lf 12349472928) (lf 12349472928)) (node (lf 12765570287955625000986) (lf 7969714097152671875092) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3227927))) (node (node (node (lf 1597587) (lf 3375445) (lf 1597587) (lf 1597587)) (node (lf 55528088969221) (lf 126450683002904) (lf 55528088969221) (lf 55528088969221)) (node (lf 57730333810761) (lf 1117021358502264918) (lf 57730333810761) (lf 57730333810761)) (node (lf 129757741859012) (lf 7010510433512864399392) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 112710479093893) (lf 3383707) (lf 112710479093893) (lf 112710479093893)) (node (lf 33538393350157) (lf 9150566931048665137180) (lf 33538393350157) (lf 33538393350157)) (node (lf 8117504253868195217548) (lf 7231871349203642138632) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726061) (lf 8191246172719034187814) (lf 15906726061) (lf 15906726061))) (node (node (lf 46730922074131) (lf 981879282806915079) (lf 46730922074131) (lf 46730922074131)) (node (lf 1499191) (lf 7527172396562072010796) (lf 1499191) (lf 1499191)) (node (lf 117112149942421) (lf 7969669056758351577100) (lf 117112149942421) (lf 117112149942421)) (node (lf 16712122584) (lf 891820485338775620) (lf 16712122584) (lf 16712122584))) (node (node (lf 85837127663781805736280084) (lf 1053967664244621323) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 46734143692867) (lf 8486421118188385828936) (lf 46734143692867) (lf 46734143692867)) (node (lf 6241869909) (lf 7969930269934786052116) (lf 6241869909) (lf 6241869909)) (lf 3277089))) (node (node (node (lf 13221568645) (lf 3375457) (lf 13221568645) (lf 13221568645)) (node (lf 56628003282983) (lf 918820090991149084) (lf 56628003282983) (lf 56628003282983)) (node (lf 7969930299079227113608) (lf 5534653800828964536328) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 135805726941351) (lf 7674737335355692335136) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187975) (lf 112159246352408) (lf 1187975) (lf 1187975)) (node (lf 130303739076749) (lf 900819985864507432) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448523) (lf 909828288926007304) (lf 14027448523) (lf 14027448523)) (node (lf 16040943791) (lf 891806191687614506) (lf 16040943791) (lf 16040943791))) (node (node (lf 47832447049751) (lf 1035927978913873974) (lf 47832447049751) (lf 47832447049751)) (node (lf 1107989974220062870) (lf 8412670155297269645356) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 103367511432038939215052822) (lf 828753600296828940) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3187075) (lf 8781650087062056714310) (lf 3187075) (lf 3187075))) (node (node (lf 990879889489084556) (lf 1116978477548142616) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 125907840311491) (lf 8634103157169387765832) (lf 125907840311491) (lf 125907840311491)) (node (lf 1826911) (lf 7969732112650693017622) (lf 1826911) (lf 1826911)) (lf 3326251))) (node (node (node (lf 1122313) (lf 3342697) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 9150359765465805717532) (lf 26940786663461) (lf 26940786663461)) (node (lf 8043708269824413548682) (lf 5903633718300100444168) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 57731139051561) (lf 101166076461092) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 2214731789) (lf 1026906483658555399) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 112155958018088) (lf 7449600047) (lf 7449600047)) (node (lf 14027448521) (lf 7969930263337716285448) (lf 14027448521) (lf 14027448521)) (node (lf 974931) (lf 972874283515314224) (lf 974931) (lf 974931))) (node (node (lf 48929945346057) (lf 1035940071326973963) (lf 48929945346057) (lf 48929945346057)) (node (lf 1432179319744348190) (lf 8634112148975479734316) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 48933972287513) (lf 7674737324360576057356) (lf 48933972287513) (lf 48933972287513)) (lf 3178765)) (node (node (lf 12819112095) (lf 94563771711512) (lf 12819112095) (lf 12819112095)) (node (lf 1630279) (lf 8486484170782192386124) (lf 1630279) (lf 1630279)) (node (lf 6376071201) (lf 7305793441184017317910) (lf 6376071201) (lf 6376071201)) (lf 3309885)))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 112155958018072) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 9150611997831264501844) (lf 40136939708425) (lf 40136939708425)) (node (lf 15772442787) (lf 828753601236353050) (lf 15772442787) (lf 15772442787))) (node (node (lf 1269899) (lf 3506553) (lf 1269899) (lf 1269899)) (node (lf 15772000427) (lf 8412670146501176623132) (lf 15772000427) (lf 15772000427)) (node (lf 114912724082829) (lf 8191075019440519381000) (lf 114912724082829) (lf 114912724082829)) (node (lf 1062978719843958954) (lf 909828290939273254) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1204243) (lf 125353386082344) (lf 1204243) (lf 1204243)) (node (lf 1450159) (lf 1117012562409111592) (lf 1450159) (lf 1450159)) (node (lf 14698569875) (lf 7969660049559096819724) (lf 14698569875) (lf 14698569875)) (node (lf 7986798647) (lf 999917876880851032) (lf 7986798647) (lf 7986798647))) (node (node (lf 8043492070650799079562) (lf 126453166162006) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5570601027) (lf 1116992771199778870) (lf 5570601027) (lf 5570601027)) (node (lf 122610379350219) (lf 828753600833699860) (lf 122610379350219) (lf 122610379350219)) (lf 3490073))) (node (node (node (lf 872488965) (lf 3490133) (lf 872488965) (lf 872488965)) (node (lf 11611185315) (lf 1035947767908483096) (lf 11611185315) (lf 11611185315)) (node (lf 99135754527527676485861384) (lf 8634112174264247173210) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 129757741613220) (lf 7305703374689027883040) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 7527046280383705464964) (lf 3506559) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90673421238059478307651596) (lf 9150620974244193681436) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898083468) (lf 8191102041038283653128) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906676941) (lf 936839988938145830) (lf 15906676941) (lf 15906676941))) (node (node (lf 10537312403) (lf 1053936877918584843) (lf 10537312403) (lf 10537312403)) (node (lf 11437512784544503578646) (lf 8412616112101741101100) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510330671253) (lf 7305604284502109274124) (lf 121510330671253) (lf 121510330671253)) (node (lf 16711876792) (lf 8191327254005001420868) (lf 16711876792) (lf 16711876792))) (node (node (lf 88521223397525) (lf 1117019160754192486) (lf 88521223397525) (lf 88521223397525)) (node (lf 55530505183301) (lf 8412670170690432434248) (lf 55530505183301) (lf 55530505183301)) (node (lf 761933) (lf 5903651740395191353366) (lf 761933) (lf 761933)) (lf 3211559))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (node (lf 88858040197222780681601030) (lf 1026906483658653724) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 972891882211803272) (lf 7969624018563054534664) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1108016365720846502) (lf 6494001601647080685604) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1302667) (lf 126452897726488) (lf 1302667) (lf 1302667)) (node (lf 1062944631225090188) (lf 1026920777309929512) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13893198023) (lf 101164197412872) (lf 13893198023) (lf 13893198023)) (node (lf 1076488969238724782) (lf 891813893100847152) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 84023517546408279781031942) (lf 918844284206678088) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 2039993) (lf 981879282807259180) (lf 2039993) (lf 2039993)) (node (lf 66526426882133) (lf 7969759128750899150860) (lf 66526426882133) (lf 66526426882133)) (node (lf 3318163) (lf 999913473465630800) (lf 3318163) (lf 3318163))) (node (node (lf 2214846491) (lf 112155286634520) (lf 2214846491) (lf 2214846491)) (node (lf 125908377215173) (lf 9150639012831959007304) (lf 125908377215173) (lf 125908377215173)) (node (lf 778327) (lf 7305658333195195957270) (lf 778327) (lf 778327)) (lf 3506477))) (node (node (node (lf 79790579942186610048679940) (lf 3506539) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727649128487) (lf 8412535038512355262492) (lf 57727649128487) (lf 57727649128487)) (node (lf 8634058124478159274122) (lf 828744803935240200) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13282196222757367775272) (lf 7969885242734605287460) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 3288473609) (lf 1116978478555529244) (lf 3288473609) (lf 3288473609)) (node (lf 16040468655) (lf 1053954470104891432) (lf 16040468655) (lf 16040468655)) (node (lf 14027399313) (lf 972852293282758664) (lf 14027399313) (lf 14027399313)) (node (lf 13651122103079349665842) (lf 891820490707484740) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 48930482233353) (lf 1117004866834595916) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819292335) (lf 8412616117599299239990) (lf 12819292335) (lf 12819292335)) (node (lf 8120901657) (lf 8191264172823892541452) (lf 8120901657) (lf 8120901657)) (lf 3293453)) (node (node (lf 14966579355) (lf 1053936877918584856) (lf 14966579355) (lf 14966579355)) (node (lf 98530627489893313900199942) (lf 8634103159368411021388) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1585318752055656480) (lf 882787997316579350) (lf 1585318752055656480) (lf 1585318752055656480)) (lf 3350935)))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 1597573) (lf 1597573)) (node (lf 15235063971) (lf 1117004865827602456) (lf 15235063971) (lf 15235063971)) (node (lf 57730333745223) (lf 1035947767908483158) (lf 57730333745223) (lf 57730333745223)) (node (lf 59930162274341) (lf 891797395594592282) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 42334217707533) (lf 3375485) (lf 42334217707533) (lf 42334217707533)) (node (lf 8633859947400709554314) (lf 981870486714236956) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130305886871693) (lf 828752500516749320) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742797) (lf 101166210678822) (lf 7315742797) (lf 7315742797))) (node (node (lf 10134659219) (lf 136348502523944) (lf 10134659219) (lf 10134659219)) (node (lf 3691405347) (lf 1053968763756265512) (lf 3691405347) (lf 3691405347)) (node (lf 48933972254741) (lf 5903633720499123699724) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 7969876249829001691198) (lf 16577781943) (lf 16577781943))) (node (node (lf 33537319477275) (lf 136347495612427) (lf 33537319477275) (lf 33537319477275)) (node (lf 14161584323) (lf 9150566945342316298294) (lf 14161584323) (lf 14161584323)) (node (lf 122610245001371) (lf 999900282278887444) (lf 122610245001371) (lf 122610245001371)) (lf 3244315))) (node (node (node (lf 1409392645) (lf 3490135) (lf 1409392645) (lf 1409392645)) (node (lf 15369347237) (lf 1053967664244621336) (lf 15369347237) (lf 15369347237)) (node (lf 119311039013063) (lf 9150639028225121796196) (lf 119311039013063) (lf 119311039013063)) (node (lf 57731273252903) (lf 999900283084193824) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 647185) (lf 126452897726475) (lf 647185) (lf 647185)) (node (lf 97318390292621) (lf 918828887084204072) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 8781415865796572561416) (lf 6376005711) (lf 6376005711)) (node (lf 7449960551) (lf 8781650069469870669862) (lf 7449960551) (lf 7449960551))) (node (node (lf 14295474325) (lf 1116987273641295883) (lf 14295474325) (lf 14295474325)) (node (lf 135802102669479) (lf 918828887755554860) (lf 135802102669479) (lf 135802102669479)) (node (lf 990909030104334484) (lf 7231844329804901122060) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1711431637323710524) (lf 7969903275824812474438) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 121506572230805) (lf 1117021359777448042) (lf 121506572230805) (lf 121506572230805)) (node (lf 55531042021381) (lf 981894675970048072) (lf 55531042021381) (lf 55531042021381)) (node (lf 6241755165) (lf 6493974572352735019030) (lf 6241755165) (lf 6241755165)) (lf 3326247))) (node (node (node (lf 73735) (lf 3424613) (lf 73735) (lf 73735)) (node (lf 88859811120685952352403462) (lf 6715389547731715719196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 58829979623499) (lf 828743704423596040) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500755045) (lf 8191102056431446442020) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1433735) (lf 136347495104523) (lf 1433735) (lf 1433735)) (node (lf 3288719399) (lf 918844280247222312) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 7674728314962298044424) (lf 16040714439) (lf 16040714439)) (node (lf 15906513073) (lf 7674728336952530599984) (lf 15906513073) (lf 15906513073))) (node (node (lf 100065692762246) (lf 1026930675263766600) (lf 100065692762246) (lf 100065692762246)) (node (lf 12752076954) (lf 1116987273641639980) (lf 12752076954) (lf 12752076954)) (node (lf 5973401625) (lf 882806691430170636) (lf 5973401625) (lf 5973401625)) (lf 3547567)) (node (node (lf 2080595991) (lf 125351036780568) (lf 2080595991) (lf 2080595991)) (node (lf 125907840311429) (lf 8486457149184428113996) (lf 125907840311429) (lf 125907840311429)) (node (lf 6376087631) (lf 8191147084731138834454) (lf 6376087631) (lf 6376087631)) (lf 3244337))) (node (node (node (lf 79791760605869320014209030) (lf 3309935) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112224777) (lf 8043681221830785957916) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921869) (lf 7969669054559328321544) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355938164705535475754) (lf 936838889426518052) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 5436219409) (lf 100059182333963) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 1026937269984591912) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 5682263784414951669772) (lf 6107603027) (lf 6107603027)) (node (lf 16510632146) (lf 107764488405060) (lf 16510632146) (lf 16510632146))) (node (node (lf 50029859676187) (lf 981901276059746388) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819308721) (lf 8043699250522946633782) (lf 12819308721) (lf 12819308721)) (node (lf 14564360392) (lf 828744804740546580) (lf 14564360392) (lf 14564360392)) (lf 3244303)) (node (node (lf 8191210140627843104918) (lf 100061329932312) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217821735768159698950) (lf 9150639015030982262860) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859683) (lf 891795196571336726) (lf 1859683) (lf 1859683)) (lf 3227973))))))
set_option maxRecDepth 524288 in
private def p36284 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4392874c8b10e8d439e1999044a1cb04741999064a1a7434c23b50e38c360912870c037014d437e3b387caa18b03dc26190c4a1b309d486c50db8976017c1cc90daa1bb017c86dc41d07f143667e29034a1af03dc264863f2189434686880caa1ab226c41284eaa1a7009407450d18efe1d9c03d47858f0a032a867c5350b0d433602f816b02a5432e33d8464a1930cbc13250c78ece20a2862c28108461d5602f8754a13705ac84d50c38ef6032a860d03904b13f167e28310a17f04fc29f50bd80be09c401d8076a1771d9c3ef50b982d603d413a82df208942de02f803d085a01e2822c05f20d221343de8257001e0014822506980be1dac3c99068a0a7414c12e47f390fa1fca85ad05d0f3d411e00a80cb208e1d42859c11f064d1f3642687cca1630bdc36b50af80d207ec0ae47ff91161ffa406c7f7101942b642687a28eb31d6406550ab8efa032a824c0cb20920602854c2f70dc1429e1e58f8aa0fb41f4105504f8436413a852c05f01da028c03c90a38ece1dca850c11d02a1427e2d685050ba2163a814c06b20510a36048828ca13b423c14187c31129423e380908ea137017c07a81d90416054482e87aca043019c0259020a113019c8445099905a1fdc3bc47778f9a21343bb506d812a0414164906ca12f08a4195509585e60992849c7270e7e223c45188a08f87220c3e1475d8eba20da814c2f3205142467ef85f6a11f1c24393508d9162210e45188429123224c44847838f06032a845c83f10ae22da418c8a3106142260859062a10f1c4c2eb874aa10b197c7c0502d820640b2841c4d501d1420627085e6a07701a40fc903a8f8f226c3e3507f8432190412f47b991161ee283ec7ad0ecf222c3b3507780c609d483b507b82020202832c0610196416c0ab47c98f92419418650798096020a83bc03900ed1dc644e87709f071d2c456c73f1f0622b2442c6f7110a216a836c0530165416644e87c8a0a741643dc47b580c641b23acc77b11361dba3abc80d01961d643c2474f8f6a1ef43a787570ec6202c82950758efe032a3aac0cb0ef61dfc3a787550ec6201c829d05300f541ce06583f90efe41c64458806a0df1ef4426880aa0db086412c506b873215241ff506980ee000c0a8506781460c2c3b89065913a1f72831c04b0101418604d84cf01d1417e82d80caa0af415c065505d91161e3a82dc78f20b3222c3bf50578f023ee40a8505581961e0c18787e18eae1f82829c00707f140b604a81c320591e2e44d878aa0a3018401d80f502d640be03b80cb205e1d8a827c2ff00d60ce413247a190fa1e82820d0410f6941360ef8150a097226c3da479d913a1e72401c89b100541263ce9047913a1df23c8c79110fa1eea822c15100ee410e3c5904191361d8a3c3c89d0f0d22164578884a07f1d5c3de503d916221ce4518872a0770cec0ad50398f7a032c3ab8782a06f112404350358432095a819c30b2063032c3ed902f91361dea816c051016540ae03582ff2053086c132408780ce021a813c3530e61409603582ff0436099a811c7090e923dc43924f91809e3e42810c1090101407e26e85ea9eeb1c247ba501d87a61fa62e385388ebf1d7c3f4501b84461bfa055c5cb015540660a682511bb1405e2bd872e8ebb1d7444b50158b72081c2fb4761911a1d8445690138e121d2a808c71d06aa1cca807cfb1006540362fb870509fa214c4198522a0171d844569006a01308740298244a00f1c543a547e5915e1f92802c0e70bd1400e2fa90019062228c42847298e021ca27ffc6b31ffb170c3a14ffb8b963fe63598742910f221c37b4833912620ca3cbc75d0f2d3fde02b82449feb1c6c398837f0dcd3fce4178841915e21023f3c841115e22323adc75b0fce0cda7f8c82f107722bc41d4fef871a3fb618e831701d13fae11282fd053d02ae10780ab039d3fa638c855f1fcf05342a64fe585f20a7a7f1c7251fc317d47efc8911126214a7eec62f0e8214e27edc7050aaa13f42904fd9803600bc1f24fd7843a0d827eac35d06c23f4e04c821d05f60a7a7e8c067021602027e7c21103de0e227cbc3a31f2d3f3604d84d7074611da7e5caed17c619b45ee4fc99f9233bc20d8ce69f933ef4679841f19c93f1e1868fc58f6a226c3ed4fc381a203542f34fc183f6178a7dfc0d501ca08427dec42f083233aa041c0670212020a7ddc8091f7321f43c84fb781320d827dac0db01c200ca7d9c73f10be224c4524fb1843e1bfa7d7c06d09ae10127d6c4e101d13eae0f885e29f531c6c39a4fa782123e960f682109f4704247d0c06701013e7e08480670892020a7cec11f02853e6e35d87429f33019c08580849f2f026c26b846e9f2b07c41084f8f81360e747c745e589a201b421c839b080d17862f280e50bc13e4e03384d10882101a7c8c067021a111c0414f8f892a133c2374f8d89a211042024f8b848608ec0194f898e1e15dc3944f878b961d0a7c2c5b108be1a7c2c6873f10823e0e457889e9f031c0439386231eff223c42ec8a310b93df639f87d51106229a7bdc5b108be164a7bcc6511ec53dde2d6858e9eeb1c9c7b9c7491ee322347b7c8af11593db6380870d0aca1ca27b5c129032d3da637e86fb0cb6195418082649ecf1c0438787289ecb144428980329ec7088417c826c9ec316b42e88f5f8a0a1632392c7010e49) (ReplayFast.packedGroup 6 0x1d0a8c5c5cb016d0d061a09189874e0e9437f5187a05a01441669186a09302441739048a083410412c50a1866642843c88256a30f45143a15185a1ba0f928c1c43f0815460627f858ca2ff410412b517d888602128bdc4dd081945e60ce820aa2ef00dc213848722eb01e48b9d0a3014945c60fd8162a2df1ab434b51558d5245528b6d03b22d7006c7d051698c1218ba882c0692209459e36f8742a2cb039c27c51638b1206128b0c5c70e85457e1ba80e8a1f30bd40fe90f89f5b07f47d6515d87260fda8adc6cd01d1456636487f70f7d455e16f863d0d913eb61818faca2ab182434b51538f121dca8a8c6a90d2d453e26e8404a1cb1d9c3c4905d21ca01e28a6c11d0301452e24380a4a2931344202514789a213e28a2c1070392129405a514380620f9a89fc8570f0a1d8c406913ea2833ec4122513f80f644f600383f69f8f0b7c31e8fc704b119d612c87b70f7e1ff4406884d078a0fec2ab8674a27715240ab51398736103289bc639081944d63b3807aa26701347d051318c7e44be1c983f8a25b1344206512b860644a626f80e8a24f13c4374512588821e023e4c2dd0f920a3a891cfb30c4d445e35b8f86a2171e2c82650fb823a075c3b7879b0301439609a855502a543860888210a1bb0e841cf86fe859f014c16784ab016d436603b90432099435e26084eaa19b012c7d050cb914221542fa506785be09bc0788041055a419a862c11109f1430e3b590c18fc20c4285cc16b2099429681a87b720b20a42837d06f07f11dfe035877ea0ff07a488b5067811a419a3c7c08d0f1d41ae03190c0a0a7018c829506381264312828c2df21ad1d5e26187569f9f0b7c86c474f80ca1d3a7dec1d920a13ede1708310915f024c86548ab85d64392454c06520fd229e262906a914b023485248a38b963f3a44fc0971f6d22760ec910a913701b487d489383b24332445c1d92171221e25e90dc91070234870488188623ef203dc05f00f501de02f807680fb017c03e407980be01e203fc05f00fd189638186248c4f1c0c3134181811e060212bc06304ad029e04680a6851f02441474183811e060a0c2c08f03090fee03283fa87f301941fc40a3811a028a231c09308c50fde03283f687ff01941ff43fd80ca0ff212dc06304b5097e031825e84b3018c12c425d80c609720abc06102ad054e030815282ab01840aa415180c20542230c09308c1029604680a48a4f1c1429345258e0a1492291c7050a450a46048829088cb024c23247278e021c9a395c7010e55148638285208c531c0c31446218e061882311c7030c4521fe034906290f7224c443483d912620f242fc89310bd21d6451889e9037228c40d47d391461f4a3d3c8a30f4d005644580148f67222c3d9478991161e2242bc89b21851d3644d874c9023226c43d47f9913620423ecc7f90fb11f163fc87c48f571fe43d547998ff21e6242ac85710a9212642b8848907f215c41f483790ae20da410c85710411ea642b87a890e3220c43a486b910621aa40fc883103d203e441880e90c3220c430486f915e21c2433c8af10cd1fde3fb8880909b1fdc437482d8fee20b2400c7f710011fae42687ea90fb213443f486d909a21b21b3c87d06cd1ebe43e87ae8ea322743a847fd913a1ff23d8c89d0f611cfe455873e914322a439f489f91421cfa444c89f0e7d1fbe453873e8fdb229439f46f791121bda1b3c7ed06cd1fae3f783668ea71fac1b340158ea600523a8c75100291d363a68014a2430784173836ea0fb017c0eb80f702e209d401c819b20f940d60319034a09b0474030904ca23b075c88e509580d642527f5c0991fd53f9604c8fe49f1b01b47c6446f813611ba05cc095017102de04a80b69ef301ac7bc426580d60992238c09b08e111d604d847484db01ac136426980d609a2133c06b04cd09ae035826a853f026414f440780da101a0b0c06902c1058e03481628113019c04440b5812a02d2059c0950165057e034815e82bb01a40ae408580ce02127b5c0971ed5065e04b8196881301b4204440b80da102a202c06d0809447e38d872e9f5f0e8c7d74f99809a3e627cfc04f1f3d3d8e0358f628f5b1eb4105507da0fa01da88ec08f0236066c0c0511b8c2a00ca3eac8830fa941de07b907682b701a40f6815aa23309bc18650a183c2018c19990a0a22f17742ef9064881b01b42065115a0ba1fc2856c6af05a91fd642687f48f7b42b43de51138bae2d5a40bc7f7102d444627884aca21f1dbc3cdc89b0f35443604680f1055a0104051510b823205940a85109812e07dc87c510780d607b419e815aa20b07b4074510384360912880c41b20e543fe17e86d68f03019c026808481971e04065507b8092019c83d50fd809a3e8a7e8c04d1fa143ee08984d101d143e608990c989a603a2040c023003a02023c7c759014d1dfe02f80cb00be1dfc445878f2192054286ac8030ec51dee06590d50ef51d5e02f80930eae436a87bc79d1009436602f90d8a1eb01d451c477d8196204c3be50cb8732432a7bac7011ee9414e82980caa06b0b9481a50f3822643c2409c89d102543c604c82f101d111ce04d8472a1df017c065877b11361d8c03d8005218143b60878210a0b7032c82d8152900f032c3bd877f1136222c3b1880700f2001c1fb4477813611da875c06b05e603a2872c1e1011e)) (q (ReplayFast.packedGroup 6 0x26cc6ba89350d5e1d0a6bac12d011e02346ba4f3187da123429b80591d93486c1f34d759aea39ee1b292329aeb06cc91945638a6e127e34d8742891b25bc1f683ad025a258c049808d130616ec925881d1066496c29343ed92c6158c246849f24d21ac435d83e387c6007c1f6449f92c6158c4c191f9093e35b61dc891da43626b224fc9630ac6260c246856723f202340488d6d1d920b1c3a1448d92c6158c4c185670b6a47e4049808d012224d493589ad07721a9448e8f311ada3b243a18093011a127c343896f1366139c246924123c9247693589630ac6260c2b38093011a2474934805b07da126e24d84ab1ae9247693589ad12c6158c4c189350ace2474049808d1a9239ec02a849d07d949ae358926992c6158c4c19267a3f21d0a932c107016d498e1ce83e4a4c31cbc37c8630a4bf20dc450525da3d21d0a7a8cf6d136a49741d683b9135a1ac47a8525d8b5e13fc42288330a42496e2b788d8a3f316ac0478093011a159c92d91d523f2269447a85c312de139c1da848d103a20cc293813111b1496e2d58093011a211c40f925b134a170c4b784e7076a123292dc8451066159c2d587411eda26d427f8521075a0ee44d68f518c5e1be43974563811e024c046922f134a158c3a085ab0b8e25bc273922d108e207c247848d0d3e1a8c1d689b322d226b22b1d22f134a024c04685410a7616544ca88430bba21442b185e10b5a17d47a88d7909ce12744b745638ac6236292cc5d3246f16b42fb522f8b82143c29d4f6d9eda223c91b51f58d3a47927b6c8431eda26b4047809323ea1ce4351896f24b2170c917525990e647643a151f590e647648fa8742a4af0a5c927c18f06c147d6421881b0e02023c04985ab10ea47d4917524d9062217431086f30a4148ae1dd84908b2b023c04984fb0a1e26944ca85dd0b29486e3588742a433143c29f4f6da46e223c439884310363db491589830d6249341d6924f12de486c34f9218a4370eb42da86b101260234247862f0bfe486a927c093246e223c421808f1eda206c915898323aa26942e1924f24a624d492ac23f0655494e1b288f5031e0c9c0e6925187020d72927d24d075a48dc44788431eda206c91589830b6a1ac43808875249e24d43509218a49f024c91b888f1086023c7b6881b2456260c8ea89a50f4e494492788f4a4a316d491dc08f011a48ec0d8524d812648dc4478843011e3db440d922b130647544d286b1249a3ff44b7524f8b8602c40c781d0a49b3db491b888f1036210c91589830b6a1ac4049808d09221a7c35389b3126a1824924c23f0c6148ae0478093011a4924915922d134a170429f83ad07ae0f744b1896f2497139c24652498b5616b42db89a512de143c1ee853ea46f1c2491b8728a47f0f5c2a0439f8dfa18c4317805b073e0f927b6cf6d247e16d44c152478b9e404a91fc13f11ea16e47b65239852e0d82908c13f1305482e3048690a40b063c1ae4f6da472260c2b4812d240a04b47b69239130615a491f9223134a024c04680910bea173c908888f0f4e206c41888730a461bcc905873b091e1a0c4b789b3248b170c23485a0a417023c046920aa42348e49088982a4871ea4450524190de206291fc4fb0a46265491ec8310bae21442fa5239a47204fc47a923b840e236291ccf6d0e1223642bb85fd1fbe1ca291bc57711b148d61eb8fdca46704fc47a52318c1a00ca7b6c4e30e1223644ca85d71eda223c44688731ede1d1c35e91d90dc148be4d2922d8ba61642915c08f012613ec2878593134948a680a88d8a44f20dc912c8970e51488e047809323aa13fc910c845243f20cc291521d8d0626ca90bc709031e485c394521b875a024c048848507761a0c4d686b1243345a44d952178e1222347b792158e96484e1b4835ca41706cc90552118ad2483e3848728a41b1ff4413520b91ea48262e29207831e168a902c85110a620c444885230dde1ca2901c60d0c1600ca900c4e30be947fe28785a0a3fb0eec4c151d58b5e47528fdc13f0655476634d91d8a3f3023c04985c90b8a26948ea8982a3ef0a5c34951f5812602342e285c311ea25bc1b2848f126a138c8f9c31b0dd147c63048630a3df0d9449a91ed852e0d6a8f5c21d053d47a635686b723cf26cc4d691e5812602448eb47d98d36024c04680910e7a16dc4b786bb0d5a1adc49a89b3135a180c34188790fb2478e15c891d845a24728f0d09f23bf476c42251dd84020e2a8edc8910e51476604980910d621aa44d689b323af180c34151d589fe164a8e9c063101641c481f9075001609628e8c093098e215a8e7c095020603a2055c5cb015603a404a81cea39b170c2d351cb873610ec20251c980aa02d28e3c281238b0e6421191c387f2470686a807aa37f07c408890c8a37b01842a488a71f76055a8ddc78b0edd46e6170836ea36f00f407b8281085a01ea8dac60f0d2146ce17091b18f0646be3fa836ea35b03c42418043014d46ae01e841707f246a686a8078a34f012405a51a5824a056a25ac6bb0969468e02d8245006204fc1f551a18c761b228cfc1e5066605428cec39b229d466e0798043090e029a3e4c2a3042e1f228ccc6db0e8542961728219066642928cbc44b011146562a28156868310fc0af83412291464e0fe85e8a237185c88d5191805e048c206918f8c8e193437f518d8b92) (ReplayFast.packedGroup 6 0x498a95ec7ef103e124a95dc13b06554ae62d685d30b194ade1e583db00654ad602a80b8a5671afc32152b19d123a5c33d8ea0a083410403d52af8e0215cc2dc9298a55b20ec2a64df38b7a04c49454d2d845a18a2693cdf31a5a11ec6934df388fe120c6f952ab8e361cc2954c14d1bd147768ee85f68def20dc37b52a78b9612ca3afc6a70ebd4a9635e8748a54721d449cc88f0e5524ce04d80990d461a7c4999155127122b604a80990d7222b24bac09501320c6c4ba52a18e820b5294fc095012e172409f81d0a53b21f43c1529b8e7e1eac0d95299a3b61fb294bc6030c454a563f692939122483a3afc09b01321a84352875ea523117c2c6528f8ad64a3627f8522a513026c04b85c125114a2e27e85590a451a0e22f8682a513143c2d351c5806e01da4bac6b505a925b626191c4915b08fc16b4899915a1d223afc97522aa25b219bc70f066d1d6e3ad88b2866f0cdc394875f11314a1e2e9858ea50b00dc03c90a311054a0e3ae8522a43f487c3f6525fa4be14826a1c1a11a854a0617c822104cd49fe216827f0c3a2b9293ed0b724f7410c0a8527985e649aa93bc055016d49d657f8aed076e2b82939c2250dfd49c637f822506c149be42188510bed49b604882dd0f0549ae10d8266a4d3024c2628856a4cf0a0474f525d85d607a483a4cf18bde17cc678525b82de0552929c7110e91492e087923f83de03a291dc10f246707c4074522b89be102a871c2a121c548a67bf8726a43b180c313521188fe11ec68751a9a3520fda8fecd1702de33f28fcd08d0b1d1a6634c86ad08dd47be08881031a29470625e841d23820ff23e4c67b0f9147a601b847f0149479e2c584608eef0a94051877705194796328826ca3c71e843ba80a4a29b077c8a650c7a18e13aa8eec8551141476604c82fb01d1437e7e68f970d5a1a4a85acf8f1a25417e17f8264a0b7046408e8cfea03b129c35a80b6a01b1d443b24f9b80c2416a0c0c1df030242d40a94f6da1be0a327a8c21905193cc602d80329cf7184418cc71f0dfd02b618c86bb015a0b5210bc2dd042e0a8c1474dbb899618ec1fc4d7581ce0354133801d010926d60f9812502c5123626b848c9367076482f8154935b19fc1b4828706b526961668995820a02da4c1c38b038a1d0a4b7c37106b5177e2ef86c10e8d258e23d85f492a33dbc3a349358e7a175c425893506d2477249ac73d0aa6403247ac2010bed23663008622917f13f42a9852290f3219c42d484b89fa212a43bc5f710df215445b484b8aa6421c2918615906622ca2cac71d0e610fb6046808f1eda26d42ca88f5117e0fb443c87ab0c2a0d9449a8357064e04b40d682010dd70c6c1c7461587da1bac43b43ed87da165447a873b06ca185449a86b10d5e479a1f6c3ed0dd722fc3d486ea87db22fc42583ed13061c144378615114121be1f689830e7621bc3d588590b2a23d44ca85d70aa648a2437c8bf0dd7165491d88f48ac70da484343ed917e165447a808f011a1bac39d83ed0aa2265446c85d7040e40540d887a710a10fb6375884b07da158c2e3896f0d461a7c4d689b30c120f5c317456387da22fc4a889ad0d46158c4b783d30a811bae42588bf0c2a228442587d701260244375886f243918562ca88f51eda26d41b28615126a26cc1ab91e5064a08fc4d648bf8b2a16e447a486f8c2a02340488703135a18243188229047e0ae449a46158b2a23d47b689b5117e022c1b2893506ae47bc14b8327064a0dd41b08057046e048401981970c2a11b434b484b8b2a23d434d86b123d226b44b7870323ca16fc4d988a10d5e0d9449a4595909616544d2808f012616b49168845108e20cc438886f130613fc8ec8963135a3db44da872f132a1be42a9862f1adb0eb429049638b2a26942d68093011e48b4423881f10e247644378983011a1d0c2e5896f0d4648aa437c093011e16544d285ad245a211c40f884b0b9204fc437495187da1ac41eb8539123b1bf4317486f87da024c0468541247e0eb41e989ad12de1a8c248484b8b2a26947b689b5011e024c2a885ad0ba648b44228849108620f445b88510bee08044ca88d90a0a421c7f4836912a20d541c547d98a1e40723e8c50f0a7116562ca85c50ac61d0c359896f0b7648422cac5c50b2a1f643a145958b8a1d0c34d86b50d62476449a89ad10e2494c38187ee8ac7024c04687430d361ad435891d90d6624d44d6887910ee25bc3d588211aea47f4248449b8d521d0a246c3a3080d0fb61f6812d12c6023c049808d091a16ac8fc89830b8e17242e0896f11ea2694273922d108e212c40f87ab091e1cec0d9448d891a15bc49a448d8ac612342ca8983093624722cac56307da04b44b18f311ada21ba2b1c3ed12c63db44da808f06ca39ec47a8983026e40442b1856711b225444d2818f132a057c0a68dba8adf1ad43a1449b8a72165442387d50fa11236246856f13060fb429b849b1f3624d22b7c48d093624d435d926712c5158e04780931ea2475224dc96307da12342b1898323f2024c04688d90e8615bc24d4f31a3f2127a437c7050b6a159c411d25f0a4d158e29b83dd1cf626b435285630fa31a94046809123c5158e3e8886f24b912361f6896f091a158c2df923290331ac4374456387da25bc24685630a6e0eb4049808d09222064411886f0f563cc41e889ad23ca))) (q (q (ReplayFast.packedGroup 6 0x319c20c8c649c931d74392465d80ce197439993331c924cfc6335345901241c47dc90750012054a99fc40f0b09392699987330cba33a4207806d00ce3924672933f19cd4cce3999332a687105466f50cf8c061a743114e498cba392276fc6070c6139262078e491e8a038406784f90e86331e2e38ea49973331c65c4ea58042005c7c381429c9333a403680671c923f246794e4980ce33a42078733219e337c20a8cf29ad70374067806b1c923a9410883850386066476f90671ad54d0640987b6a67b1804310533b85d6439a32ec65d19d2103c07080cf00da4cec99e8435085a4d0479593111e854d06399806d219e3ca499fc5871e8a3d5a99ec40f0e664ccc03687330b0a3d2a99dc40f0e66105c21184212676161479c533b88421ccc207865d219e108c07080cf19d23d54988c4f922a712846dacf450e85197632e8423262e36d232ecce9081e0384067806d1b4e36ac27c8f45085a4c446d046598cba1be432c4eff83b233f2707c1d91c1d3bde77b842d082e3c1a77bcef708463bfa709c08d006e02943b9876f0ece417442b8077049a05426a0c1a522a534de69b8e130342350269bc1a5033634da99cc78b02a1363603680691b86059c6c653378e121d1a99ac4690d214cce2b9857511b94ca62cf85e6a64b1aec05884b699d34c5c67453218e864c6601280170d661ac41f353138b821d0a8a9c0a522a604d28e1c6b30d5211c27a7c2511ba93d360368067199a106c66b4f0580da019c635841b18c53abe0098005238531ee036806900ce320c20d8c7a9bfb01b40338c990836324a399c3570e661cc438d931711ae4c640358dfd1d393976358862e9b3f00f403c8d2d878625863fe8764929f1a9469641478292051c82347338e66367c271806d00ce325c4b0857b08a20eb41ab87330aa21cc4383871b262e4c647a7894f1bfb18fc78d494f929e26044c985b509fa053472e4c978e3a409a4b0cc9712c133a603680671bfa3d342198ce89bfb107420d8cfa992f367c0368357262e325c20e8f0492c301b4035806912823abc1ab87310e364c5c4b08ddb1bfa18fc7064eaf829a256a713c27104ea389c1c28e688e674c4c6cf84e300da019c757931726421ccc03593291d714c863998067262e33d2989c7331b3e4c5c036806719ea10747a45301a17a1d8c12a88569d6b13f42904eaf88aa2402399c06d00d646ac1ab873326424c5c38d88d326264c9475a85471d5d46ae38e835326013a361c991aa9cb701b403580671962396c13d8e8ca66301b40358067083210c4658532f8aa6159c4ad532da1760c32713c06900ce373c651816b1c4d38ce035806900ce32d46ec816b1c654cae995855f0aea256a995c8cd0ab6234a6cfc3571b3d4ca613c8f58a64f1ff41e04eb580d601a46ed8eb5118d4c4e463931311954c96036806900ce33d4640854719d1367e6cf931700d201b40358f171e0a37a474e85470e5e1c6c38e93239326251c128890ea643038406e806926424c8c0b785e91bd14c8e07080dd0bd23c5a990c0e101ba019c98fc5e919a94c76669816d18ed4c6e12f879102ad23ce7c388f2a62f038406e85e8a40f038406784f91e8a3ff27aec3570e6137960b38de49eaf14cc3a14e3f82d638fa7a2c0e1019e1acc27c4c9780ce3352634c06900ce32046348c969b3f0d5c6cf4c6982ca31a275ac2791c19367e90380dd01c217a47a7806d262e4aac7ab8eb51e8a1b7436c838f00ce0374067806904221d0c0e28cd51bd2059c6cf4f5781ba03842f48069129e4aa44c94f4f80d60d5c74e4ebf9e8a3af4757863b1d7d3d167a28f4d0c7a3d3a7a2c63f0c823d7275ac06d00d63d5c7a2863f1d694c660368f04a40f154407080dd06ae4c5c46587310df6234c2f4931906d2401c45b88550bea16ac2d685b911aa481c460531981ba033c1ae838b02fa080410885fb031e214446a8843213d4c5e03580690e3a0d3298ac1bf06b9331e1378cc6a627094446b531189421d0a987c7430b92172c1f2530d80da01ac21182791d554c2e645827719194c2613c82811c553fc62e287429b37366c62e82791b2939762a68ff10a41328672e827919414c1e463890f029a23f2982c27504e23992981c23f06494c06035806906994bfe1388cf2a5fb01b403592fb8c0e196a76bc06d00ce333413a8ed6a5f33fc47f452f7803a099297ac769101210741fb800700f11a3e346868f0ca946e60ed91b8a5e70b7c8e952e185be41aa3a7c74f04b1443e07981e30342162c8a5910f25c14bc61c9841307ed4bbe10a92ed85da096289ad135105140de0279036a5d7007c012802b00623d9429e52e989be101a71cce3904ea38d2973c0d501a61b5a972c49d25c70e7423752e1823606840c152df85c603c483a52dd81663e1c05b52db8b1606123bbc2dd0eed4b660ef811d02ad4b5e03081e70f054b561c0835aa5a7167c7cb529d85ca097a1f5c05907ce0fac29a8454a2b307940ab47cf812619ec10c87cf22b209623e7d29d051e1f3c3fb86c8a53b0c2494e86c88d13136c34483ab08e14b464388846a59f01a40ae802701d14b360358267005203a2965c88f10ba1882896c453225a115a964c04b010d4b1e1dc92c58c061882961c1ef23b11476379851d0c4d212e2da884aa5831d040e781cd00a202da95fc6070c5d498e318862f00b6) (ReplayFast.packedGroup 6 0x35ca46bc5c3096522ee06e8021032e318432e80cf002e02d40598d2920da0afc219842700da354446b849d1a8239e4767809304e222ea46bc433084e235a6a8c06d097e12ec6a0849d0b3e3cb26a0c06d1e8134a60ec843302e203d40368d371aa2350469484bb1e8135460678017016a03740108197084e01b424e859f0be23cb26a0c09101263b2c772835904ea439c7904d3780da0b7c17582e51dba0d647604d29819e005c05982a103b204640b880f5007201b402e88572156415c3b1905900ee41dc6d8824b1ae20a3476048eb833601b470f48bb85ca3ef2252c70d0a9620fc91243af875e0764630865d00d201b40358dd702e203d401c840f01c2033c27c84791bfe10b413c8def00ee128c3b28d290ee2324a1d7cc610cba00e420780e101ba033c036802109f23d1423c8d41094a1d0c2e385cb0b8612840cb8d37117623ac6a8842d075e38643b98c931ae538660b880f5007201b4034805d0ece01dc6ff8d69a0ba046444e824b0029354603680691ad237bc70c90fb1925129607080cf081e3d1427c84a50e85350607080cf081e13e4630806d0cba01ac6a08d5109463a8c2168eb09a8301a4036806b1bae046407080cf09f211e47a2817101ea00e40d28c931a821dcc28d905d21ca224c756857d0e6617443a192070b9623b26d8d36300da396c1388e6699d317c46744c93834a324a6b8c0cf002e0b0c0594cc3812208643a84c9381de029263cc045221d319624180a498c718bc37e853e98c3019c0368ccd00ce01b4207932b19ce22e61ab85848cbb103c07080cf00da019c32e8c9318ca22e472384f91e8a31846d88c6298c3103c7a2806d00d601a403384c91c9a31846578c7919c635c40f385490c7e32447278cc30dba19644c94e4f8c7e09dc16f80fb23a60ffc006801325c1393620780e1019e13e47a28067082a36c46354dab80da019c6d54e4798ca22e46d7c06d00ce38146d78cdc9c0b369c671841119e536be672842519d536ae9aa8ccc9b4f106c9a14da198f2105464148b980da01ac45c8da1085a3ac46d3840f1b5e368421688b9192601b46d580e1019e13e46d8cf571d49369e6d78da1084e22e40368f011b4e0c8c73a82711b61378e199888a9b6301a40368df9118e05ac6b88e4e9b5f368421684271172103c0368f451e8d36a615680a69b4322e4632806d1b42369679484331e5d36860368c65117236840358ea300d237bc2078f451e5e09e4463816b1ae2391a6b5c6b1257d235e0368f2e917322e4211841d082e3194207806911ae36946b5816b1bed35ae6b58f451c9a35c673b874291af01b477b48b98cba319420b841d084635c42a481e709923cd445c806d00d601747548dfb1dc61b7432c88d71e7935c60348df69ad735ac1918e7298cb324c20780e1019e009400b8d711b520f9429a8c65083a108c27c8db098cb019c2078025002e0f9429a80e1019e3c1427c8c649b53324c20793591b5235c42078daf0846454c6d84daf80ce454c6324da99ae2019c20e841b18d535c603680671ae236a49a48da69b53324c2078025002e14d49ac83e499bf05ac07a8cde9ae3103c678c0e1019e4c42663c70d0e51324e6498d71081e038406784f90942331c995806d00ce319c6d484171b45331e6b88741081e324c07080cf198e13e266fc11d268d324e6b8865d00da3c446d78e7719be324c6788de31e8533c6207806d00d24cbc21584311e5237e429b854512f5337e73b840f00ce33c499784210832150c209897b0a6e337a678c06b00d233c420e8eb31c0a0c8c2a48e7d04e2243a73bc0dd019e07141084d718cba4db46b88daf1cee4d44036806726d139de788806d00d24d9c9988e77086237e477385451dad39de03693311e863ba4191934d20ce378e2f88e509ae319749b692f31ae2378a6fdc0f704ea0b7c42b8f9b0ec6000c03b4d71a66601ac0348d7108463bbc75d935d1c1535c6999840f01c2033c27c806d00d601a402e8da91dd237ec7568f2b01ee079c13a82df092a128c79f8d710126131481982ad1ced378e979806d26da197403580691bc63c0c6f38e9b1db24d762a48ed784ea243a6f1c06d0cba01ac03484211bc63a5476b8545121d4bce9b6865d081e4cac20780e1019e13e4036806b00d2019c02e8cc519ce31fc65a84c903ce33dc20a863f04ee338424a84a319da315c45380f125e54cce207932a9b5f01b49998daf1b5210c46d34daf884210746d7533380da019c9998c629e2301b49ae936f08421074788536f9e0610c4780536d80da019c8b3935126964da67e48ceaa6a301b403393671f924da420c8cf29e574d4479584351e5d4d462159350a6d7105c21184211e714d9e210936699e3019c64a85f119dd324e2e7806d00ce324c6788ce6a6d301b40338fc919ed4d9e20e84231ea94d9610c906a8f6b0b943da5363860e09d472d4e77864639da9b0c1e521cd4d7e3b0908ea6bb01b40338ccd19a6106466848d78c82235a9adc26f25c14d6629a8ea50a6a4d5a946c5af25194d5e012801707d21adc1f2535599ae105466549518e4a2544446535399c2105467b5351885a3d2a833c0dd019e01b410881990386419c6b8534f86663c8a998c06d00d63ab49988eaaa69b39dc2188e74a6974d2c21884331e954d2e7a184351e8d4d2663184331b554d1e0ce8e12a667)) (q (ReplayFast.packedGroup 6 0x370e179826a8f830a1446c885d0f81201e4038001001a46a26dac21b04d136c6851807a84b73abc12d4dab8c121aac31846998d321a4a6d2c16b2675368607b874e9b1b0e4c1fd474f9d5e1d3a6b9c219253935c67878f1d0cf63b1a6a1c3bb243909261248d431c2935be38f84089ad310741d74d678e3e181c32a4d419a823f226a8c361057a3f52440cd4119e6220467b4d41a6ce4d2a69dc3bb07722b7a69bcc1907762ff2694c101234d33c65308a690776298a674c21d0489333e28785a292a31c244a84cc387364522649c39508f61182648c2211fc931f602384250c3a0f0a63dc4d926513186092903a868b196432a834502c5315614b82d293030bcc133497b80aa02ca3c7c393097a121c021919b0f1e1dcc0a5907107ed23ce00f84048f671a8c31047518e16180496587268e5b15a42ae897a8cbb1a8c7c045d58c824bb209ac0cf002e462c059407380d2019c0398135081e1cb43a88c6f0baa19723a8c40f084601a447985d51b951cb60348073026a103c3968417083a108c3a887b31b6a381a3d9c0690f6612846fb48f3884610743d9c0691c0d1d462078423083a01a407080cf09f2381a396c073081e0384067806900ce1cb427c8ce918f91cb6039806900ce04d42078ce918fa3d143a184a11b41197663d8c7c84631dcc3d9823080e71974039816718a901ce32e813500e631540b2840f00ce381427185d51926105464840a78b5e13fc29040738ea2103c0538073026a19746308c552632059c207872d0a621d0a396c025002e0fa41f2935711e64bf4396858291e701ac0338c9311e618fc65985d5191523ce4c0813111e5324e0338cf30baa326262ac13518aa4cfc0534c61814e103c2c2865d02ca04d462acc610e6522763a38f710e511d4667487508f0f08549ad4751826a106c20e840f014e1d446fe80dd019e019c012801704221e1c1f283e70a621d0c35c80b718b11e1e2e593208ea304d405387510a62103c9904751881e10749ab8025013a1d4400b83e509321d0a3a8c40f004a005c1f284e301ba033c3a885cb042237f23a8c025002e0f949ab84b28bf716242f143f18d961962129c59f032d093620b8f34849720c42904249834a066c69d40a78cba029c0b3813518c20924053865d02ce1ccc46e4249881e0384067824b09f211e409a80a7084219740b38423083a0464096806b00ba1cac44b885526d63aec3c382491ea635ec261839901da09342fd85fd03ce16e4709424ba6a204d2053c65d014e04d40b4854711a5029e09a80a704960fc4469424b814e019c32e812d049632540358cb5026a103c07080cf00ba094c67b841519c21e1c1248ced18ae0e64126847909f1094e0338c9519d233ba125c13526a2103c2ea40a780ce04d49a980670cba059464a840f01ba033c012801704224c3c207931880e719740398067026a103c03480a718ee105c20e8de119e23792053c65d00e6059c6d5806700e619740b3840f19e23344039865d02ce3d32039c06700e6029c7a68cd0814f04d403380a700e64d52053c65d00ce01a40398c77023204d4207824918aa00fc1258479092a333c2618399014e1e3412981e7262e3352053c08d00d6019c65680df00ba008c40987710ea2330c2318215197a19e464f829f05420af405380f11981094e03980670cba01a463b81350232038406e81530a924c7a126c03f011a04640ec8c9301de1dcc3b7905d002a215c12981508497103c07080cf09f1092607080cf094613e2039c24900e6231a124c13508461074789806d1dee103c09a842301c2033c1248f0f092a13e2124c135084634a432e806b1d3e41dc76d80691bd6046401c807700ba024c261839904921e348cf8ef30706390444e81d91ad2093483a424980d237ac0358e9f00ba1d44125824920ae07640f28e4107063bca694c1350846107432e8039081e038406f80cf00da01ac034805d00461d8c3b287f90ee23bdc74f8deb1e26046427c8479092a128c7878d6709860e6423180a7198619e4150829f1d8d31862a488d291d7079c45dc54902a504d60368c61026a3bdc630806d026a103c07080cf1e0e10cc9888f008f0f009400b84951f1e48bc1f24135881e197463081350baa0e143c3816707021e1c036806b11763ac47a38eeb1e4a0b7c07c827526c122ee036806b08664c347558ee71e460b7c07b93608f0f01b403487868bab038406e80cf1e8a08447c384f8875f3694213842d1e8d04d6630865d00da04d471d83af1c6e01b40348dc3023201ac718812d1b1a0dfc72281e505d60ccc8cf91af0f250ebe32e8c61026a01b4096806b1c6209d46c688c6826b0ebc45d85d502691e1e6fc84331bfd04d6630865d02e2103c036806b00d233a47558df91dce046483b827505be1d8c3c588930ab63d0c45e81348bab33a445d83af18c21974036806b00d23c047558df902320dfc9a7909a826b076408c817101ea00e402e87630eca1e2c42b8787112604d428d85d50e6615f245dc3af18c219740b880f5019e01b40358069002e06640d2819b11763aac6fc8d6f1c3a076405982a111d641b415f8e751d9a42f410a82e51ed923ae034806d1bf201ac7558ee71a6e41dc13a90e70ec63c8c3e383591ea23b3245dcc6100da01a42198dff18c210cc036806b1d6219740cc8c61086623ac0d2806d1176) (q (ReplayFast.packedGroup 6 0xf929d2c22503764e8e9c1838ca74316dc2d68bda9fe73fcc943539fa7323f54318539d8c0e0c629bfd37f0d3e1a845a0528789fe4a1a9cdd39b0cca199c57053878c1a182c9c34e4997e20ed45e446f18dea1bc4724539b977219c458053998c1a4d5a9cac4d90bd13e2603988cc9e073c0c7c493949e9b16d47a64f6d8b5e3db214cc023044e0a6407440df81be4e1a811c9d5141e284c3339022a72f025c0149356a72b30242ad8bbca72748941b8818902ba0d1a85fd0bf0b9204fc195862d0e854e4638092989ea316b42fa8f510b211f9e3f38e1c81bf037c14f50bf8b921ac431786fd217d4e3e4fc855f16bd4e3604b809906bd4e2e51d855f18454e262bb855d0ae6282a9c3c033270b062c9ab4f7b9ef6427c5f5538385e20a7a345c35b0d161bfa786c39d08e126b630286bf135a494a77ecefd0d3e1a845a44efd96e61a9c5ff4d659e1a3bf42418d64a703014c05b89a5041e0e329bfcb650d4e2fc29bec65b0cae4dee26f8404a6f307f41ae50678d6e419a4a8c5d70aba25422c9c17d0b254dde2da85ad181d4dd62eb9014a6e716e42db8a90a6e3081c8ee536f908a20f47f4536d907a21129b5c0510165158e7b78562a6d3081c0d753678d7a1b8a8a9c5d322a54d8e2db85ad17d94d8617986e2a6bb16b42db8bf2a6b71c7c30986fea6b316b42dc8aaea6af0d841ae82fb053d4d563599160a6a7424439453518b82143c29c922f073a01641f352958e024a52549c5b90b6e2a4a9a7c5b70b722a329a6c5c10a1e016c02b853ea697174c42288b31ce64d26809934782fa484a79fcf3f053d4d0e2d68b4c854f1a7415392a29e5b1ad4796533f8b5a16e454a524b9fc21caa914c69d24524b1281ed24b207a4c7a999c6a510e94cc627f932f89fa308a995c2511d254c9643e880a9e7f183479f52df8e8e4b7c2fa5321850e0d8298fc6bf0e221d1a98cc4ff24bd4c5e1dd924c854f180c395888f10ba21cc31182a7221d4c461168f80a35f42a48d7530f89b61b82986c6bd0dcd4c262a48d18a5fb0a1c88752f590da202a8f2d1e510c50d564b783710e3a0d5497a52af8bae1d1a433c86711194216300870b21094a3e35092aea46318dc31883df246142c635e928ea15342a43744d41a1621ba241fc855107e20dc38984fd0bae350292fc70524bd4bd66488348a5e70da41ad4839829a20e43cc8178a5db13c437052df89c64b6e35e86e0a3af1c2c8eb52cb89c64b1e35e86e4a53b014c05c528f860e1b9a92ecedf0cb21b9c6b39028a4471a74911524b8c0a1afc33e5243a54a1b82916c85f1a8548961b8835c97ef2fdc35286a3168d2fde5b586a717ed488e350869f16851cfe39f80a10f5606d290ecf7d0571208605088a110421242543c5b50b7216dc543520b80a602d2903c69f0d3a2fe28f2c8370a4d18661d58618a3bf133c23851d78cbe1c9a8eac5531851471e2eb91dca3830e8c26b8470a37b11340278454a35f136c36b51a789fe13f460e51a186fa0d6a8cacfb30c4545de0689176963319c43328b18a323026c7b285390a760e7409c8032a31721bc2fa4a0d8ae615dc5064fdf8bee3f7c3925177832e03540178476a2a7175c60e496780e6259a4b2c07312c926662eb89989dd71c34775514b90e2443a8a2c3690669439601290e4a24f0da43a5510f8d3a475a87dc70f0e4d43960708476a143149484dc83710c50896112821d0c6141de384856923be3dc279acf351165419e1ea92bea0930d2c80ec1f3024a065a7f5cf611fe622fa7f2c8550bf93f3e0be835c9f6f181c7db4fc9a48606d27e3d2d11ee13ede38d86549803174c2eb8c009e0315ac7804f898aba15cc5d94f7189fe4ae26a0c5210a9610442fa48819a8222027b6c4ff23aa3fcc2904f578ba630ea7a9c0ff0ef53d46420884e9e9b15a42934f459fbe1caa7a1c7610e513d062eb85f69e7f087431a4e499c92148279ec05b096d3cd6448908e9e5f07ac0744f2d86361b92795c875111e423a4d9c06113653ca63018f229e4b159c2b48bd69e471c247c04f21911e1c92788c2fd0dcd23a603988e892b301cc4ac4f0f85fa1b8a782c43f0cb13c0e2b385690aa62f1a780c5670aa6282a77bc55d14413bae2ae92989dd3130c8e34ee783c241223a8c65f0ea13b9607c92f48eef03c43bb4e39a61238e2771c08d25bd3b7607f83109daf018c92e4ecf81f24702766c1e723793b2e26591a09d8f0bac8504ec189be4642759c2771f8d1d5e07c87569d6303dc7e74d438d3a350a6b4c4e31ad131563578c549b5301046d44da78846369a756d36b1e553aae2d7928e9d53078c96d4ea58d3a4b1a751c1e7232939f6083901c9cf303cc8a54e7785ea492a73ac1f10bd1060608e81809ce716b49164e678d66449a72dc0f322ed393e173828c9c9b03ec7db48af898622ba454c2e91151229e03288a6914b00dc4524e078b8a381a6f7c5c11bdd324e25d8c929c8f07dc63d425383ee094a722c5cb264938ee0f6815c9c6f1a7490e4e318602479245fc5b5117d387e2d79222910703b44414e1d8e023e2270cc6ab241524ce35389329c2b01448a2468b8d163faa709c6410e9d381e0c785a49c0b034c06a829f006211c26ffc4e105fa03a26fec4dd239537e61ac838c9bef154c2904def831e333a6f2c21b04c90ade7be82b69baf198c11686a511b1) (ReplayFast.packedGroup 6 0x39ca894c5d318360d741b08369050e401c4588873221e444e7fd845f17c543d60c7835d06c23f541928ffb12d143962e784fb2411434e2b485b5214f0cac096909ba5061caa7fac66d1eed2f263818bc89eff1a9434e8b529eef1c947bf92969ea315dc77b4d65907622325f0c719029a17445f0858e97cb1c4c28285dd23f21d2a5d5c02d2709269e421858e8db7026c86943559ea21c0c5f28355013e0d5c4d38325064e063c0db813f037e0e3c1c5874320520da434d8bab1ff20cdc8b386db10ea468c7fa88b1213635925f2cbe51ea30d5404f8357134e425c193817d031e04fc0db85e107160da485391531ea21d2c45888431eee427c60150a7973228d460e915325512f965d58be490ef21dc3a55097936a057c016935697570d541ab89a7064e05f40df813f036e0e2c1b490971ff21cc438385d30e9622c4421909f1eee2eac73950978ba6425c45888b3108620f47bb93baa12f421c8038b949acb421c8038b8e97cb425c2f08355013e0d5c4d38325064e06f409681bf027e06dc3a1838b071e40a47e88ff90db6459c8d18ff5278a11447cb909b1aca2f9449a8bdaa137175c6008be5171e307c58383bb2655425e0c789a69fe7222442088751162421c9a3909e9ef716b42af926f1ec13dce09f83269edb04b484b4bbf8ad62efa7a8c7130e2a2e4279fc5d322253c962e985d714553b460f7835c8cff180c33f4e49a4e24d5a6d7c5c5031e48242d3937927291e663cc885897ef09443214be1a6da153233ed2d10cf92f66036912897af4efc7bb4bc9a45a1fb25dfc45f0776029c7b6883502fa21c497e8360976b488c5fb4bb38a0a17449b7909e96eb1ba47e88450944346242064a098776029c84d862893770eb472e49a786ae4f2a4ccca211766157c504498781aa17a204fc09f031e4eba4bbcf730e5125a62e2818f06ea0e043a192c101aa38142f48e06927b20dc44b920e901f1c142da92a28c671c348f0443781ca13e2155c12702bd04d65f58f7b0ba24dba06fd36d1ec1027e04f8633026a027c85f80df086e261c9e689a681bf42fc09a93c9272e027c3588437273e008c012817d01be0d6c1b482ab12fe1c242b4874312de06fc4a583271ece0dfc44686e31ede4a92155c5d3279a404c4b488b108be210c7394135826a027c15589bb086d0aae04f8999086d04d609a809f055626a421b46f1825a0caa22dc85111624b7a155c09f277210da09ad117013e42fc378845b09fe1c1437893c9272e027c2e986b1086e1d0c011802501ba03844bb893d21ca04d406f85e708be3e146bb82ab1da11bc685f835506ae1cc419283270e6e1c1c7ea81b70aa205f41c583690b5a174c3a588b11166210c9d4883d1ce6117c9de46338b960f5435b84f1095a439421b445b931610de9cb93c9270e1ac49d78e5d0c62062c853409fa17e4f1c04f845b0c66303c5e48b151e4a1c243388725112a203c88b8bc91c922fc427390f5086d18ce22d809f217e16b42e993cd16062eec33885730e56225c42a91170bea139c5f0445b813e4f1c85f8c1b17ae30ec2da91170ba64f0204fc63316ea445c85f8bb50ae60cdc04f8bdb15fa139c338872b112e215460085f4813f4dfc5da85730e121c0435887431e7e06fc19383510e52223c44b881b106220fc5f283b509ce122c290852708b61bcc28186f101261bd43388ac5013e2b52378c5730e121ca444b885509ce17f44478831076a149c44a880f0de210dc0b889f08de315cc3848729112e20fc42a8895101e223c418881b0e020ed427386f10916148429384370bfa024c22d86f30a0605c404f8a00976b2ed42b485b50e121ac4394888d112e3dbc42a92df177d2dd631993c7222e2f2c85f8c110ace2c5c9e486b10e863cfc0df81bb0316062419383510b0e28ec043816300ea31fc6338165192911ce26784728c674f1c31991170e1242fc9e68b750ae61ac479f817d0e52223c44888432696427c5d5c45f17b12dd685f93cd1756117c9a588910d621d0c9d28b751e063d9a319d117278e42fc19b90bf1b5e2f8c5de863302fa3d426d7cefd0c6605f49438847109221c445b89ad0d6236bc5ea8d6b075a3fca9e7d347250d4f362e985b50e1215a48ed884511664d249434daf8ace174c2da93c9272e4e7c0be9287108a210c4198851014e17d41d6842709c618bc6d79386a7834f045ff53cb9faa0c929d4c4ff1062210c2908523250e0eb4096817d27513d462e9845f09ce3c0c7a84ff389fe16d47808ff30a4128862ad857514414f2609e8243065548f62eb8bbe9fb7159c91e8fdaa78f42fc9e2c357278715fc39b53c1876a139c2b39003014d4efe4228833014d4b7e38985d725bd4ef65ec8b7d273228529ddcb8b180e289c9ccc5050ba23fa2319d39926ae3f5400e803107ca18ca4ccc9990e654ee639985d713214ede1ed8632a76b1bec2d353b38436196a874c87521d14ec626c84709e7f0d841ae82fb1e7d4ebe358939ea74b48941b893a512dd4e069c081d2a75b08749c153a18c0e18ca94cc6b11dbd1b0e3588636866f16d49d0409f8e1e4a64394888f112e206c4398855092617d42fe809f0556176c33f86c30e8a0cdc0b28f9aa75706240dd8fee9fc33f8439453a9a7323f549ab8635003a1d040e64f7789fe3dda0e6c1cd03a2040c05b4f3f9e7e0a7c9d3c01d0062))))) (q (q (q (ReplayFast.packedGroup 6 0x3d0e38e83489e6b048c37f4bb382fa2eca1dbc709076d37d66fa8e8b04f2330225ac5cb09693bae30486af249138367fd87430b8a11ba701c5170b4537d613b828119592f8614b924f222e182435782970d261a5c26d846f073a08fc31a4bbf9e6a4cda5d5c37322bd2e7626e8454972f2e5c2ab857113dd2e5e5a5856513d92e568f5835a970f2d545af855913f12c5638c850508be16c42ee899b26da1632586c455237a3e82491c07312452bf60c785a695a30e6c20446db89b61b6a515c29f06b5266e2ee899a934f1c244589242933714147f349698e2618cc3a343b78e261c545cb435586ae0e2a0e9c813104d04d609a85af0b622f8a09acc110b762fca097c3b70cde253a055c4ff0a0a302204fc0ab013e0d5409a812f26aa4d8a097c355026a172409780ab013e04fc19581d312c715744d341d38e12454c394888d112e3dbc42a874b0bee0da4100835b2012074a1aac99b21ea178404f80ab025e26241aa89690b02425c8a98e091456401c459889112c638749e68a2294570da4199835b19223ae24d3c577145926262b489858aba300a4b4cb87279a2e624b1cb991c3a28d249dc7011dd504be0558355013e04bc09f832b1faa063c61a817d13362e945208bb3185124be7f6838e908f211c22f914a916f1acc1e9911090f70da47e7858e90a74d6c01948338bba177a407c70f0a051f9e02d83e70ea700c41224633a11615322efc88f111a210c7b793490b1d164634e822d1fe9140e301869d0bbd127e07e877a87671c247a14331a10e4a4c45942a7a55a223209ac50f1b5d02ae09a812f015616d42b493cd054e266c1d98b6514722e7470e888f162a1a942b485b50cda49341dd8ffb17e104d604f813f0b920c9c19582291faa063c09a83510a06127c2e987091faa05f428085ad04520cc45868a31172a19b470e8f81111e1bcc4d343318ba61c2428085ad0452180c1988f8109f619b42c78ad30fce276a281c4670e12140c35284670e121ca4446883b111e21742c88b1514722e74610866d0bae3e043798fe88b231c242338f771c6e19b41d68ad513ba2c1c29f85d709f63fa2281cb65158a1a747fa45018aba18ca233c55d0aee28aa09ac13f06563f540be832706aa0d442808135148e2ea45d98c2e826b2eac7ea818902c6063c0be8134866308a429f83ad00b638dc122885b043a3ec47b7835b0e0e449a09ac3550bc2174c2d682290b924d543a18135140a2e145cb845f17ca3dec1b48201270104d62e985ad06622fac50f850502690cc638a86030e06117c2338591075a2114424853f116e13ec288874b10f611d41988e028a0304fc1aa832b1faa063c2808ffb26b9140609f832b1faa063c1aa832706a22e7c5d5818902c6172404f93550a0228ec61185e1029a175c7064501962e19bc5e58bf314762c5c611938b0bc205342eb8e090a02016c2249103190209e46ed4501829a14fc6fa84fb0a223fa423a883d1c06214c4b144679c6e117c42d88410b210ece2da8569054e4f3438481990d3a0ecc4078f770e4a08a444790d310e64934280850323ea0eec1df8467125e2b143a9822b0029119e1168ffb15e10ece4cd866d15aa27747fd8e1d15e2223c1dd885d106238dc7b68f4c854f1c240c7835d1faa0da4195812d0e52223c44688311ede148c8729012815704bc7bf80ab13360a9c607898513124ddc5138b8b0ba615dc70e888f111a225c44888431ede21549a59013266e17dc2fa836906d60db426080fd06ba42ac3c2817d10261fdc2c7850b08c611ec3a886c8854f02ac7bf812f0e120d5404f83b308ce15dc1538f770b5a4d0c1168afc88cf180c7bf870913da4c444ec42a78c061c24392888f112e224442e88550c420a9c5a685d3269617d423d8ffb16790a9e3848f770e020a9c1168afd08be3fec57643b3933619b457e8ad113b238747fd88911f96117c9a540ab825e1c240c7835d06c23f549ab836905f60c9401183b306ea0e047a880ab0e52119c4468e071ede491a2efc66d262104be04f8355025e305c87a8c350ba616d44cd8a41174a15ac419882f109e3aac2fb812d04020cac7ea817d211a0da41ad821d27450ece0c7835d06c23f544b48324825f0d5490491130e06027c0cc85b521ea266c2ef8b73127624fc59689f916ce20cc2b58bbf0ba620bc42788891692029c75585f70ea6172c1d983bf025a04bc100801503a60cac10980af0489266e5d591288bbf444c87a83550bbe30ec5d48a470ad620cc41780a707763fec5ff48338ba616d47b78841279e401a2efc355222616d4911883304523f540be9287108a211c42f88711a8638dc8fa83b9252e48b42da92870ba6210c428856b0bee082410285f5109222dc27f8715211a2f842ef836b13361dea419c4ff0b6a0cac096927102fa4a1c42288331d5614941dd92979ff6287a938c32b025a0d741b4884b1466174c5df8eab105e3dbc803922d9ff62e12911c355222643d42da8a3b0ad6488c1148ffb17e60eec6a18863106e4cbc290522386562c5c096822d1ff62fcc1dd91e51a854826352869d16e547e62eb8c22a11b16d42e99287211a401a8f0c5d31475402e805882ea2270d545d590f51822444c5c6912992de0d446489392a227306c894817d22260da41ad82871ff62f8c22f8e7325a2443a889c17d0ba6401c45888432226) (ReplayFast.packedGroup 6 0x502611082f904c9501e6f2804d01a63e82931c12524c550160b0815f01a2006c042540389ae0e8c2065401a2064ffe1a88057064d213631e92ef0f7e213433953fda3a60fe49fdc00d002641aa992d3250d914fe626684c10be94f3e35593cea7ef197c32253f58d6a0b4a9f9c46923994fc608f815ea7df0c04135539783f2058291bc5bd2721409e07b932d00f52cbe2e892368ebb1d746634969897613aa198c55d066124f62de81310a4d249e493892b157e25a48139397169219b43388b43165e4a646b583ad07960f5c8de8b3d14c216f4193812d13d615c449e8526a72f409c9558968a04f25a455f90270e362d249cb8b3ea04f25a455f9027164a0d5c5a4866d0ce22d0c59786071ad60f5c1d68b3d13d615c42da8e1d111e20c429084fb0dfd4b6e1cd840492d32afc8138b25168a199c334866316922cbc5a18357167e1ac439887370df215442bd8e5d167a27ac2eb844509fa053496d8968a04f409c64b8b48a04f2afc3338b450e3e2afc59f902716924e5e336867116862cbc6b583ad07ae2cf42da9396a13713f42ab909aa7db1bf42d185a707564ec29f5c4d908dd2e5e09f922e970f2e5c5c353e99eca14e29f3c86b11690d7e1af838d03d64d229f2c351064d4f8e1a88324a7c30c6c1c64d4980b635229cbc557272e483a9efc6410c7a3c1a6d0c2df1b411d6e38a875b200d4f7661f86a317fd4f6e14d8293013d4f6607f84eaa1a3017c8684c7d88f631f2510c40d144200c419f8268a193043403381fd21914f5e1d18fcd21be183c20653d581320be407453d389860e641fb517588724672215c42b090645d29e8c1df02a544ee0f3913a9afb05c40b58d7c989f34cc62782791a454f3e3048692999f17046674e5182d6373a6e4c0f700f5364603680691b8e15247284d838ffe0f0a634c06918d237246c8816b1b0537260b381711b914f2e389875b210d4f1e9dc8f168a1316dc43a4119823214242a64e3f9bd238fc66a4ef19dea190477853c188b21a429dfc68d08e14ef62b7809ea777175c2e98990a773175c46953af87ae39729d5c5d7128d3ece7d987b2a6a716d42b49352a753059c0b28c98a74b21e4322500da01a01ea941c4fd25061c929d1c54923514e7e35a831b0dc54e6e37f852906554e5e447939590623ad29c9c06b00d21c7c1a7538786d247b28fbc6af23ed4e162718450a7031ac49bfc3d7257d4dde32890f49dcb12f47724edd85c63b726adc6a91ab512d605884b495fb171457e467f8d3a19fa45bc5c7116d4cfe2da933ea58b1a749624da981e236a2701c5c51c0541f635c907c8fa317043e85345823e38ea3c7c0610f1d4c060319300828f01840a34cdf80c2337a82bc06120ad46ce0ed91b2896301849a244af89621d04257506f8c8241bc2ea536f884e00f403c51a982d63b9420e8fb91126004400191a8a6db013480753338e064cca437c5f510de1d2a9b1c0591fb2050a9aec04b01094d6e02c83e4a69304448415343845218a291dc2f7247535066a086e09b3b367466981671bcd1d863b0872a9d5b174c8034ce79d5a33846738cf69e933d647a4842319e93f6e2da8fdaa65f1bec0954101820202da995c60b07a218ba872d0e50c6d4c662d79318a62305c40b28c74941715c42b68a0aa3f3193c37f4e858e3e196a738ce7126223a1249dc5b7127541f630682390c613dc62e991f89e7718347b64f1f8066062c1ae4ec39d0633dc1388eba9cd34efc7b84e6387a2144429f4d5b8d961a4a5f1c5b50b6e2f8a6abcf3b1e3d352604d907c855335247618d5b055239a26a4cd4905460ab46ab4d499a920a9473153118e8a3a02982c4d30bd14bf62da85fc9e773cdc3a28f3aa5bf1bec9be52d19f5e1962701c18d1c054ab617882f70d254a9e0278086886f034421b526383e605728f8c56927353db63588630919b1ac48c688cc9cf3010c73c48cd8d621d0c46681bb038a494419348cd9dc208fc4664e4b99ea3ae413a8eec919b3c0c04f86090b963b8472586b10b0e090c04391f122aa386436586cd119a06fc912839f1ed9233604c81cb064e06240c5835906a24eac039816318ce23328f8c6090b961ac4931507d873a00ca770ce4b0d623a9c35891f1013d319e70d8d8f18ce05ac6c04ea786360b62725c6b10e863fec9e481c903820cac193835d047e0dfc93286e89c37386c63f81711b8d386e0b281671929368e7258ea719c23b846d1907d1c354a8e1d4846ea52f0d341a481f902b93c063a590071e013b666698ed904ea3a6a949c2ff04cd49c69ca85a6a4930c0c36b5247a5ce1b9a921c701254548b6358916899cf105467340ab81564cbc608522390962b8288bc6e9222e1b8a8ded1bd1f1547d6358823f1dbd46f609b8326a2bf1a9c15d4cc19982327c9828e58a2970d34894c1270dfd449e318860b0c1a0cac869c137006533068698cc09eb73d6c79387451eb1445e26a84f8a227134c27c51118dae1b9a480c073120143d6180826692ef1c244bb47cf85da1f3a44ec709113937ee0318dfa8ddf1bbc29050e587ca182c31850d384f609bc656509799ae3b6c13a8e9e830f061c0e5508b8b923d9401981390a753fd611f82d89fcf174c5eb4fcf81624a9a780c711174d266678089989eef175c2e98b0699833a2c9828cc0900f01944034f6d8e421bfa7a8c1c70e85)) (q (ReplayFast.packedGroup 6 0x1efc3fb86c90cf219ec689859f1f993f1605d863d04ee1ed43df87f71f8a19e433d8d13224a3f327e2c277113e0b7c8ab84c1099a345468c8fc5000a086468382fb21923134861807a9f8b18f413b82df1f8a0962a44c7df0621521e31e827728f65216048808f2907341ca40c35919fd51f633c86c8a8f70b7c031906b0f0640cc109821910fa0a8468386c906b219e49ab4e578c7a410472b512584ee075406393ed09c63acc8f78d0103ae0774a3e4eb389ae01b431e827705be476468382190f6a3acc3df904b05461fdc3b18d030d9219e48e084951a1e46dc8928c4ca7db031c68a830f1a2251eca3f93ed1a1951fe0f481e128fb34642cf8cfea8f70e8c26b8f9708ee11e433c84eb22ae21f441553ed9a2a0c3c688863d018e075416f947b19fe077c0f18cfd1a3216742cb940302c20cbc18c825d0c1e1efc9f6882d08f24f62a3dc59f1a32079c67e8c6198c2342a820c00100164102323c63903e2137403686511a0a346c16f8277113e1b4c8df80e91a2a0424626843321ce191c68950e7812612ec87746478c8e19340f886ff0b3a407a76eccfd23fa439a765d4791a1520461878d1a8fc74a04683430f85c603fc25e806508361f8c76e828104ee09f46268d0b1a0a340c87e904f1a0234340ed830f1b760e4400683990f0a1dec68987f70be211e47658d190cf24ec2187c7e31dba09f46818281189a342c87e8d0104ee34148278d0d03b603fc171830f054212f4032880b20e221f483a8ecb012219e46488d068fc718ec20d82e3097a1f7c3ed87e320e220444168dbb07fa3b2c9ec83910732175c33c84791a264ec468c4689897a132c68a8d1d1f5a13d43445479a8f234040ad812519fe07841c08d0ca8f3075c4da8cfea8ef346ca3ac2731fa2340aa39c7451a314b0635992c0a8e327242b489cea8df0c94193946d80ae050aa35c9f328d31a9c50c54658d4627aa8ebd1d710ce4fda8d0d1a128c9519e140827b1d05519632893ee9c7b25dc4e74dc19c7a323c0b78dc0a7ef18049fb4dada8ca36b42418d14a8cb121c23d8d12a83315ac60d513581f244d44b4530b82d60552942c3931b75488626f93770ca200c4206509983b2151c0aa5097803e101a737c0ed2509204e40984ea904f11ec4b4867b1027209c409846292d311ec4b44e5785da09e48774e39a13213aa6cdc19306b9357600883f69a9b327c7378e9f04e2335a64fcd4d04f209cc64f4d4d9cb209fc6564c5986c207d41ad4c5398b23534629827718a1353613c82811a9931666ae941918b136666fa90969b2b38e49858c988b3316641ae4cab9c4609e46444ca784fe09cc6454c9d89fe48842c64c5b9b36316c63582751b31316e6ca827718b5326e6538cab1cae326c6538cab1cae32729aec10d26b932ae653827d04fe09cc6554c9b84ee326a956c6a9255a1b3c3715463997217a230ac615014d338e20e841119c55186085808892fb15a42ae897c882713f42ab852284930924209545f8aee4a5233ec45f0d3e19f42c652ed8d664bb26cac27905023652a2ec3572555516e35d8f86875f108c1d74e5784f20a0413f8e56a8b314142c754579a0618746875455813602648a8510180ca03cc8805453a0e20fe287bc80d1db5229e45390f71d5148c635b9230a8a31adc317544f8d3e16fc43a544d806606541ae4df99bf20b528aac0990136455262ac29718aa0b5c08280b4a8970c941938057286551261b285b910e9511e7e8838e9f57167c7d55445831e4892992d32507f9435686a93d2910b221431054438ec601daa20d0d500f950fe40187fa8947128c8e4543d81f24dbaa1dc21d1a9128962bb8a24a87313dc37454378da64d22a1ac6d30dc540c607f9030a8670a5c14e824497ef1c5c5fb54319d3e37ac1998ef2a85f07ac87653e9a0560c921d4c3a90b3a11da8a1c01d22854de602880b8a4771ae43184e8f82120842735c5c707ba14e2730c4e12475381e2348e06997307dc9bc4ca79cc232e46534e619cc209d41388e6a9cc3398413d8e8e98df077c0eb8c6e900303dc1408800a65b394413d932ca66f174c99b4fe38e1a17447f146338e2618cc3a541018b924fa2024c049020149960299264a52314149484d5b8c1e356aa16c6b70c6d50ae2e4853ea8531b2c8da542781320bf49a4542585d60972709c4cb1c2534b601e8395090634b4837c0ed00f53b6e0ed80fd0f093996268840a9c2338447378edb04de3a7a708ce1104fa09cc7454e119cca09dc72c4d8f8b8e150269fc7050b7a21d269acd350342066c69f4d359a6a06947084d89803e0212209cd171b1206746c742319a1e341468884cb042a0e4c209906e8083010415682311b51506613a8d54a63b0c8c1c74e51807650626ecc28100fd331613a8dd899474c740bb816b1bcd31d663a817702d6377263acca318e931c663881771ca1328e0b68cc498e3328c0b68c70a84700dc0515421823a054aa0fc11d030550762c4819686170a9416e830a87430e841f3541b85ba0c3aa0cc27b00ed330e21c8cc2a82f0e6426183f8a82b00dc03c4f0d899e3c32a09c0a113f14c4600d94129afb07ec0b04c5d9afa4c4462e503185c640c476e5413805e0f9a852cd0d19fa34148528d06a8230594685540f81220b74a06c2a32065200616e83108ef320043bc5197821a465aa05c6b90c5d) (q (ReplayFast.packedGroup 6 0x34642708fad03fa53d473a94d30229541626f840ca9930ba468e82dd1a123b3ca7a54b9a97218e49f754b9817a532468490292972340aa64c2dd2939525e44f94a51a1a52bca4b8d06a94b0b8417794a4a95f0b7417494a59a12347408984d521d5096e21182790c7e096aa4ed4091a0d10a608582f304ce3e8438f8cfd008e3404a638d1b003e00d4026804f28ae342c19c8d0d0852343c68d8d15084a011c68080fd00c2042c04494b10886344425e83932992201483887fd29ae0f0c68384791b5a1a3c9d892f78be23462214c04f1a1e18e40238d010216346c19791971a2e10a40b68089088234442a390991f763632883d4ab04fe340c685833d20513e8e087910488c712ec1ca8462808f52bc97b8d110106346c0238d17294a34547c88d0f0726342c87e8fa328ae007400d910719fa151ca8290f5293a3472a82d3a1161152be68d90fd295e340aa7fd4731a394bde041806702124bdc68c81f1113e1374074830121d6022422086e6a5ef53fc97b55038e8a3472a80c4411b123e4aa7fc083296a4dda97bcd1d01064bdc426c7451a1919d619990350f7e20342a38d8c8107341468d81090106347433a8d091fa202247d08d03081e013c139884c8ceb19d46888d1b04ee042404490fd081e10f47cfcd03109b515c42640839a0a346c08494a91a1219d46888083011243f421e94570d8652ca33acd1b04ee011c68b94a51a2a3e446878393083e18fc16f81091f4243f401a8d0328ae085433a40479a3604248cb808921fa34542218d031a22011ca528f9ea5ef342c17f833925ee3e8a751c40f085a101c1cd8d0e8107137c084806701324b0c17e8d0d01d2441417581f103d633f468c833320b6020c3c9903f29fe085412b82731a35020e7518d170886020c00f937aa257227c31f863d1a2244ac68e54ffa1fa340aa7dc3011a3a039c071874529f903fe17c8d0701220bcc68483011a3a018416d80e701c603fc260878521561fdc3ce86c90cf61d146898d190bd616242cf8cff20b60612a7cc1e500c20ccc98d907520ca1ee4007825ea6370024005931aa5b3097c3c892d88f9f131c3e754c783b2076c894ccfd06863432767c0910ca234440328d1b01d6035406880d3019a3b3c626810d0212536c68a8d011a1212f416e82a304fa531c8194ecf8ca2344468d80eb0076108c13f807b0ec61dac76787e11a120b74151830c9d9f044c68a8ecf097a130468886511a393b3e0878d010226345407580d501a200ec31c809129f2344476794fb05ce0ba46868d1d0c92193c89494ff19f944a61a1912902c553ee02f8fbd10ae33f40eb81db19fe34341a189b4a9f3043c68081131a2a035401d8d1b086652ac31c82290ed621b468d827f086619cc2f994572396345aa7ac1131a2a53e4075810b189a043c68094f51a0a034ca808d1129f6099aa80c10f1a02042c62681131a2a03ac06a80d1235253fe2a494fd8bd23462a7dc03101aa1032a7cc4bb097a53de68994031a2153d60b581d904e24ceca79cd0b29e30dfc68654ef82d652da146c2dd05460a32a76c549296d46960f381e303ba33f467f91a51a0153ae40194931ef23d8c688863907fa108c68d54e9860e138c10094e10229539e20780eb1a2a47bc086843f1a02313468b8d1b02ee3762a72c4c11a29538e685904f1a0553860848d01021a3454a6fc4432985537631e8d1aa9b7019c08580e8a9b3076c1708856a9af02441739074a9ab02fc06384bd097612fc2608d111a26346468e809b280639843238d08a1e70b7c1728d0921e6341aa69c4d50bd1534605f80c723de043c25e84bb097e13046848d111a26346468e86472805533e1d18f8c9e63437479854cd9a16532e19e8cfca9930fe46dd86390c7e3474682808121e9531e0ea81d903ae33f467f94c5824a0572a61c5f31a2d53062088d0f009e103c04354bf87f252f631f8d1aa97704248f78c4d083209ec01d94aaa97309fc01d896ca96f058c67e54b584360caaa59cd071a06342416882a32965528e00e80312946042408694b0a96709f456354b19a2e3454a53c5f31a01528e221840501aa0212984cfad2611432626490c91a3148362e49218808f0e4c20c84bd113e529ca54861d1a1203fc97a863f1a0a0c0402383f72946136c6898969241a31f2a51c10900ce44140748cfd03e24c22023c61d008e0e4c40287fd18fa528c68954af84fa52b6a548d08a94720343b6880b10da1064a558c4d294e52a426d8d09294619caa55c0f900f5528e31d8d1d0c7e3414180806b101a1db4838889f097a019407f91b72946313408480e903aa07bc83a82e11a194bd697a83f8a9530e146854ed183d63b42a53cd1d061e34247e8832aa94b04241f784e30aa252942268088a94b013c7d14419883a10642088c4d1f3f345c7cf8d0ea94718e40498d130122341c1878d1d05fa136ca50c68d0dad44661519118a93f0cf4685549d8c76343ca2b84151b764bd697a8672a937103c20d9488a9330af41955497a812524e19c8d0aa9133ebc688536581224d923c0c10d2912103c3c05489a91203ec87e8d00a9130bb4a4a94932911525613b8d1aa927190426590710f720fe400985d4a92303fc1768275083a384aa47cd0f1e1b1254786548d81f60774a43548b913e3eb2864c4c3097a344c68a809b219144961ac8d070f6a) (ReplayFast.packedGroup 6 0x224c26285451a263ebc21f8d169d9f075407281f303f633fc68c84c51a260e8c346916308ed22ee05f800d1a0a07547678d0d117634640fd81f119fa36966d28d009d9f07f468c88bb898a500c689459d81f603dc258cd01008e31321d4c1d503f207d40fe8cfd20b622ec68c422385c60c420aac07700fa03e421684231a2a343c2f28d10817b07b40f58cfd209a33fa040c1ef03f207d468090c119f90036006949f0751003600684b1044500360aa8d1d017a034468d80811a2218ec8d0800c81030ea40aa8cfd00c2038ca5a826708521c7c3258d091a16347417180471a0203ec05e81d50672343437f8e4d0fb6474468987451a3216742f0400d87520cbc0238d0102aa347467e80810852342407d800d0f1b524c686408181a20202111c1551a3a33f405e81d5189a26cc7e280f50446345c970925b1f721da403f84351a35055667e80bd01a2038c767826704ca05549bb8639065e34448d08c4d02d6340468581eb03e207bc82d8d191a1a1e3489d51a19a3633f40238fa101123404026804f081e05b468794571a2e465c1c98d15097a4bd2767c0d1003a3e847678c4d19fa05ac11191a11a2d393e21980f9097e43423c6c78d0f2a4164406932d0426086c1108d031a0e393c15183851a114cb613393770c72344468d84c908461a627e2cd0103de34340f88d19017a3b3c0aa95029d9f34040f781eb04420d8a111cc4d017a03d40b58fc51a3a055410d8d03007601dc3b1878b044607540fa8ecf20b6054a7e2cc4d02d603d40ea906909624cb400080030076415c68182e304463f14684532d82d602f425880f503aa4cb403b800924f54cb64d9805f017a075407a84b121b240bc67f82ef03ea3432970cc4d1a2e42d42a28d19265a346a479c0e501a2110c4798084817b02f467e80d101c64b846268fa1003a527c13252e1817a33f40718d0b24fa0cf46f240bd81c6510c19792e1189a02f44d9816b00ea3474680927d03d607c410d926b20b634649bb86391a2244ec2a484c90f2a20341fe544381a2038c132801d04363e8493e8c4ca5c34b840688261028a346c2148d0904fa44cc68152e181a2038c0408266817b346c62680e304fe0a046818d0b1a12379419e833919fa02f420fc3851a01055607182671a364ddc6888265065e18e40ea80d1083e4b846268423265a3464264949f19fa152434c8fbb02a94cb60fd81fd03e233f405e8d00a5c3346c7d09037009a4e84a2b89de883f4ddc68880e304ce346c68b841f04ca0cbc31c80d125c24cb468c81fb03e233f468080bd0a8e42647d08795009e20346c68d0ea65b4ddc688854313b54b8668b81f903fa33f468c854513b5468662681d50436340c01d927d234234340f781f903ea07f46808cfd20b6346407a854500ee410c0a951a184420da48d08d0103d60d8a8d0c2211a0e0b9c1b48c4d043649f40488d030076017c0ea80f5205e468468c8d1b03f602f467e51a189924684688527d9a0609fc68d50b59a2e47f40bb81ed1a0126ce4d9816b19fa07e468681fb28e541a626584c1098e344468a8d13203710fc7d749b39a0207bc68681f128e51a662a483fc89630cbc1d4c0e3296a0992006c1d505de132c00685491a3207dc67f905b011e415a006c4b1136602440068d0707fe18e494042239a3602f662680f51a1a075407180dd01ae02f468e9069075209fc6818d0b0436379493c8699067e0cbc31c86491a221bfc21182231a3207dc67f905b217249f43ca8fb91a1e20343b48f3100f2145c003888707f2345426190b4875341a405e8d1d189a03d468681d501ca038c02f92e1065e40a4681803b27de0994a0480770c72193c32882131a0e1d8c3b3901b1a220b9ca6b87c712da13246898d1907524c2e33c8290a5c302f468e8c4d01ea075407292e11a0600ec86c807719fe1d8c3b281f70f161ff468c930b02a215242a280111a22345c328922b2396500c21f8d0f1a2631f468a52e1817a347462680f51a1a1a646888423044601fc68c876303ee1e2c860d0b919fd41a605e8d1d189a03d468681d501c63424170828122ae0cbc8609068a2af31341408d0d05c203d46f28d0300764cb415082a31a0e08847bc8f63053e344431c868d12da344a05ecc4d01ea343405e8cff03ee51ca7decfbd100f50240488d068d33038c328926a844703d40ea84230a92132440391a905de0b8468a8d1d03ff1b7468440bd817a0754626808f03fe344431d84cb08461d54970827f0436340a0ffc201028a05f40ff808f017a039435e8c4d22ae00c4111821b0442340c206827f0ca63ef480d84c70d32344a8abc11d017a038c62692e10982131c68a8d1322ae0e8c0ea80e501c631346f2832f24fa343c21c8404a5c3047404781d501c61dfa05ec0e501a2038c06e8c4d017a0ba417782e31a0e34346848221258607e40fa8d0119fa33fc0b58fc522af340c01d827f21b244ae19782649f8b0df48144eb380be0bb431e906b10ae0014a2147f780da227c07491d905b60bfc17a8d071a0a342404882192256096407b92e10f7e3f143fb843322ae345433d8eb31a25439e176827909ba134426b8d191a2a344c21980f90bb6439aa7ac0f921a11a662ce869907514c267d08c4c9d9f0884683821b1a0600a401194f50ca23b3c9848d10a9eb086c68180310052008ca828d110a92)))) (q (q (ReplayFast.packedGroup 6 0x33f26e4c63d21cd3696016800d296e13041278639006201846d28dc91a0a08846838d1b01220ba43c1885710fa209436486790cf6344c26b847108f2526c2754dc99b4a093c1098029004600341768dc90122024c6838d1305e2087426b8d0329b603a4626810f04e2340412c816b20961d8c85e4dc985da0184260824f042641d43dc825f1b5b0ccca794da58052008c0f381d903ca34646808d0d09ba39da6c6c2ed0a92190496c41458982132c2638d151a22344c04d889a802307943b38061049e535c683876310060514004801110ae0bac1708d051a12363462692810c7219444438d109b1b088421494088fc70794030824f02d631f46c687630ece200c3c58151001200444d98d1d2442344425e888729ae18e43f14d8d849e3626007807898fb0794030824f0002001c001803b02a2340c3ca905d24f2203431c88871a22194468e89b389820bbc83a48f384ea372245dcd0f1a220e4c25e80650136103c127800d09b222ec68e94a91a024e14033810b29b643ac87882f51a0a341c686864103b6514ca6b48bb89b2138c00682f729b61142449c4df001a0bdc44f94da87530b7c10a82590f6e1ff497b84df1f5e37f42028d131a1e0e4463e8d1a83ff0bdc84141f381ea05dc03c41558122503205ec10d0111020e68d914f07460e6c68780831a2a12bc6d68425140d020e8a7810d1b11020600682db05c6536c684400d81023134006840f02a9020600680bd1a2a003e2198d1a801b02f468a824f001a341400784bf1a32020462684b11b49020605e8d15001e12ec68981ff1a22020468b84431f5d020605e8d15001e12fc68c81f1294d003e05e8d150106340444980bd1a2a093c04088bb189a020c680800f075233f2007c00d1a0a018c05e8d15049e07cc0ea82eb20ea1ee40ff8d110666097c00788f320ae07d60b68d1683e702f468a824f03fe34440068d0501ca024c04780c11a2633fc1d181f303ea07dc67e8d0d1a3253e42a284050886345a45dc0831a0202f468a824f001a341468d82791b4a4bda041c0bd1a2a093c040800d1a0a075404181eb03de313467f8d0d011e0bac87784b184f2346a127c0f901fa12c2040c63903fe344405e8d15010231340238d0129be093a12ac21d057a0a7a127c1ff1a2203940688d89080d020631c81ff1a2202f468a800d1a0a018c0ea80e5010222ec203848d0736344c04992110ef502060068d0505d609541278d0d1d660d0404048bb8c72003468288bb1a2e42d468d8279218200047e248bb83fe34440068d0503aa0394071843b1a36343c13c8e57007a347486880910126341ca508d1287f710448ae41ff817a34540ff8cfd03da34041d4c1fb25ed07fe05e8d15097a0034682806303aa07fc68b83a91a0203f41fd85491a3207f40fb8d0d19fe416c1758333011e41d482b907102d631340aa88ab881e112468d91311a1d0fee05e8d15075234041fd88939a1a07f497b43fb817a34541d48d01097a03f40068d0505d652f4a7c43a9817a345425e800d1a0a020c0f581f103de313467f8d191a1a03e42a488aa83ff02f468a84bd001a34142a381ff1a02020c0f581ef189a33fc68680f9115507fe05e85f31a2902f60068d05017a313468d83fb1a1251d405e8c4d008e34047638d1703fe1e544d98cfd075234442208892875305b40068d0521320ea445d49b387f6342405e8c4d1b1a346c0068d0501a207e47e88d0d1a063e841758215003e26cc12c4ec787f6342405e8c4d089651826c6c7bf03ff20344498d1b017a31340068d05081e112c22084471a2e3444687863f1b1a150c2a381ff1a310fee68d80bd189a011c680800d1a0a075413b82df01f6224c207844b0882111c68b8d111a1e18fc1c993fd1d9e13243df8d19101a07ec1fd854719f926ce31c863f1f263442449c0bd02aa31320ffc1fb19f905560688088817b346c0068d0504f207fc07a8d0103da07ac0f78cfd19fe34341998893017a3b1c3c98fb9000a40fc3b481550c725092449c1ff01ee34244d986dd1a3907fe449800d1a0a09e40ea81ff1a2218fc21193fd05d6343475983a90683410c03f41ff801a341413c889303aa4134689809322c607fc4d990b51a3a3acc68691a119fa4dec01783411a154686175833320a618e49154eb383de07e4680816b19f907fe8268d130126003468282791b4a346444981d501ca3acc68e90c11a2e07fc85b91cb1a1d07fe0068d0500c607543b181ff24d143060068d0504f2369468c84352181458e8268d130126003468282791b4a3464449840f087e345c85a90c180fe1d8c3b3878b1dae34340fc81f519fa33fc2a2905b27a141360068d0504f2224c0ea8faf081e10fc21c8d0f007a395c68e8fc503ff0b7c0ff4fc5a16a0034682806303aa40bc0478cff03e607d47e24e5784f20bb472b46578c1e1a3432b4893801a341413c80bf1b4a34642628d131126103c21690c09127413468e80bf1b4a34642648d1111261d8c2628d1300fe01ec85a803d087e43066878495086d36960068d0503aa07ec0fe81f119fa3694686504d817e03240068d0503aa13348348d1903f607f47e2cedd1a193b3e064800d1a0a18fc264825d1a3207ec0fe8cfd11770ccc6864893a0961e6c3c580c9001a341445d86390f6a096412e8d07001e3b3c67e83331a1a07bc0fe8d011a32) (ReplayFast.packedGroup 6 0x347426094e708090c363d187f506664482061c02f018634743de830d2a0a3442186c465018634741808d05061a0bf46838219002a006c06982f71a121254a5e8258892b09d4984430d88ca030c68e83011a0a018c0928cff05fa341c10c82f71a12167424a80e7011e005408b802f0f6e1ee482c879d20ea0a440c284c30cf20c323dec465018634741808d0505fa341c10c82f71a1216741818d0d01ce049467f8127002a18e48c78d111a3609dc87387bd04b1030e23280c31a12049417a82f106c50c362c484771a25030e23280e7024e00bc1868d0501863444329840c81870c34682859d0fba31347098d0b024a33fc0938015005a0cf406182689c270a0468d47dd88ca034c8b5430da92a167424a8465024a33fc0478015061a34642668e13189a53740238d0100c616743c187e126ca341c17d8e4d1a191e1e2ce86410f0e340c40887811a2919ce72b8d1a861b167400a802f003600b43ee84c10996131c8268d151a22344c31c914922ea533c2078d0f189a346c8db8f9f0ed61f84436830d21c619ca3eec0630b3a12540928cff011e00543c187e10fba34347098c4d008e39346804e13892a049467f808f002a1194073802f001a384c688864120a60cbc0b04e13881a101431c8887881e43ba3eec59d290e346a24ac46501ce034c0928cff024e005401080270176031c0f181d703c234646808d0d1f5a011c73b82ff1a3a31346848d0504ea165c6888e132922103c20b8d151a1e444c24a91cd1f81165e00687f71a3511960178021004e00347658d05110e03a4075916308ca34742cb8d130fba34447548d0102223e8c6848ecf080a103c9f68d1a9d9f009c010800d110e03a47548d0123de119468e8fa31a1213048b180eb1d9e34347658d05024a33fc047913128f53aa63ee8d1108ca34740138021001a221c074802f1d52130468a84f7229144c62328d1d1d9653746824ea9824a33fc0eb8ecb1a0a119468e94dd1d963414031812519fe023c00a80270042003444380e901d61e0c43e80cb0f42165c68984651a3a045c01781850b1251f423b47dd88ca34748b180270042003444380e901d63b3c6868ecb1a0a049467f80150c82132c3ee8d0103ae45b23eec0eb008e47bc20c8e131899165e2328d1d098e009c010800d110e03a40758ecb1a0a049467f8015022e44c4a7e4465910e00340928ecf1a1a165c84c8d1322c6009c01080e901d633fc00a81171fda342418887dd0f3a3aa423250998d1a0d822cbc8871d9e34340938125005e492431c918f1a224684689909908ee470c2cb8742a343458c0138021001a221c07480eb1d9e34347658d05024a33fc00a84c322da075c680804723de10643a78c4ca2db023c829832f272d44c6031808f2261458e01388871d96453e68290f3a182346a443c12521e6221c1b0513183c6032c3d08ea8a1e703547678d0d1d9634140928127049e420c68a84d3099e16a48798cff049e34542678d1309a634642c584d11a3a1964682824f1a2a13446888641162543ce2588c4d22da342a443cecf1a1a221c685833b28f1221e25c8ecb1a0a018c0928cff011e005400d80cb0f0641d43d0903f10fa41c48798d1d229e135c2678d111a2a190444380130baa5254684947d005a526414f4887897203541fc88872261453e0928cff011e005425c8ecb1a0a018c06587a121e6347483a907101aa045c00d8d131d52346426e84d31a223454320839921b60fe4898cc4d081e0212879c11709c2136c7e28d18a1cf078400a8117005e08649b287b5030a130c3db85891a2641649858476a183003413b82791a12536c626509988ee11c42e185a2a1070084013800d01d6093c07484d51a29413626584c729ed3b3e09292129d97527c82646538c96194c37f40c39aa234742658639011e346c2118ecb0ea9005616d802d002a030c13247959a2a47bc089810d1a023424626816b08463762061d0991a3a420c68880c3002a032408b8027001a0cbc86086390daa354468d81270a2e33f42f58d1922763b343ca8d13101a1a3434c8d0708363b3c68a50c1802a0b6c85ec02d04cd426600a82db005a099417790991a1942d601790b4a1070054841878d002a00bc1778d1d216b1944a825099a9260052841c01505b6413601682648187005416d802d018609927e2cea91a25030e00a80c31a3a0bbc3c64fbb9f76055a061c01505b6045c01680c309aa137c27084db1a2a344468c8d131f8a09b4197905b209a33f42a4913b1f773eec9e9504d805a005416d8fc5209a09b282dc41d29823132826c12506860d727e2c0c309be344426d8d130732138468c84d51a2a005406481170c72346c20d83f9100a1e747548d51025233fa061c2db002a00b40618f9384ce354632491f8818700bc00a82db022e00340938517025233f423b8cff1a261b5c31c86511a22229c2f58d18802b34141758d0d002a030c232d1931a31030e68282eb1a1a0b7c6848027002a008473b8d011f2603062f88d14802b34141768d1d09b6344c26f8d110732138468c80211f2634541728d0705be34241758d0d0192030c060811706b233fc2c58ea90f3e1e94838881708ca19e46a88d03042a005401d8c4d298252fa7c9c2ed1a3a003426a90f29d9f52bc1728d0498c3079c0f181e919fa33fc6308d0c9d8f00340ae4eb382ba)) (q (ReplayFast.packedGroup 6 0x84013800d01d6093c0748d1509a6133c68c8ecd1a2503fe01680ff0d8216744c08d088d8305f407f86c1005a1e5417c82ff1a0e343470981448f2b03fc85e46c1810634440618021004e003425c84cb0992347468c830101d204ac28b8fc281ff00b407f82ff0c8f524c13240ff81fe346a0fac0c319fa023c0ef801500c246c20a2c0c319fa023c0ef801500c21e0c3fa912081ff05f40418d11018633f40108027001a03fc1809083028a12e425e80e91a2a47bc3ca8113021a34043b18d09189a1e2c85c816b065e455a0a2c0c3010605f407f83012106192467e81df011e34440308015022e00b400680cb1f721b0489d8d1909c217ac28b831904c903fe99786550dfa04aa05dc4d11a29020e07f8c4d0f4618e40a280c319fa00540178021004e07d468283331a1a020c05d81e703b2077c0a48d191a0233fc26e83591cee341c684821904ea096482587631f3d020e0618cfd028a07d46828d0b06663434041846586fe3422041c7a308ca137c00a859d010618e407f8c4d04ea4d9468380c319fa05141998d0d005e0d6467f8405011e221a232c0150b3a020c3d1863901fe313413a93651a0e030c67e81450666343468e947b011e520217dc2f505f63424683859d04ea4d920fac145065e00b484a940904ca342468382ff0b3a119468640ff8f4618e40a2832f018633f401680471a0207643238d0d066634140fa8265088203fc68a464783ea030c67e80471a02076404187a30042009c00684010882538468a8d1b01d2093c18182f505fe347468494871a0907d600d80868107030c67e801b0c8e31347188d0d03ea020a718c647189a031c3d18639028a0cbc0618cfd005e00b41998d0504ca03fc7c68d148107191c62684b9005e0084013800d010603a41818d1d1f1a5392041d4e1021a020c68a84bf1a3107d60fa80868c8f12e40a2832f018633f40108027005a0034765864723fa05ac8348d011a3a38c468283331a1a0c0ca6880e89d9712e40a2832f004e00b40068ecb01a6346c14082791a1243ac6824ecb84ca3b2a323c647017e12e40178f9f80fe103c202464780de12e40a280c319fa00843b1904b1f463454a6a86471a0a346c19982791f3e3434685837f02293e8e01784b9022e031c0618cfd0ec61e2c0a98405001a10fc68b854529f93e7e3d18639028a030c67e8021001a0ccc3da8d0d23b2341a767c0c319fa0084013800d1d9d1e8e01787a308193b3e87c81131a1a43ac1998d049d9712c46824ea9808e529a6c4c3591a0d1e8e0a2832f018633f400a8117003600b407380d50972137426b84d109be09b468c8d131a2a347468281e70126093c1998d0d1a161e8c7cd8d89010a0e046268e5782d634026c4ccfd081e07d43398c4c8f47134468a824f018633f403084b909ba34640f3801509ae344c04988570ec60514017814d0a8a102468b843b0886343c9b78c4c828b051426e8d19018633f425c81e709a234541278117002a135c68980930bae41920a2c02f028a10123c9c047010605b468041458186103c3d18fb90ed2362462687931a0a05146848e5723fa10ec3dec7bd1a1d395e2ce8dd91a351f3e21f843923fa346c85b8d0e8c8f130485a8d1c828b00b4006864705e605123c9cd89189a1e8c7dc87690f2640fc20780150fe21f3c68480bf0c8d36260238441088652c23e7c40f002a12c43e7807a8fe309d447987cf800a095a3d1c0c319fa1e8c0f38d190f9700342f447a38f96343420780c319fa005408b802f0042009c0a881f5081a313431c91fd02d610fc6808d151a3639dc12794d50f451f2e20780c319fa005408b802f004207940a8840d0c7207d462691fd02d610fc6808d151a36535412786470f47192c682879f8ca21b9a325c2792082414a0fac047088607d46804647818633f40308015022e00bc32582f705e60bd41788d1d1a0a343468381e50122191c83a824f1a2a101421f8d1b0c7a35cc81f84410f2631348fe919e8f231e446b9464b818633f400a81170042009c00680e91136536c075810f1a2a3134680816b03b2054482b8fb900021da46c444658122030c67e8015022e009c016800d03ca1194684864b1a0a0bcc3cf90eb29b6043c6268d0102d61e8c82b8145828a347432882668f470bcc360c02d2255192e3cf80c319fa0ccc10c84651a1207940488061002a00bc0108027001a191c3e5907505221b0468e82f7112603a4626810f1a02346c0b590c1208911960618cfd03ca005401784651a0a0ccc3cf864a88cb11943cfc4dd09be53fa232c46519fe04a43298e568c97191c3f8836e8c8f1ee489b8d7288cb030c67e81e506d20a1c08b8465030a16243cf864b1a0a191c6898fcd0cf252548524647822e030c67e81e508ca061400a80910b121e7c3258d05066641fc68c8061005e103431c87cf1ae634743dd86470fe646e4680479f89ba135c68c858b1a25192e00a80c319fa079403082870f3e49b443e802f0f46347472b86390c96437c689867b0d91395e017840c9c270cbc134479f805e12e43cf87a38ca210323cfc4b91a3a131c9eb8d1288cb030c67e81e50122018400a879f0f421d9c065830d1a0a1e8c23247dd989a1ef68db8d1a8f470c0468e84c11a2a41a425c80c3005e346c7c68405189a103c8fe8dd888cb12e40178021004e0034074840d0ca2) (q (ReplayFast.packedGroup 6 0x84013801503b207946808d0d008e17ec6268d1d028a46fc68a9491070634220a2c0e71ce900560fa8d051a16051468680831a2252f400a949508c900560fa8d0500ea33fc00a93651b1105160418d11018633f40fa8d0502da3464199825d04be34740a284e1297a00540fa8d05004e43cc829425f84ba07d4682816d1a3201d467f80831a22030c67e8061002a008432083ff20ea414c83887b9292a097c6848013042a44241fc8d031a2a10747e88c4c87ff05b468c807519fe0084013800d0126344c26c859f1f8603a212ec16d1a3201d467f800d01ce097404993291a2509761ff8d0901a607d468280c319fa018400a801b20ea1ee412e8d1d05fa341c24a903484bb020c68880150c82525412e43ff83ea34140418d11018633f4030801505ee0bc468e8d070c82024481c8d7283eb05b468c81f505f2341c1808d1d012200541798d090b3a030c67e806105fe34340f28785102e0c34073800d0bd50c3603a8cff010634442c4859f115e344a0fac16d1a3201d467f8021004e00340fa8d1d09c203a40ca8fc283eb0c340fa80831a22030c67e8117005a10a4626841d217a18e41fe88091f72099419791590f190c360fa816d1a3201d467f80831a22030c67e8015005a0ffc0a5865b1a3a10a4626816b1a021754689830d0ead196e03a8cff025200b47c943ff83ea05b468c818500ea33fc09480c319fa005408b802d07fe31340238d0103b210a468e8d51028a09b419790568853020c68880c3005a099468d8429061e34221ffc0c319fa05b468c8185002a045c01683ff0efe0794686802d0c8d17ee2708e748bab13647d543ff82da346403a8cff001a024c63d8d1283eb05b468c818500ea33fc0618cfd002a045c0108027005a003468a91bf09a6340407481d9021a31340b585e30b3e344c049877e830b0084013800d01d6093c07484d31a2905b6016816d1a0a061417f912b02da34140c282ff018633f40f380831a22152403a8cff002a045c0fa9065012236220fac02d07fd06160b68d05005a34340c281f50b3a342417983ff8d820c3631c826683eb34340418d11022e030c67e818503ce152400a9065028a540a0c2c16d1a0a0cbc01694fb04c905b60618cfd02da0ccc1868d0c82db05b468480831a22061468e864103ea030c67e81e70a92005408b86c126364192186c16d1a120dfc68541f5810634440618cfd022e0bc417a8d071a1a0ccc3c8913a830b05b468480c319fa079c0418d110a92005408b82f7210605148328185066634041c18d0c828b01d467f802f0122024c68381451a2506160b68d0905ee420c0618cfd03ce020c6888549002a045c7cd90650f2a50420b6c0c319fa079c0418d110a92018400a8117003616740c28c4d008e34040fa8f9b0f0a05b44068d171156021a0fac0911a0e01d467f80831a22030c67e811706b23434199913b222a46e20c2c59d018633f40f380831a22152400a827501ff52f407f414589b61a340ca847681ff474c9fd83fe80eb020c68880c319fa018400a808f03be03fc68280751a120c342ce8639028a34642a484c90f0a203434c83ff081e004c1c9906b1a1e09d49538c4c828b07d4686802700ea008418680ff018605f499780831a2205142618d130d12196a0a2c02700ea34240a28021001a16742ea80e9018633f40ef808f00c2005408b90ab0f3a06142c48fc283eb01d468480ff1a0a030c67e833303e901d603a8d1d01fe34140618cfd03be023c0418d11002a045c0108027001a0bdc84185d501d2536c0878113189a340468a816b097a342c3ca90568bab01d468e80c319fa077c04780831a22018400a84b909b6138426a87851a26346468a880d0bf50c3603a8d1d018633f40ef808f0106344403080151a1216742ea8785101a0c3426d84e109aa344c68c8d150bf70e642a4905b07ed0c360be8361018633f400680751a3a34240a2830d01fe34141998d0d23263464013802101d216740ef8015011e01842ea90ab0f3a045c973868d1f891756684814500ea34740be80831a220084013800d0972130c0748d1321324b9a186cd09028a03fc68280831a22030c67e8021004e00340fa8d0d061a12e425e90c901d247bc626888b1a010c36684859d00ea34740618cfd03be023c0418d11002a045c00690650a92346417dc4e10bd107d60a2859d01fe34140fa80831a22030c67e8021004e003425c84bd01d2345408691ef189a378c68041458b3a01d468e80ff1a0a030c67e81df0106344408b800d06060bf46868d0706660c340a28185099216248408d1880eb03fc68280c319fa077c04780831a22005432084cb0baa17ec684859d0f0e01d4626833305f634322fdc5d501ce020c68880ff1a0a030c67e81df022e003417882f51a0e343410c83331b1a22a468c87b70f3a17ec0c245d58106344407f8d050c82030c67e81170042009c00685d501d6093c0748d1509a6133c68c88a71a2517560418d11099603fc6828641018633f40ef808f00c200543c18785207e203403a87a31a1252543c385d5189a004c00283ff029a40ba3d1c0c319fa03fc6828dad00e91e5619994f080eb020c68884cb018633f40ef8015011e01843c2880d0f0640fc07f8d050c82045c82b905304be525400982151a120fe4681840f00ea3e6462646c1810634440618cfd022e) (ReplayFast.packedGroup 6 0x21602381f480c7227c0238c4d001a020c17b8d1501d2093c21984b909be136c2708d111a26346486d8093101641c4406903f0eda021405e896d0076340c93c80631a0902f60238c4d04f209fc68292791a050216006889f010634540238c4d09b6344c26f8d1121b620343b6880b207e41c404984e11a3212e4219824f00c634143278085220e01e467e8d0b070a395a042c047189a005401e803b1a1e340c040c21b1e61018e0238c4d002a003413c8ed704b601fc686832f29de0e0c6804047808e018c1518d0880c7011c05e863900c634440408d1d1a36227c0338015001a021468a84d51f2203a4687830105fa0c0c20a8d051a0e34348cb82771a2e19d47594085808e020468e889f00ce003404283010cb603a2023c10d1a2a03540238d01001a17c4a7e40bd80c6344468d889f008e340405e8d050c7e030406980d501d6042c08690c11a12345416f84bd08361b0477f93fc818302f40408d1d113e011c6808067001a02140608d08810b341403180811a3a346c44f8067001a09dc04280e909aa190468a40859a3609dc0318d110c7e020468e80471a020bf41818d071a1a02143da42a38102347444f80471a02019c00680c181060bdc68a864701d1013e0278fa0817b020468e80471a020c049f7928121ea49aca638d07003a340c7d0809100c634440328d1b01d6042c0868d091a2a0b74151827d097a40ca031c0811a3a018c06080bd1a0a528c87a40bd9a36020468e88931a1202f4681827d05a220ac3f0859d05be0c4205ec0bd00c50b460608d1b010234744498d0900c6043468a859d09be08c4a70840684630e6c1d18d0f1a2610944b440c18182341c0408d1d1126342468d86511a0a09dc326863900c6043468a889f008e340400a94e90462340c1d494c28463019c026821d231200ca060c0811a3a224c6848d1b0ca2341413b82df0c72018c2ce87b50f721f7c88c8d03017b0134a70808680c7020468e88931a12137c68d889f008e3404033800d01d20b6c18082fd060634146838d0d04ee0864031863904b202163dc87df1c99018e0238d01010234741818d0d03b60bf468380911126342468d83011a0a09dc03182db0b3a02f468a8e4d0fb6215c25d8d1307465412040cd1b010218ec688863d1a0a18e404280d32946099a042cd1b010218e431d8d11017a345431e8d05008e3404a6f80851aea425a05ec10d2a01020668d8081018234547c891971a2e0b4468280bd1a0609cc11840bd818234540408d110996346c7c88d0f082a0e4c1fc880b207e02f41688d05021a019c00687811a120d1468394770f690d1627790f085a30d141f680bd010234442658d1b018234547c88d0f082a0e4c1fc880d021a019444f80471a0200349408d0705d20b44a6387850b3a0dbc68442d1a502341c68d8dc31b6a34241688d0304fa0a8c5644345810234442658d1b018234547c88d0f082a0e4c1fc907100ca1af444f80471a02019c00a800d0cb217ac026821b0066184432a83450e3e33f48149409205607646848d071a1a1674a6b45eb8d7a020432c80bd018234547c8810d00ce00349d085eb09de4f522f5cd1b018234547c89457017a043444f800d29660dbe27790ea817b030405e8d14818302046888d1b061e3424a308ea91a2e02046888d1b061e342420d824f008e34042248d0f0d1217c48388d19105222ec4b48d12810302040238d0109ba346426880c08103346c44f8067002a02041b78d0904ee09f46828d031a16013410d8033074a194c510436f8102227c006810b21d651dc6824081913e00340408d0506de342408590ea86df42c40868441011102060408d19109a133468d889f008e3404006948d1a120bd4a6d4081913e02040238d0106de031c0ed81d71a1a449467f436f9a36227c04080471a020dbc684859d0bd639343ab8d0d19fa521c26090691a2a345c22087928bd7018c44f8067002a1f7c3ed87b923a209649778d130426340c1d1804d00650dbe44f808100ce003408590f129b6341c17a8d0d06de0ccc2f5436f8f6a1eec3f9836e8eaf011c68080151c9a343481d8d0a8d83011c68080150be242bc68c4689897a1044897465b808e3404323c4e125ed19066888d0505be093c25c88111a3a138468c905b18c252f49fe45eb830a33f20aacd1d09c23464032824f0972086c1108d031a0e0b740aa842923491256684859d09be135c68e8d1304ce086c1108d031a0e09f43e4442983ce07a489443398056346493c8d0300760ce426b8d131a3610cc13f91351a1e0e6c2f68d170876102219cc339001a4b32015c4dd081a00ac68b8431049e00c41c8839b0746343c68984bb250243d468388271a3900ae26e8dfd001e343c2069403007a00ac6898d1b07fe3424140913487ff003419c90ea867b05aca6643399b86043c68081131a2a0c36685832f067a0ce467e87e31a19097e13a82df0b3a005400687670f7201fc3f891fd065e058a12eccfd03ca3b720ffc6090c6907d60b68c4c830b0054763416d81ea34042ce94ac828b0bcc32340c383ba49a2041c11303fd01d625c87ca802b020c688807519fe005426484c31a32391c689401583ea34140b68d19010634440068015049e16740c28d151a12039c76782f705e2178c68e8d070c8235cc9a0830c802b020c68880c319fa07d4682816d1a32)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23ca05ec03d02da109c86887630016412c12b4075886205dc03f4035800603ac07f40038182344403a800309ba318468c400380ea0304688806d0006341401a8047189a00340c28cfd03ca34348ec8d07017a052475840bd818234440238c4d006a000c682827500ea061467e81e51a1a003403691d91a0e02f43b1904b206a053c4ed40bd82c634540608d11008e313401a80031a0a09d42ce816d00fe343c20792da80eb058c68a80750182344403680350006341416f8047189a09d42ce8015001a088c68381e91a1e00f4213816d21a21d8c049800b2096344c12b84d7065e476405e41e98446341c04c80750182344403680350006341416f8047189a09d42ce805f001a0e6c0f490750126344c26b80e905fa347412786392082103c7d7424f80063414a6e83ec83d3030468881e9080a011c626805f006a16740018d0505be030468884d71a2609d426e8d1924d21f6c188422382c6345403a80c11a2200d40018d0505be011c62682750b3a017c048821926ca49b483a86390f9a1d9c0b68d0f073607a424692e91a26347433d829083d3011c62680350006341413a81631a2a1d9c0b68d0f01823444207843b04bd05b601e84272955058e03a80c11a2201b401a80031a0a0b7c0238c4d04ea167402f800d09a2058c68d889f01d20bf4683809102da41d49b287670c7246dc2f28d0e82db058c0608d1100da1344006889f01d20c0c0b641639a36058c6898d1d018234442688075006a000c68282df008e313413a859d00be00343fb816d23a21f6c111416d9a1a134400681e929f9058e0608d112806000c00680c11a2201b48308035060e34740b683051a1a01d468282df008e313413a859d002a093c2078f0504ba058c339871f28fe195c7e6424f818252220b6c0c11a22134403a8047189a00d40018d0504ea165a03ac0c11a2201b401a80031a0a0b7c0238c4d04ea167400684b9030a01d412e91fd1a1a4764683816d1a2a093c12d8d1d0bca343c01e80770ec6346c825863d0f6905b60b68d19006a000c68282df0b3a011c6268275030a01d412e8d0d0182344403684c109763474689809b1f59096e00680c11a2201b41278d1d098e344c25c80350006341416f859d008e313413a818500ea097468691d91a0e18e43da8faf20961d8c3e7424f82da346401a80031a0a0b7c2ce8047189a09d40c2807504ba34340608d1100da522a0b6c0350006341416f859d008e313413a818500ea097468680c11a2201b400684bf099a131468a8d1d1a260c0c830407581823444036800d20d2347403a8d19097e131468a8d13087e4184369848c81830304063816c82930cbc00a800d029252da060c047189a00d42ce80031a0a0b7c13a94bd0182346a0a5c015001a052c759416d806a000c68282df008e313413a859d02da18e468d80c103eb13240aa416d806a000c6828047189a09d468d863f08460fb46d0905102ab01d468c410b80be215c83a90d1227e1d8c3dc800500fe053412b400380060bfc17c835a800701ac00680031a2a41846898155021634420aac0031a2a01ac00684d102a9042e0018d1500d600340858d1909a6055644f80e88217000c68a806b1a3600d40238c4d001a227c07484d51a3a18ec1718c6120c5000e0358035060e011c626800d1a36227c140843301d2042c24a8d11061e34740aa84e109b609b468c8d13065e10a4a6685491f764f4c001880d0eda0212085cd1b006a138c183810b0f3e3442085c639008e313401a82810b3a0c3c68e84db0daa344c86d880b0fc220041898d070542324201acd09006a346a05ecd0d066652da05dc30d1a01021620e94aa80c753bc6804035808e313400a800d113e00d431c80bd00c634141ff9279010a340c01d80bb1a2218ec2118d1d00f6136c27087631a26346440193d31a161524a6594ec81770bcc0238c4d067202ea031c035113e003431e863f1a3a344417b8bd8806b011c626803500d6341413c891b1a1600d41bf8047189a01ac682827900d205b467e8015001a34349c981e5267653bc20f8d0a806b227c0238c4d002a0034031803504f209fc6828d031a1643ac814821b067e413c25c816d1e62343c0858d111d1a0cf420f410b9a1a347426e9472806b018c68e889f008e3134006825b006a341432c82ed021643c40748d0703ea0bd404887b51a1a1ee48258763049e01fc0c28cfd23fa079419990690c95093e0238c4d085a10d46878d171bfa41a476b8d18806b096c0318d1d113e011c626800d21d612e401a8d11049e345426784d3292e344c68c82d12052340c0b682a285a3011c6268093084610a40b68754849f011c6268423113e005412782a31a0640a410d871f1e62343c344803d101a1db4a55403585e6227c00a800d1136137420184011a2a346416880351f6a09846d242d1808e3134179889f001a226c68a843329561dac43686770e4617b42c28d1684b7227c0238c4d001a096c68283ff05e649e468180850546344444d83391a290a8e0238c4d084600ec25c8015001a25b403d8d130ec613644018d1907fa1a64a6694ec84b7018c68e8047189a0034176810b21e2341c0fa87b520961d8c12d8d110996030212dc047189a3a8c0238c4d00fe01ec01e81851a1e47f41cd843b080d042e1768047189a12e404280c11b923442060c4230e9d) (ReplayFast.packedGroup 6 0x1e61b4897680eb0a5c6ad407189fa0eec2dd852080c7006c09b81cc808f1abc14b8696806b05049a6832a805711a48b74015847a050419540118d763f3a007c6f906910036181923e8017041402980b71f0e41b2004c04b22f9001e25f80f308fe162c0c187a50f42205c3ba8461000e0292002c0f52745000e35691b480030014197800d1a0a061467e8001000600248148d0329925272004c005065e0034682818519fa011c626800b1a0205ac00080c9000603ac684811505c60b740048d1d1a0e344468d8f63297218e43278d131d1a1a3ca474005830a33f40238c4d001634040b58001000603ac0028d0905ba0b840048d071a1a344468d84231bb20d643b1910b19fd00160068d050002061467e8003001e34340028d072992340c10d8144800b003c686800d1a0a00140c28cfd008e31340058d0102d6000c075835919fe436401d94e2801f000c0898d15001a3414002818519fa011c626800b1a0205ac00080c9018a03ac1778c7d1a3a01dc3b1801126710036685800105d6343416f8464800b000c06a80d3019a453c0058d010002000c0668047189a00340028d0d05c252946848d15061a018a005c0010006043c68482e11a1a0b7468382e31a3a0b7c68280c9030a33f40238c4d00123444005876329d615242fd8d188017000c0878d090012344400082e11a1a0b7c68294bb29c5002600082e11a1a0b7468382e31a3a0b7c68294931ef1000600180cf00020024a6a91ee801300040238009000604540058d1303ea344427b8fae801713140aa40098002031c0c28cfd000603ac06a80d3019a011c6268113021e3454680800902d63414685837f1a1a43cc99d400983ea34440238c4d097e130468c8d1d0ca200aa002d493008e3134815927c8003000468280091a16413c1954001808e31340008d03042a000c0758009001600143b1904b04ae003c3e380711a120a346838259030a33f4a4283592602077c67f400f8002340c10a800b000a1d8c82582570012000c0758047189a017c0a4948510ad00160008d03008e313401d800b030a33f400180eb00ee01ec0b58d01001e47ba000c00b030a33f400180cf008e313400a800102d634048f780750ec605b468780050f7e1ee481f880d006a02440498d072876344a01ac047189a000c0c28cfd02d634048f7816d1a1e47f4075805f20ea4b5c0a58d191bfa344420e913d010900160058003030a33f40238c4d000205ac68091ef00ea1d8c0b68d0f00b60014412810f1a1200248fe80eb04b2095c31c8149029a00d468d8d11290e08c421d92e91a3900160238c4d02da343c00180cf019a00541098005006602141cd8d1080eb00240238c4d030a33f4000800b000603ac02f904b290a215c0a481df206a520a000c00b000603ac0388d092186002c00180eb008e313403b8079000201d203cc003030a33f40ec8d0123de079c68c80eb008e31349b7807f1a1e10642188d111bfa345a03ac0711a12002c0c28cfd000603ac06a8047189a017c42b9075205e37ec3b187b9000a01fc12c840f07e618e42058d1080e3002c0049485030a33f4001810f1a0207640898d1501d603540238c4d00be215c8178763007a01fc03a8d0f083a345c8e58d108017000c06a80d3019a43ca004c18519fa000c0758047189a34340f2800b1a12043c680816b001203046824009830a33f40238c4d0006002c684810f1a0200248148d031f7a018e0238c4d205249f2005c009008e3134005827b04ea02ec681821b1a09002e00180eb008e313402f818519fa34340f2800b20ea1ee442b8763001203540318d0f00f23414199933b20a61fc4085863900e2021489c8d1080f300240238c4d00f200ec681821b0006034c13240798012061467e8d0d03ca011c626805f000603ac00588570ec6034c00a800d205e53bc68091ef1bca058c6814063808e313401e806280170024686818519fa000c06980cf002a024404980010016341c68980791a0608746a48d0f0176018c3b1904b017a379468240bd8666095a05dc00301a6011c626827504ca3412031c00301d6011c6268015001a05b403b91ef00c501e6004818519fa34340238c4d04f601e4682833311fd01e64038009830a33f468681e5000603ac0678047189a005419780bd1a0a03fc04880930012341c689822100f2343c6a48d03017634548f781131a0234240b5814e817700540488d070442024c6898003019e3524681808f19fe0024000832f030a33f40f280eb01aa011c62684e30176342408a814f23fa058c3b1878b2396344489d85d51a31058e0238c4d04f6000c075800f00f5053e0a890431ca101e607f800900020cbc0c28cfd03ca000c0758047189a053c6848113021e3454680842702d649ec03c414f800603ac0238c4d029e1dac3f08d1b05020c420a7c0470fb903fe197818519fa079400180eb008e313402f88570ec6042c05d80ff0f7a3422085c00301d6011c626805f1a2a47bc0898d012366342207fc18519fa07940238c4d000603ac06780cd002a02ec6848d0b067e0204681803b04f6003c86840bb8006011c626810f017502f60c28cfd1a1a079400180eb008e313405e80c189624cea05ec32f030a33f468681e5000603ac06a8047189a47f40b58d0123de043c6848275017a343c8e58d11083a042c000800b22fe)) (q (ReplayFast.packedGroup 6 0x19a43318bd088372bac58e86611641093620d8cf3049a3d1a20dcd69083633aa35bc6b707ba171c6314a218b92150250ac6f90df615ec91a4a0b8b7a04c4209421b8c1a086c3184a0988fe220a002cf1b1e0e13247838e411e2637ac0028cd6812f025c797408181020ce24cdd22d28651a26243804308220e4c344943f0785260604680931a710ff626583fc92f71c0c3828c1692db1c8c0fa46519eca14fa118c39309ad07d611881f48a2f024426bc065099641ca094c6ff0a2e14540194081a80e325c04040cd9a4e135c4b68d2a810301347d080d324d6043406680810436019c0948651089a35447b2858092db121c7004649846207a2094c04d1f4204347e886e6810301347d080d324d63f447c88649280e01347d080d300ce227c935871f010225b437f8129064e413c1ae496da80e01347d080d324d61c7c7e8889f1f22019c0408f350c9319243734969895247224b0c04709b647da0efc96103ae077c6de49619c1e36e21a0cc6f190a0764636415382de0d040a9491b852e42b247fc701212523ce26d93be917702646ff48af9e3a4f7c74f48ab89823d4a449c03901ea05c403b4417882e224a454c09105ba41d2453d3890abe284a449d15d007a5102426c6b9109a41f495b44b3a71228cc2ba8bc6895b12cc4bd84ac9117222c5fc86a716d9222e35286a316911d2e9048b6d0d4230fa388c7110ba61d2a443c569251921be38586670e4d21b654186671499214e26d846e909b18bc90182410c6d212607691c48acf1c2c8eb44e79a7e214438283b509ce159c2cb85fd034a4af241fcf6f24a50bae6c993a91b950b9e17582e71d111de62fe90011e99152e38685050ba21c946b2854a8eaf1a8c3ab472d82221cb2302c7110c0915562aa8778906707f4a69482b8e264aba413c5af1939106e20d8ce2861703c418548258b624a42411c70b27ed208626093d88f8f1bf43e3481784ea499a3d6c43f0f59204623d846287f712f41fd480785864022400c0ed28291fde18d93f48feb00dc83747f38d6a3a9a3f8c5c123fd0ffe0e183fe8fc7112c9ae4403836e100a3efc6a92851128e08384a28fbb019c9b6478f88221e3a3edd0131e011f3e8e18e0c8f971a8c5e447c983b2337a3e3c51525bd1efe389899a8f7b1a8c504446788ce4e2a3ddc5c923211ee607b8ee88f6f155c50547b58b5e4a1a3d9c66b16311eb626890c48f4b10e48a347a380ae403a3cfc1df2841002e164800a8f3b0a94a11479585fa1a348f54415882a4a123c9c4ef0d621b44200925c8f2315dc7a290148903228498c8849090216323c6c5c527791e2635a918c8f0f053412e4785863a1e0e35894388f03424466343018ba621ba099c71b1f6e4bec76f83011bc9046684f819f165d011627e870d0ad216d43949353111e223444b8831107621542098eb50a9a04642fa804503b2059409980fd0f121eb222bc457227211523bfcdc7030b07c40c247798b6a20fa3bac6b326251d86382921e854f0a9c39247578b764c5a3aac7011e551d3e3008bf68e5b135400646d586ca1fb2360c3dd1ad51a667218ded02d63362302c60525651a3e0ee81db0ec10aee1b280a10b7e3df415d46778b8a063c0e646758d4e5122339c609119a196e1ea8e5c8caf09ac17f835a844f0a7411346558b563fe2329ce2d1baa05ac656464f86ae0c92325c5d3202907fe35581fe8c8f010c1e08779014919062ff86ed254a1a4a308c577241d17ee2ae8cc68bd7154c03845e5a23645422eac4bd235116761ea942c8b2f1c14411458f84621cb446e44d79a4e37c225bc4b709ae2bca202d1890809007600e802d028513660168031274e48c41f444d7a4ea12dc1da8ae4896f34ec93a44b1896e170c23b84ae878b09fc30e807d12c20f1224ac4cf08dd120623d8481219509c6175827129e9123626291e688cb015c02981d0886b43fc218d24906b510a673d8852883f1ad49894419a406502a203c121032d100e09081eb032d0ffe08183f380a202d21d5c6a70d462d821d4c5ad0ba649bc2c742d78d2e0b5c26d92e487431ab499a436f86de0e8464682711c550e8613d826f19150dbe7128c8904ea388a1a2c04301de06748f18182867f1ad4960433d805a006c1224339809a021a197c6af052e0b5a187c3ab08e90c36186830f19560cbc2f88ca0865f397c13c8ca4861f329c13f8273196e17c4659430d861a38a474385f11cfd0c36186830f04e238d42f88ebc861f32642f88cfa861b4bfc75b43058d5250a46ad8f970d1d0be635a91f285eb1b3c8ad42f38e3219b42ab928285a30eec3d942a38c0e4eda148c6cb25d90a369ff93e284db08f412fc13d0655097639581790f2e225a12dc351071108c62bb823084b315a4512425781361364919424f8ba23dea118c55f0ad63022111c5d7183d08860f58e8e83eb07d45148553146508566ce82151afe05d463b421582de05a462f41f58ad23bda0f4ca150ad2287a0c2cfbf0bd105de071826682db0c6c1c4416399ea33e43a28cda82ab31147e4414f8d5238641d08690829713748c94149994637020a2c5370655042e09b9254820b0d94353882081ff0d9435380a10b7e4872064c3d31b1d031e1eb853d0dfa3972062c505106503060c583610586072a05ec6ab053a4adc8b440bb8d7a4e7a042c4390dc101ee19583ad2685) (q (ReplayFast.packedGroup 6 0x4fcc0ca924508d21aa41ac85e50d2a3eb427a80a911ad09ee05c80e180a2014c19540dd806a143c0c7813f24ae4fcc33b40cf8dfe01ce00b911a80d704c40d74069914e12ca033c3cd0fd1017600b813d21a5009608f815c802f005c1ab8017235601cc00b873301c203749dd85e9002e251c955899311a6038406e80cf00d601a40338025121e4c8c02e8653195a08440b385c51b2e06dc3e785a480e7005c2eb873280bb01ac0348f4e80430e4c1e04017802e247c463805d025a15dc01088fd1c3a223c44b88310f2e243c98388bf02f2242c103813f11c50086010806b00d201cc1c28383068d01ce00b88c701c20374034806706a217a448785d71c7d01b62b2878680bb008400b88c7123e15dc02e93e511fa3874446889710762154280858080bb01a40338215070a319a010c0171202005c48f802109c601741a888fd118e1c3c70e888f112e206c418885500da11142c0801704f616e42d6807284f7005c487891f118e15dc2fe8fe1040e1744039c8e31226317c906406d8aee138c036806708a60eb4039890b07ae0f4c48b89070d4616dc2458fe108b2173c3f893ba80e715dc03480670b6a3d342fe82011c35017600b8021123e138c06e80cf00da01a403388c70aee01742298149042a328c1d68211025a04fc48585b50ef1017600b891f118e15dc06e80cf0b023dcc487821108fa0e1c2b1884e804300843ae8073002e15442c7835111fa231c7b3888d112e20ec42a850100e6154400b85990b1e231c1a888fd1ece225c42a888d1ede223c418870f117a0eb4034806700ba242c2da80a70a42149c48984fb025a04c4471844f0b9e4d4c2fa8747040a09ea227c5c5089d163e01085990b0214c41eb85350b1e0cb22ccc02100ce01b42284501921e038406e85e90f7e175c48990151bde238a23ec8c71ee64dd4471444f81c200942d091c30e8509ee9fc903118b901ce00b891e8047512444740219202005e00b89670046005c13d89590ae201cc33789410b0e01cc010895a84f7008c03980170cde25043808e1d111e113c491827b0e8645842e489570cea23a2227c6b5004601cc00b866f1282387444b88550aee107c8c6895d0c9623a213dc073002e19bc4a0892300e61ac4354895f101e2592011cf89002f008c2d5827b0b32157438685fb111e225c4218855002e113c2e385c90b82233c46088d50ba214047b08b2f1fc2067c23e893a802f166413d866f0bf6225c42a8797111e20c42ae80230bc6005c2c080211296250c2e28c44804301a40a68de718fa318200bc5ab01c203740678069004a008400b85c70b92170405a846f0422065c476894b040e40540a68d9102f2347c6e28db70bfa14c463c8d348bc717ec44b8855111a20ec2ae85d10a0a40547f4804511ce17244a1459984f619bc01180e101ba01ac034806711ba254c2af814d0b3226a42f185d1190238246f48ddb04ea16042998ddf070a31a22ccc8dd0abe17042e2898b0b0231b447b427b933a19bc01185ab0042005c46888f511a615dc30883b3112e0da442a85f7040209ec2e085c502861664634427b840215dc07080dd0bce31a44bf85c90a6609ec465497f8042005c98a814291eb23444bf88f5277125fe01180dd019e08440dd925091eb15dc468866f0046251c9dd827b0b821602468c0230b56038406e806900ce17a446985770c22225c42a88d1277623d471f48d181ba033c03480670b8217142c08211029119be035806906a20dc41a340238046486c03580670b1e3532165c36511fd008e227806b00ce008c64d921b0b1d008e0368067002e008c1c287430dbe11441eb82cb01c2037403580670bd20c322c7c017004615bc122444f81ba033c4bf82110b02163c4bf806d00d2019c01080170286319c46e88c111a2234c38685b90cde0eb422784e327723f82465c8e7040e232a512cfb91dc92646108838c92ff25fc64280e101ba163c2c085e913224eeca2293aa932328941c28f1692ff32141008ca712fe262c2b580e101ba16042f4899d1912175c1c28a2492ff32141008ca70e2a38742bb888d112e20ec42a92590b0232ac9dd897f132132ae0358067031e481492883831db1329e38a88dd11a24ee49a94ca589d2411a650ce91199209e47794c89931623742b580e101ba16042f4899d0bae3c5a13dcc7d04f5321664281990b02322264ec49b013d32663a28334991301a4033858f1912319c64c4c8981c20374033858f0bd232241918c9904f638cc63e8e27275633d264cd3b911ba234402288d2991301a40338149278d3216035806900ce4f941a8812d068e0da462f814911a6212c4684c7582864f92638c143065525fe0a6854d0a0a13f44bf427b80d601a40338c6706460dbc63a827b18e131f60348067070a0dfc7198c670646389c63f833319b53186034806718c231fa165c2cb048931ee1ab873698df198c99e45598ab23ad2636c0690042005c0a6813102863602631c5c1243131860358069198a3772629cd95034a314a62fc13f0b0131362c4846e988b282c4734bd9827e288213dc06b00ce09ec1378cb48f0315743c04bc9a0861e7a3aec06d00ce1152337c5570eba16f43374b498d4618047d94b21825a0c9a58cd43306b5289603580671c9519be2ab8eb48cd30a741b046618a1e3daa20dc41b0cc230f43378bd48cc3) (ReplayFast.packedGroup 6 0x41f44c9925482b3006c1f08a7b02b12ebe17886e296672b7c3338bae961b2f4c3508b3894f74cac44f862f0dfa1be453d43df90ea513c3508926810b04e4a15400f96661ac444f83df010a1c8c5998b0d001d311614f82f11e21300644f8c00961b1ac444f8785051a0d449f293e3047631142c08b0d18031d74467862e961b227c017811f161a31b41a34b0d89f62c324d3c6cd25c5247666285b50b6e199c57644fbaa0a1b82133c26721ea4d821bec6b1113e18dc79d875c84970964333821b8ad20df2042c7231666003c10d889f0d624afc9c0871f2532181c1d683db047604a419b81f5273a13ec04286bd0495021635892bf010a359a318c5cd2435020621e808125f5092e907889d111e092c600421b8cb6182c37c859d20ce227c358821b0bc51366059906d248d086e1a893e5023e086a25cca6b0d4e2a3a254d20b05a9003e59986b1113e003c1efd32b27c64f9409d85e2801f0d440074377853e0bc4069911684c30e147df90c51031003e0078723166623341308fd927c6016c63a426196661c8c4668261001e0ddc358862f0df2183425c891c86ef1ac467c8e5d1fb251ba1a1c36906fe4d9c4bb4159913e18dc31883e1119d021e04386670ce2283a043c9d50cca2782007c35116661ac466f84a9010e098439188cd113e003c1e7815927ca047c2f14159913e2ccc00783cf07be4a9c56883ad0d6212a4318878709b21be40ac891d06d20ddc1a1839f1a9a269c4408ae115c6275441889530ab124761a482670f930c5c1c4400f8d6250b4317860d188a003c25cc37902ba047c9f244a987ba2474735408784c24e2466f8723166623341a884790d62227c14693e327ca3ff411d946f010e086c2f08c45005e048437c8d6f068e1d0c72e8379094212a440c88810bce0e0c49c84b91c4238246bc8cf51d721f247294cf98df2086a679d1af0dc133ae2588ce3a61e12ba66fc72316661ac444f858726560f7435b862f19b718344c94cc99f223e6440c434d8dd6227c9cf82f90e5a05b210dc34d04360d2a622d29324f20e221cfc4f509da03a210dc21b252509865998d6b2532016c303871f0d62227c1cf932b26fa0984622439f999235ac94c805b0d62227c1cf8fd9085133266b5929900b6181c38f889f079e4df413080331e6a4f92663c2f90942486a662c5b50b6e2f7a65bc6a30d3a2fea65ac3c90f9d14263518508995732ac32f866d0aee2782655c5771789329e018801f0489328e26a86dd09ee025c1c64b3386e22cca64ec5bf17b92f164ef866714792cce1a8816d06a22b969f193e507165004485d345068d1ece12c86670cbe2592227c7b3089e1ecc4858ae48b232ccc5e28ae30b222f02640c35102d92eb65d6830d24b232045294c89863a1ba2642c89f0bce50d40744c81840e276a4c3c0d1130d31f635486cb0dc131e62bb855d145a19b44ed42638e3e098a636c37906ee2f42131c3490696098c0ac92ce98d314fc2e085e098c33f5404f866098bf143c37f4c458b320c625e8c4ef09ee03a25e6d39511612eb660e866d160d26162b4837d0cda26121bec55d15f50dee1bd837c966b498c1ae433b867642cc0ae49938282264a597c1f70b4d23f647e93910a032cd42808bce8b1f163c1ae4557965e2eb43368bc10aae2eda5d6cae30aae2b825d5c05d064d2ceea37833d06490df61be80e8966b140434f8bac965f19c4335856d15fd2a0e38485ad0ba63f8253fc7410dc529ee3d1853e941b1b44200865880f31af403c49a989a210124cec37120924892022c5d700890aee35382ba932704ec019498b86e20e2a1a7d263069d25fe1308e8492cf16dc2da8bdc92cb15dc4ef495f823e0d324aed14b252d256e2eb855d11392566090814280cf1664033464186d219024abccf71d86519c84a8eee92a716d42dc8a7c8acb2a0c1b28b3884db1fa41ad418b84da48e40c5856492970d9499949478b8e126a4a1cae300e22b7a4a0c46d0d2124e62e9923c925f05349e54923a8124b42058c5cb0161247e2998326922f2ebc1288ade92271e242e48c9c921f19447ea490b8cce2f32483c6a5272124065068bd091fb16e42db8a7a91ef14fc19585130a2208f411b803291db23b447ac8f508fe11ec6af48f59df2121c6b048ed9ac63c2c2418efa91d316b47f148e7a6a21fc2471c01d065519460cb8407067a0caa00bc0170ca122ee00b88ba812f005c04b4129802e04a23d1c0170f45213600b884c8e5b005c39645e5802e179205ec0170179106600b841884af005c12b44d9802e1362214c0170851237600b8fee85eb005c17a48d7802e418246ac0171e61234e00b8d488107005c041400d802e0032468c0172899233e00b92028203005c08048cb802e50da463c017284d230600b9348917b005c730435f802e0d7a453c0171e3d206e00b9126901f005c8de47e9802e2eaa3e7c01721151eee00b892e8f0f005c9184779802e1eea3aec017256d1d1e00b92c28e67005c73b4677802e473a337c017237d17ee00b91088bcf005c7f645e3802e3e2a074c01701d100ce00b80328b33005c7b24593802e3da22c7d2630695159603991f68ac71c342ab91da8a031a8c34e8bb0896b0cec9cb44b38eae3c82058c0b1096a074422c859289171a9434e8b3a88fb2cd4a2d8a7e889f19b432f8ae6879b1d5c49c40a9802e)))) (q (q (ReplayFast.packedGroup 6 0x58c7e585bf152d058e2de85bb151903363598ffd267d01e601180790f261ac494c823b0f0a199464240878a0e135a03cc08700f2058c0119355019a1c3c13085651166224463c872884c30e341ad835d03d6194410889871c0a1fc20b1c00f0046021c186889f062e0c741c2837f0aae0d6c1958c91053e422450686130532366c65c8c7904c20334387872902c6225c06288551759098652a866d1551058e36f86dd1e0a39c42aa81631aae09fc30e8a5680f30c341308023001e227c33585630ce247ac5e8835b130a01e4373430d801e008c3ba8b3a84c3003c36a8022819b003c525866d14ed021e0438023001e09842be83650eea008c9aa800f113e033419185571faa158c328867117a248bc9a68c6323d6379405c903725aa283408a826c819b1c3c011832b18f21ca444688971ede21540668565071a0d6c1009021192217dc64d85d71585033644f92bb0656050463c800f02be008c9aa80b9124e0c5c1c2837f21120d6c648829f141a00c42f384711b3632e43878729112e215406687b7175a03141868ac48f6f1b7c36e85551ce2058c6ab827f0c3a2b1a066c89710aa14cc29a9167019a2eb40a680c513e11dd69aa8325064e155c7ea856302824c741c493e90ca209141b98a0d0062025c23889870fe115f61309355176a021c3878c7927210986043870f04c20d9459d800f00461b54391866b170e158c3948671111a47ac7b7857c8dab0c5c2ab832511c61b061bf8a2a8cd7227c19588e326ae04840a18051009619943388265141a19aa338c0d306e62642335c29f17a203a496a81148ccb038c14f8c588aaf0c5c44f902923d6283462c85e684c3008c130869b176a13c473390a90aae0dfc1ad8c4523d6238a2abcbb500464bb43688e67063a1a6c27890a9113e03a42ab832484c3021c38782608c234ecc2c94261930a4e42043c08704c21a841b2870110ea223c00786650cda18445014665a8be274a2bec56506b515ce53f83890dd21cb41c74565913e0da41ba83730e922f4498644a982623d321f0cf7f169e1a8460a43dd99f616f467c4261801e2cac3368aba810f003c5d1866d15b5008e0118723095215cc1ee80230cca1c04436826116660f843338abd0cea223c70e808687c3008c2b9826107ba2ccc43686650e022ce433a888f1c3a283a1eec00f004619942b983e107ba1594385866712a62af4436857d23e20d9467e456592a62de4586856517721c3c2b493908ae7008c33285730e4612a2332c89f0d6a113c11f907d24761b0c305925500b2264c66390e487bb171c35983dd0d6e1b0c09d8a7a8bbb1a9c34f8b6e8ae7199433880230ae61646564857986ca29622b9c5730e1e008c2bc45738cca19c401185728afb008c574866717a50f7e380872907be223a2bcc6650ce22c7c564928f14b115ce0078ad88953233422743e589520b4a1f0c023089d09860078acf0cce2de2011c02307ca09848fa86b5113e0be418d939f069a4d541f0843711960d0c1c6456d82060b52280c6bd266d0dde2e4813f1cc647ec29d85130bc5008e1f28023113e4a6411d86b12656264c13086c10e460c9c1bb806906860d6a011c02304c20f8639189010cda15dc4ea402384c2027c1f2870126aa14041f0866d15ae2cdc54080231ecd0f861f0870f07ca4d54130809f157a29341b288fc87c30984007809f07ca4d545918a7106ca1c2447e426184c247d41f04561a2921962245c33116110ebe1d78da719ba1094672447d820e482a1f0c2610cd619c44ef85791a1509862b9848b07ca35ac1f086b12656181c68192990e46227c466800f047633244c98599064e09841a192991ad61ac4303838d0e861bfc298847d0c9a1b74440448b813e0f943358671158e2b5c58d8a5713be1a8438783650af24e442d985bf16221dd4579447d8dc640a42aa43e588fa1c8c46686b107ca15842458bbb166229f435083650e8616ac78192948ac347d423e448b88fa4a646b586b1001e08ec24585550d7a1b4c8f5835b06d21edc4bb45558dc2330c32c43e588fa47d423e86b10e8616ac1f286710e4623343808a5116062b041b28afb0d4221d42b0845a87cb11f48fa847d0d621d0c94c8d6b0e4623340078cc90476122c68283e50aa9158e071855786ea2e522aac57d0aaa17321f2c56d001e11f494c8723113e35ac02d823b0d62122c6648ffd07ca15f41bb839b11020d6c32c86dd0e5a0d0c1c745558942220432686e0891740a4a1a826488fb155c245847d0aaa2f049cf86bd12b51556245847d0ce22bfc907889710aa0be4271834d0d6a0d0c9f0820125f911f6335848b0d6a1c2444f831b273e0be41a686bd0da61ca4447887308fa2ddc5dd447d8e121ca44478831273e1af4336866b0d6a0a8444e89d515c6250c2ee8a0b1ffa11f2245c709091615545db8b37179e1a842b1809f1501158e1b292368aab19c4245870915fe2c243948555112d122e335866d0916027c3848701157a2b842c88a4d0b7a158c36a4d0d812e0d72685c6b505f24e7c1a684d50da60d0c1ae93e10222025a5bbc3430cfe0a1c1af4ad7801e2b5c3388b769a13047c85743cf879e5142683cf350285341630392fb07364df2681c3dd28a134062cc853899ff182c2888fdc99fb1a849c84cfb95da16fc5284cf98b76293a66fc6b91fe931d64768ade98db) (ReplayFast.packedGroup 6 0x145e36e89a90cb10ba613c8e951c5a375474e8e990a921752172c8f5122e0ba41728cd1199a323c66c8c77197a332c07e863f0726076428b42e9991632c46578cbb18a231cc6548cb30726130431d82e903b2247248bc2791d2a38b47508e931d3203d4260863b1d1923d63598d712762001233dc4a107c50ebe5718ae121362baa172c2e505da32fa188c4af0cf623d448b42759db20eba03bc0f704ea0c4485d8076943b26546d947bd944e28fc51c87bd14391d4e3a983e8971340a4815838896f73ce467b8ce7084e39947aa499582ce26525bbc2751ddd2dbe9f2828d12b248925a9c02f003e050a59cc42722923d5259bc32b26ae01644ac43b58492368c4e289c9076a271a599c0d301c60842598c2bd2759184601c803700010ebe9118ae2849b0ebc12645758dfa1bec308455b8aea156c519467b9e2a3c2c33d8ec4865b4b2419c832c950b264c19345bd829a2c3a1dcc5bd02620ee48f28ea4907326645e38a85177a284c5bd82071be604c441c4b23864a0c9c586c0571f390a8e1eb82a326fe4e843a0832316191d8627e89350ec123b64768bb090cf219c3934b1f8b6e16b45f74b1b963616fc2d88a66963729842d98b40961b08ec00b4b0387623292310c85d10621884379852481634a34053812d01612bee3509242909b21344664ae9852a2b6e1b08c59080d2b5e11b832a959f15744f749cb8aba272a545c23f07ae1062540c05719d129f6018802f0c160f7a53dc14d158529c619c8a2ba5920caa507c9d90966275a505c2510c09280e19283271faa090c4ac46d5a0561b524fec5b92485274e45686b910352656705816127e250140f68db319ee05c472a481ba792206a4c8c8ad021621324c2c6a1289126062d68a8a88334aec00a84188b2322b435c932b18d910ae076842a889f009c2c8418b913e062a1e6c5690799106e227841a8a9715742a5479d81da1e72474c55d11d1175607a85d48f0f0f3c3c34377a53e0dda1e7c60b079d25ee047898092871c044bd42d785ae1a4a138c03b04e1249e02f902e923b0234880490f80be40321afd38d06bd0f1601d83c4820b16fc08248ab85c622aa215c04308551e3e079878e817b026405e40fb81f65362003c1e3000d19f62d8867c91a34e3446849018d5e31523e5c5bb0f9510664568418901f203c19248fd86ca2d4a465c1f51e3122de0118754916729441b28ac090db43f4a2340b1875a02c23e7cb4f06ca2a5a3ddd28d24b244743da47b7939a0d944f945938b722732164c2c913290e9601883a50b251e4e0b0939703da0e2a151c24305451dd62b4857713f91ca65c085bf14ed19c654b84131541092e10385fc818f1c343878b908047008c44f80790496031c2e4813f11ee0f641e4832b046e1f3c22282f8818f01e417c802300f219c427b84ef018d1b6e1eb86c28ce301e433882f88d17264c195467180f2008c27784f7113e4e7c3f486d30ce1155e1ec80570a81092e125802300f20a6627882f8849701e417c829900f2008c27184ef123a4e7c384924904961ca49f0889704023f9214cc07900461a2c03c82f900f247d42ab86b5004613dc18d834d130a0a622abc0230aae13dc17c80788dab50241ad45578aae01e4011868b89de0be20c9c193197216922abc0790046155c03c86b500464e7c17c834d130a031c36983430ce3328c1ae459186b60d74149819101d1155e44f884d00361ad418d939f05f213c405a82d521fe32143f4819106b9031e44f80c7273d04ae0c8812a8973197c51644b189ee32220fec6b109e216741ea865b1cce41b430584b082c7058c0fe41598d62227c042c5c9275e0f5c0ac86fd010a233a111c5d304450f7e3ae8e5c80f3027c03c437da3823c34229427f864e0c940a1862b1e690896558836516d107f664e8a96818f1b5c92480e30aad01e60fe8079004608942a88cab113e1ac49d7932b19b6031a112c225004607f41eb86c3275e183437c86fd0d624cac44f8993064e0d0c1ad868b175e47aa112c1fd00f21c24011837d176a09fc394888f111a21cc7b782250b2219b425c427f804601e40fe837d04fe1c241ef437d8d6613c467988b683fb07f403c80230f661ac4186d21b061a17341be824304763f540ca8c0086fb3cec256837c8b8715a45c4430da4361e1435884f11cce16742e190a90dc20c342b186da895b06549ab41fd80f21c24394888d1ede223c43984ad150e0f7c39d81fd0cce19c44d68a5a8ce31cec1b289ad1595177652583651575089632f86670e7617720fec0790e1212b454383df0e761ca44478023113e164433684b90d621e1490d85cd03fa0d0c6cd835b0aae08942778c4489731c045b4944915610f7e94a84b90cce19ac1ef8af70d4e2b2a335ca4f0d3e296a2eec9ad163512b603c80230d6613c47338d410dc20c7407284db0d7a12b418685c312ee0da4328835c8afb243c19244d980a613622b2cfbf249112e625c85dd07be2fea2abc21111b907f63c286b1113e0c94121823b180200bc193812102461d0c2e681fd0dc2350427084db0b5107f627791df0b523e543dd81fd0715135e018802f003e0914638430d8b3a0f5483684ae830f08ec2f1805d030d0a666428343019b08341c64079813e008c03c80cd27024d5413fd34f0cda09862db85b9149d033603c85ab0e4603341ee866d2436)) (q (ReplayFast.packedGroup 6 0x5848708c670e42095603483410bc23c947a48554849301a498887e702be4e7c17c86bd09aa128c21b90c5032e319c9f0824906d238f20a2c003000a0d4495d815f0076227c1ab858500d24d54188821f028a126c29d921b0e8615bc4c992b5073643741268255188a316439082e50cb2239c36885e884ab1b648b3865908360952126c3b9166609920a2c003028a00ea05cd3a9190500ee002803b06460d5c1a880030b0a4bac29e85410dfa1d0472e83450aea0ce201dc00506ae01a400283570b0a0014001839f0656050424d83512576057c44f827f06ae1f4429c93550ade144405c84750fa20e1428886fb19ce0934202914901ca13747df840b0cc210b401d439f8006001444f827f06ae1d042e385c10b0a0ce41c28ce7068a0e2c288918e87171d0453f86e1062e10dc44d43858bc2161449c82df1e6e3a0493f8cf4868b45249bd86e086831b2c3ef89231ab50cb6288805b26aa0f9a172d3570cca101a13fc2e504fd0c469aa9143065614dc90d42e993ca16f456e42e58d62183431a427f8d6218d4305868a84e30d943aa42559af63bbc7418cf71c160ab4a338254849b3ce46738b3919ed09162f0893919ea35e41228adf157a02845264245850209e477690951d71087e288868a800b0cb40024029a44a0dc49318346800b0c940028003093600a40018005093648b4122821f064e1b2c6ad8141273e33a2122c91f0e6d087e2c28270843309fc656416f851a33a44b74005864a000c9aa834d000a1f9c90d80298a6e0c9a002c003000a16149aa834d0fa20c9c13881411ad6440c1228ce9194e00a410f937d0df614e43a0816f0dd21b8418e86d104d905be21b857c8077321c63f8ced18ae338467a816f068232542c5811d0689001639b92ab069a000c3988c970df21e4c6da9355064e050429a8533017239743a18ca7048a33a40148385000a08641c485650dcd00169558409049a1d0c9aa831d233209b47df803b2762001403b8ae71786175c174403b849a23b463a82e5256200ec1888b78870b1b7c10c8fbf218909c619c823b19fe227c542406984e201a219ccc7b08361f4416f827116f50b7e03489390bc23d62138d3890ab505be6708c57090e33ba0a4ce9b02de375203cd4f521a203b46b1407780ee18f431f8f0880ef3a5431d8ea080771a649ef8652800729c403c849b0b56000c9f1864f1b56160c781814914fe1b2c9f7922b0836326c67b8e831d763bbc01d82df00ee09d44ca84d70672339c1d7414980060c9444f864f1e06160c47180791b564f8c24d85ab0d520c6c18e909506fe05243708c7d24560bd420d888103aa33dc4ab8e831e963d5475d8f2715c6240c57383f504e1052647190951e06160c1da832b0a2e04b420d8957075d000e03c849b0d520524001838514fe1ba436686cf0222025c92840038006052603c849b0d52052410c838f14fe4c741c686e90b063c0c1a886cb096a413c732872118ce0e2c9168ce70836275467b8b771d750e2e02d88f4829301e424d831b063a41b418b814906a20d5c44f837f07161b2c36e82f50e420d6c1ae829d1b361e540c885cd11aa12ba1c5cde509361aa4370851706ba17ec390838b048623d4916438b9e06160c20d8f5a829301e4591838b06d20e7c35e86cb0dba48ac9e285831e0605244409022873f0c6c03c86a90dc24f0c20e944b064e262c36a85170e4218241cf922c883b4f3c59d42e99e360ba466a427f9d2a107474c4275943a33da001c079278a160c5b786d5064e04b402b81430242048c1ae836106d20dd41c1944b13361aac13f93630e86438439084990006463c4408274894312d459a4275933209d2154c6930d2a026c039421986ae0e3a03cc219145608644718079064a0cac96a84d716660a7a12acabb14f6274203cc2190c9e160c78188e327c60ee4192832b09ae4d5c1f484a102420e3464d814306b201441548abd159a01e412a44d785f21fcc70a856e8943086432785831e064f8c35892990c6e3db490d8ad10c1616ac195935b27e212844408555107201e472a8cf702d6382a205cf391e6610cc67043b5a2ce19ec1da8ce684ab09544e843e9862e1b021dcd09520be0e321cfc0591a0d0ce602c84d707d10c0e02c83e884ab2b1c5658a4907722b0210cc339043209541cf830325aa087462243b5a29213442058d6b09ad0e7e12a839f0606086412a90a90dd247ac1c1835a873f1ac459d4303843209542b190e084ab086418d82f90ade04448708fbf09f207ac92888a2843324744d48357113e160c7818255071a12d48278c67076a086440c86e709ae4dec440839e843324744d4889f06ae160c7818255071a413c25a8c67076a0864732839f19ce016c1818752873f254c2aa43038d621b8c18184d50dad08662718255071a24744d4889f06ae160c781904f096a319c1da8fd30ac216ac53f8555060613542b187e9073e041c2e687c7231e339c1d6821900f228cc7ed8a28843336cc7698e5519ee35ec75d8eef0432069430887768ac31d0c90d86d909ae15821dac38d05f208fc9cf830309aa1ad41ba87e9073e041c1da425593520dfc18b825506b5155650980791389145e36e86df0cb2145c2aa91490df2397426b43b59bf20f8c1da49c5942227144f48a1306ca2bea4d4c327123b0c8c375891794062cea47ac4a12309) (q (ReplayFast.packedGroup 6 0x8bc47a908f111e227c380824b289208ac1e6424b957e12cc560422f80b623d4847888f113e1c044c48ac7289208ac52b4147a11e223c42e805b0e46051c4c4877704b108ae192822b0655051e3848003081e051c195889f064a08ae04f80030d5209fc1bf898a828f423c447805b0e462a1c471832b04d24fc40969379028e1cb44c4894b170d051e543908f112e215444a886b111e217402d824b072e0e9423a897d062218046eb9085083a33c44f68b27167a24b4117822b040e2fdc1d885fd04ba1b1c2748146872f2a1c847889710aa22343f2889510d6223c418805b0a461d5c29386f30dea0e5c7c0822d19e227ac592848516890e5e543805b071e1a9448f861f19e22d145fb82511a8a373410386c710461e3c2fe424b84960e9454b87cf13f9092e543908f111e20c4291909b0a4e1bcc37a8397049611d43db8225066b423c44b8855083a22343f2889510d6223c380899b289223c44778a7717ee09443638645066a0fdc3a2880d1fbe3b6c7f0499ba11e22343f2889510d629a42428b2a8497423c44b8855111a1f9444a886b071e092c5468bf5170212161288bf719321e42125c6a7090a092c534499595520d945b0498b86d20dd41b9897717a24b1a47ac91d11e920e641c920e92fb25f43a88cc49073223c41888390cbe19b458980a7160120e641c86671826029c618497d90ba493499e8629160208b45a849699fe21aa43c6438fa8d60e3ca3248cf919e317a4abc6bd2781254e30486ab0d2e269c9e7493992de48949408938928317a423887f0927340741a349338bd24c1427086e4925707ec66748a787b60f2c453490183960afc1c648b989aa43fa16bc29705ad0cbe4808055065d12462df8490915b2b043538aec80b722e4456805b11720cac00187f30f0a16741f948b99dc222e202dc05b1ed922e645c86c311c636ac59b49238ae212ca48fc6a30d4a2c9248ec6a30d4a2afa485c5d30f21240e384908f11fe223c47a93330d462afa47bc55f26e923d656386a715e523b647f939112c619b444d48e78d96356c3ef94091f2e1962465c49b0a5a033a45cc6db00050a9e38682a687eb09849a783f5045a2c6a22ad02108a917ee2fd938e914728ec22f8a1e913b121c23d8d469137170c4f2855f161d220652e8af901422b3228ec51d065520e657f80a716211f9e9ab86650ca107361b08c590ca1063623281cc80c717140c6806287b34a7c09f88f707b20f2456b80328f8f16dc2da8b3c8593014c16447779bae2e1a3afc33d257511d623a92428ea7481c9ee47178e2e094433193a51bad11d623a88fe8e5b15dca3843cd94ae29441e68a4e8ddb15dc1254389845a0e2236ccacb2892296a31bc31b0d6a000c11f878519be25a431b46c19b6a0c92345c577139519ee8ea8c168cc31bf4348463f87762d2231acb5f01422faa315d021288d0f7e11d83de8c2327f49c885b714c117ee2bb8ace8b8715dc2ae89da85ff370c13582ff0b1916f65a084b31699165e10d8b0f0aa62c121efc8cf07bd1636599838c8b0b48b401143f595260fd49a745838b722ae22bfc29715b515f62dc8a6e8aeb16e455a4565a66214922b0cb9d08ad156e38191228aab007417245418ad6305a203d2bb0282101a10fc32b113e087a295c32b247206f4197451d92020144197451998ba362c64681671b7d0f461e8899280cf050403389928a2f16044654511806611b42f242a98552026403989410065101e9448406896f1bb41c444b58b1a3d7c27f8c0288eb1c2c38785c2885327c494689ec883b4fe42ec889c88374a3429383bb17e5102e0988a8c88130eac5f6440780e6317a10fd2bb0282087c06744058b72273a168c3bb21420b421fad085163d09960fc835c8173099405c8c6a87cf050468043e397de42145f643b9831e171428a846d0b4d0ed63f7859724be218428e43af8c0218921d2c3a50d461a9459e43a5969e1a9c5ee439f8ebe24cc495438f8d4a51a21c5c6fd28aa16621c4c70323290e1e5b9836515710e164be898f0aa626821a2c90b070d0ce693885a2865b29142b58c1886232a641b28b5085d7062416f416b99ae39040b58dea85bf0dd41ae427f813e0d740df849a84eb0d94050915e84cb0bac0b8816b1b0909567ea85630ca109266298c5a848b277c50789e4828b1aa4374400394e2000a02dc32b0c1a182c02e4005909628ca001c003000a16141ab8f732785001663d80050006016c4668145027e47ec196853a828b000c46680051ff20f8a02dc005000617242e588cd07c500ee53f838f0e5a0e22002c003000a126c9de4005800617242bf8003000a31ec4664005828a0d3463d8005000617244cc85cb0b8a1d0401d833d194e14641a28ce700b6227c1468428828b31ec00280030b9226642e585c50e820d4444f803b00b6339c1a2838b074a463a02dc5e113320b7c49c8f3719ea1b5425b82791d71001619580030c9e17244cc85c5000a00ee20d8b7b05bd001626b93e300060d0404f400394e2000c45c8004800700ec0a2805b000a0c8c00182450a7614449aa8ec8848b00140a28323000648bc01d835706a21d042d585c70a56092411d83d1047e18ac1a292b50dfe0994440872100d20954122827484cb000c01d852b000a05141a88357064648bc2e382490c561bfc3a083d1068a08fc03485ab086e) (ReplayFast.packedGroup 6 0xdd465182de84b30c6c4ba86b500da000c35182290e12423c842865d111e223444b860310ba3dbc42a93730c520eec12c93130a0e0d3417c939f0da6092c5e8834306ba07ac9f04507986e0814521425995360be451384e30dd907a624d86a300da08a438490850cba17fc12c85c103d1096603a831b12ea1ad40018259096f262c8f64311862201b465380030d461c8c1148709211e197444785ff0c0621749b986290eaa0eec25b86d50ac63f5463086510dfe250450687208623126c2d586a900da08a435187010e12423c3aa90850cba223c379885d0c520eec188931311ce088c2ef8aab0cea2d8a188c89f0006021c1884503847a0da41d844e7968a0d9454743f580da08a438483f51f020d943018b4685770c1c15d41e9852e48e40f48c59005e065a25bc8fd15351216193944b15b511d646c883f10b5106639188ec880f1164143869687f30eec29243f58e122a44527850314c10c66307831887cf24ec56943dd8b722a3a1e6c20725f90f163f493e0876308fc58c43978c021c5a19dc6630e9d089e30b8226854f16dc4c041f983f20a9a19ac23f13a50bce11f84188567285480b42a98e0622120c3c5bb09cd035e06b8186854f0cec9cb424d885a0f12118c24d04621a8c2e98b40849b1a94118c5d3081108ae07e8230840b15dc10441e9808e2584237406d80da016c11581e9004647ec102939f0d961eca125c55d0aee28c2115c06d273e1fcc35e8f7506d24f841ff832a84134cdc9658a82840b008c357834d0fee1fcc24d83431ea207040e4890083d3147401141ad880649420d4c4b711fd04662dd83bb0dde12ca036d3e3023201b444f8023028f0d04043c60f0fbe31f447392ad09362f442cd82de80db0464001814723f64aec0af832b26f207a40a087090e02423c44781a90d4a5124345806d149e271c5448a73045a175c0a68f810de60a9a036d08f111e1c043529449111a20ec1959379025a103c31c85b70eaa06b44e085dd14a623940368209029a256c2eb8331040a0a9c2a782ef010d06b62db908f111e1c04352944910ba08b4281894f035a175c1988fe106d2121c44e835d04a6352a0d6caa50d96356c35488e7053a0aa20d4d08f112e215495d91fb06564de4096815f079a1c8c2fd908f112e2154446883b0006103c31c86a30b6e184420e81a91386297c53287eb029a175c405854d0a9e141c1fc41a98b6e1c8c2fd908f112e21540d689e713de175c19885f706d206a41ad8d3328120ccc6aa41ad8b6e1c8c2fd908f112e215444787a710ba1e4410385cf1e7e17f466785c102fa126c0d6824b090e4b120f4c70900b64d3c393888f112e21541d881e914322a3447b8be683d31c0435386750eaa273453b8aa1029a374c1598d3282c71aa498988e6828f04640f4816300b6051c1cb833483d304640b1822b03d2423c447822b0e12140c1cb822d00061c8c54388e312961cb454d86cb049a31f47828e8283d308b4847888f10ba253c1dd85b503d21c243528f810de6429a0f4c7230ae207a2115d08f112e215444f8723170e0bcc11589ed14c623dc5a542f38e462e1c38484b3164a16d4195812d05e62cfa1e6c9eb14c223dc59f41638232016c1e683a5072e058a1e6c3cd02320e5e1cb809e879b423c4478831079a016c4b3832b025a104c5f38967211e223c418812d0d4e1d541b28670879b016c5a7832b025a22fc5ac43b193e629a447b8b58872f1aa47f888e6866b423c447870907ba240c4a588b31382248c527414780b623d455f814715810bfe979935e82c71f3c0b18754828f423c44783bb0b761bc431041198e46051c08c889f00461aa495d87430656050429683cc843f2b1c32f8ac88233051c02d811923f60cac9bc93f104c223d4380908f1206223c44685dd10e63dbc10f83651382295c52c8577210a26b415986d90d520bfc24d93130a6629546a98d2f06661c4210fd08f112e21544468f6f111e21cc10f8ac88233051c384805b0e46423c447885d0006227c95d91fb065604641178397066a140c6eb894f045a0eb47c085ff0de61c849cd8c5f07ce0fd40e6822312960a742ef8aac866b47ec847889710aa22347b7888f10e6087c53589f511ee2d6a10fc32b0e4626b4390824b043e101c14e81cc849727dc53688f716b9046639191fb06560504207908f111e2174384805b0e8216ac2e083350a5a092c3aa81191bae252c1168aab1f02174c37985de8233046453589f512162d8a08cd08f111a3dbc44a886b111e21cc4488751135a0ec408c8a5f12162ca208cd08f112e21544468f6f112a21ac44788430e4609443a785670d8a1b1c0328393079a2d9453689370aee046475643cd8e42033a1d8c9e713e227dc3a7934b00e6255a1cbc22f211e2254435934f0eaa0e5c1b28ab114ee282c24d8ab2872f2cac5b48a0b09362daa19ac40f211e1c2402d87230b5617242e0832b04961d543db89950aee174c06287910bbe2ac437986f50a160cd2125c141176a1c84465422f89362ed208cc1191506496487b83f6828f016c380889f028e008c3548743045e1ecc907888f0496197c57a8b0115920eec33a88390b8a2962125c0230d521c045798aff158e19d452b8ff1279a2c42117c0230d521d0c2d5805b0cda199c5b48bf5182628f43538571252a0d941158ab0828f1c240a3821b00b6))))) (q (q (q (ReplayFast.packedGroup 6 0x48b41e583590dc21b3437482c90e6601740e543e38d6a0c6c16a87f71e5a1a5424b847c813b1a8c1dd8d4304520be49cf87f70fe6138c35e8287013a19fc920849287bb08b456e43cd8c1e512c34940a9911e22344218f6f015103c607888a8877f16545ea43b58f16200c2a484c91aba23aa1d8d4090cad065e332819726ad0ebe06991648503166429e40b98a3202e462d8d95050209dc0b28c72845f1bec11743a19d2a132474e438b8af640421c4d28125260d6a188c5d306210d7e2b683e48697174c801928c86934964800928c816702cc00d80530f0d0d0ea0187f086732f4414c41878d4e061a194c3ad0ab50bee22f8d76854f279452e88f7161d0a6635482f50dc109a6381850882ef24e438f899c8023391400883ad08b239a200ec01d064e05dc11b8324827b22fc80088f6826f1c0c1da401d826e0074194833d252e4094935834b01c6057209bc325064e04f409b9103252d007600e817782ee4a4c4af929682ef0d2c1a48177004909764eb83bb13b109565148207153909164fc820714dd08c69318338845f1bf44ae4205a4c624ac102422b8e0616ec31f421f979a20aa102c5c10409086e28283a8840b143c19c41e98b96126a0d4c5b9054d040665a8100815f172c0578f3c832706a437e8192823302ec30d81190cbe19b4011849b0b8a17242e588e70f662c0457a83bb1071046605d891312da02ec489800301763fec03682290232126c35485c511ce1c24392888f111a21744218f6f03d2081418d8975096d0816352861b074a4f342de41e98c36188c46c85ff0de602a41f184b31819046605d8ffb00da08a43848725111e223442e88311076433c3c6861b0f7a07a408c8b8317d21efc5f841e99716301c3df8c0e819f166406741a988d22bf20c9c5cb08d20e84703819305f505ee3528388817705ec01180bb000619b432f889f0c363ffc0d4829126aa4cfc38487b3043e106448341a986360be49cf84ed09ea1b3c3f4829706bd05ee0bd80bb03370a64001417b82f602ec30d8fff0fce4d5412a88e282f7000c05d84f10352066c05d86ad22c2000c1488fff0e7a1cec847888d1ede223c418885d11221c8c0f4836502f6174c3c882050bfe188c114832b170e04b42144205a66e1af43488459269505ee847888f1062210c44b885501763ffc0cd86ad22c21cec39e800309e20a440f4836502f62254435861b16c62b14842825106760734a25829d04521af4134832b0dca27c40d6837f0f22081c3a28e2e83d3223c42e81e90ba6177c37984ff0c46298c1168a5083d3299c52a8dd7155502a699b89572571011e234804723da1bf4054419ba11e223c05d8ff9000616ac27893330eaa0a440cd81a99e5a1af49c38f748337423c44788311086225c42a80bb1ffe3fe42e3817b000613c4356819b14c62d342e9879113d9066e9e6908f112a21ac3e1888f10622d8c5628a6704a20cec35e86e5060e0a0c4f8861f095105ee52f8b27165215a40abc8870f6a066c92c40bb8c3601b40f4821b017619b4011850306622bba05dc15700da08a405d873b210a1cf430d8003081e07a4384908f1f02223c44b86f30c06217442a8973170618a45f4833112b6175c2ae836b06da17d42fb822b0949055e10d806d045202ec39d8709211e142c7c040bb80da08a405d81a90b56126c11740bb84360a8430d806d045207a439c869d01762bdc384897312e22e0c54883430e4e32dc44a889704a218043e1886b10aa190c14182850d7a1b1436380f71e5a415427185db040617e205dc21b00ea055c30d81e90436423c4468f6f02f601b411b823d0716223c42e869b04520c6c283841f0646081405d85510aee14f450d83ad075d02ee18d908f111a3dbc34d80bb04122fba102c9fb040a2dfa0bdc69b13ae0c6c20f857704122bc20abc17b0c36423c34d800304360a840f4823102ae091405d8bde848b423c44b8855111e20c43d38739081e0a842b4841d0176286c09882070a4e06d42fe80f31c72466a05dc89510d6180405d8bf682af423c44b8855111e20c43d3873913f61dd45be8131202a23dc103936904ba149c2ed81b50bfa04740ab91bb233508c618d8975000601b411e87230e5a08c20bdd08f112e21543cb888f0f4e217438487390c36000c207806d04360a84391822903d2293c57a8aed0c0215a43128245077e04c410381b502f617f40798db1233508c64c583b08437186c0f4821b0cbe19b4011814715e9086e30d81e9043601b4114861b176a08bc1fa81a8845f01b41148f2926e5086e30d821b028f227c0a3421b83d20f3410d822f00da08a43aa908507b908be0f486a5045e0e3c53085c104621e421e6c06d04521cec84284e684372a1c0f4821b00da08a48478755112a225c352891f074a1f0c435885514c224944948b450ad20cec128841d0d8e427414280f7071e41542ed90148437293c1308abf123a09c20f4c1e907ce086c336865f0046107c17c80751626138c4f085771505086e336821b241e225c42a866d0cbe008c17c807509c6278458083cd14b10f9e00181e90cda197c011889f07ce021c20cc579043d0f9e0f4866d04c21a8c1f3870f0831142e4468f6f04b1141e0b686eb063607bc5998fbf0cee246a188c5d7153d096635791ed052e19020f4c31103d209621a1c97500060be49cf86d317a2) (ReplayFast.packedGroup 6 0x34406980d501863a6474e85f11c5a19dc6a785ed1d36121c8e58e9281e3034406980d501863a6474e85f11c5a19dc6a7810f024a3a5c10580f10dcd082e0928e9701a2034c06a80c31d3217c471686771a9e02340848cad00be043c745810d04160a8415682a51cb23a243ca8ea10bb622aa105c0d101a603540618e990be238b433b8d4f021232b425f810d01d638e4441412581863a642f88e2d021e3a2c06880d301aa19dc6a78109195a12fc086839908fe049450487730ede41c43fc93d30ba21182092c0c31d3211fc08680eb01a60a8415682a51cb23a248f58679102503c60878e8b021232b4046806501863a6425f810d01d603540688479090e082c7498e89073a0b74238867901e241643e690ab25ae078c6ea94c51c2d03c615282dd00ca0a3c10b82131cb2234c18580f103c6079c70b81251ba90c2e3b381dc841711e424388f3073a3a4a0eec8170fe904360618e99021a3a6c2178e9e821b030c74c810d1d3e10cc2128cad1d2604246fe8e2d034b17c474e41138e8a3a42086c40f01863a6410c8e9508224a9c74940c38226041c0868e8b1a9e32b425280c3102e2122061c10d195a030c0ee8cc3034907762498cac834b3a4c2168e9e8187044471684290ed21ebc25281111c5a041c6a780eb018606946cb40c381861d943b884a506923a840868cad020e353c0888e2d02263a2c07581dd04160c2c23c83370eca1dc43b38cad00be114c1be8f8f0d1a3a24454879d074206742cf8e16866f044c0868d99094a2752185ce6f1b520a841528e590f2a3a22105cfaf07461dac3f083491d4204340838d4f02263a2c2798d9911e60c2c74441dd8eca1dc40868cad020e353c0898e8b1d2e077474a8003087236647498483235a34b46d482a1054a186c72c8a811d1107760618e9b0ec6200c3b383491d420434656805f020e353c0898e8b01a2130c9e9941701e2150c31c8e891d3a4b9c34289328187077474b80c3066d077607581071a9e044471683491d4212940ee84b31b2e406c25440c3822238b41a48ea103ba03ac0898e8b020e353c0868cad094a1da43d7876300be030c17082dd1d223a24105819d06b2385a259c7690f5e06960d2820a83bb07740ed8e9d10663a42254ce950ed21ebc25283491d420434656805f022238b40838d4f02263a2c07580d10952130c1d084b31d2d12de7238e168967391c8bc8e1689531d8c04680fb1d2220cc74e83b5004a3752252c10d195a044471680d106eb194c0b8837489273a542118e9e86930cdc1a48e9302263a2c0868cad00be041c6a781111c5a13340ee8ee30ece46dc74f442983ae076470b92631ba90d266618e950996044c74582e3021a32b402f81071a9e00dc04681111c5a03ac06883491dc61d9c40b89271126194c1bac0251b2d0d260888e2d03ba0cde4c38e9c83270cdc0c985ab2436072c4b343379ff60d220c9c337032616ac1a483370e860dd4150809f031e0d5c355944b06c1064e1ba82a10692064c5f14337866e1acc1a48f87066d064e0c9809e87cb07ec98243758b5615bc1a48ffb0f8d0d2632a8a86868b19cc4a9922c8217042c426432d88f610a216ac29305a9037606e86b501ba07f45d38349187a0dd41a283691ff61e247f88c19065a34dc2148c38868b0dd406e91ed068a0d721bac0dd06ea0d748f6831b27c207ac87086e51f7e10d21bac0dd000626dc1b9837503190e2e0ca851082d70c9c192862b27e236641c1816a869303740f4874285f7081c1f241e98006264431b418d97a20be2042c085119903760c680dd26aa2ff206ec18d01ba2adc5b88365000629140f48c3d04d2214447b8c2c83d32dc455b80a108f226dc35886db07ae4ebc989929d047648b437e860b18720c3c4c98c4118d2174c17d418d865a306438280dd156e16e45b88365148a04c4103834918723ffc5fe86a70e7d037604f81fd174e07a452280dd18320cb41c58c3d0d5618240c68ff1187106360c6817d05ae0d820c6c5d313762f5a06ec5c9027e47ec06e818d185a2ecc61c438b983234dc196838b06d248141ae8c3902fa3f9a1c5c1fd174e0e2c214c6151d590e2e61c85c5093507a60f4809e83fb0a741b881fd12dd0d1604f93e1037615ba0fed3e506a24f8c9408b31068902ce35884f107aa07f40598ce286a702646ad421b8abe086a00ec3530e3a000c955838b003910762eb918b105510662cf93ea87eb081c2dc85fc87cf16242f04389853a027a16bc0991ed90a764b7829d07ce0e2416b43e78e3e0dc41a8858e865f081c3c0417786e20d440bb42d786a200a20ffc0231ee900ae35c860917c20a5c0ff82d700560cba1f2c56b06910d5611f805a867321a44358873116a26b2120c0231e4508e6120823900650c160a68c4e85930d7c9f0420f841e3974305860923be1142107d22d238108361008354828b051488841cb801e04620c8c19105bd02be182871f11cd01ae5548c0b146a081c0354099843a000c02986b309e202bc674865b0c12311202ecc39173e094458b405380ba33a402b80530006027c9ed8098831313ec22840998d52026410681cb06b2062446e8bd10d9a1b82106c20d041e0ce206bc4ef05310176001821d0132027c91683cb00ba499427b84ef27b6229c5e8874701ad0176001809f245a087404c88a7013e000c3588099043a)) (q (ReplayFast.packedGroup 6 0x77423c9172801b00646a78027195a00dc0038e99021238b4061840f087e111444f84f109de00a436e800d1d16366474882e1204e0a8415282ad1d12014c72c4029800e3a642788e931d2a3a7c20781990032353c0138cad006e03b40848e2d1d4201dc2658415100a202c406877110fa1db405280a303ba1fd424182a11d16327c74b83830132083c74882e7194e1b2433c91de804f001c74c9197021238b401390211b2d009e74d80071d323e4474981091c5a04b40b4851f1baa07b47d38a21004e172c2e281bb1c2e00a474b809b099e179c01d40298032353c2418bdb0b16178474e4027825a04247168e9b02d237547d3801903a200a44da4019800e3a6401384a7021238b47a88018804f042471680190386365c0e380071d32030c0138cad02ea00e474d87ad1d2a00fc27c84cf09aa459c74b8ea11d3e3a2c31d87b8807f04247168019038e070c6cb8027195a059c6ea80071d32010474e81ed012a00fc041838302263a8201fc0071d32042471680190386365c0138cad02ea3a6c3d68e95088a3a4c1c98e9f081e071c0b38dd500820e840dc8e17009e07b401c808f023602547458d9901ee243c8688eaf05b6230403b4027869a012200cc1091c5a030c108907b195a017c0038e9909463a4c0848e2d03aa07ac0f881ef03da385c74e8e911baa023c0b38d97230e0ffc7458479092e03dc1708e97072a13143be848c800f001c83d81091c5a030c00c821103da37540f78007195a059c6cb816d2059006600c8e95097a019400381091c5a070c0dc81c71b2e385c0138cad02ce05d46ea8e9b03da013c01f81f902c208bc7a1853f0b0101060f68040809f042471681ed03c63a74020d0af024e08c42f0403f995a03e43a1805501860b3c2558e5924ee26941638e8b1982503c7444027a0f6001a00cc00720f6001c0848e2d004e365c0e180c31f4a001c0848e2d004e365c81682a1038632b400c8e93007a03e402f80c31baa3e5474e8e9f097e079c10881eb03de385c748808f007e3a2c6cc82e1206500fe83682bf1a9a0b9c7274027995a0064749842701f2042471681671baa38ec931802f1c2e009c8bd94032a0a3a7474b8ea10b1611ec64981d321ad009e0848e2d195a059c6ea81ed02c238ec001822f000e025427180c30802098c8c787330dcd006600381091c5a030c1cd80191b2e059c0ba8dd51d3607b421d8dfd02c2498c1178faf1ade3a7470b85a91d2e162c74f800f08661cc45e540198736070c816821103da052421d853526060c0a003c1091c5a3b440138dd5009e00647498d4f021238b40038e9b029205a46568d9720f23a7c207843d007e0e0c748403f9d2a151c44f806101e602340f285ed1d3a22f47508077136641c41fe4007809e042471680271baa030c00c8e93206e32b40b38d9707063a440f280611a9e03cc1088199036e260c70b811d007e3a7425f80071dce3a5c74486870582027a01fc0f3011a030c6fe8e95097a3b9c74482f11176095c7508e9705de1d648f44027809e05cc105812509c608640848e2d268a365c6a792631c2e06840f6815d004e043401f816101863a7c00780411d2e01e403b8659077d05ce0848e2d03da057400d81728417103c09281091c5a4d146cb8d4f24c6385c0d0804f03da0574013810d007e05840618e9f001e010474b807900ee196406e83831e85010623f8040824b042471693451b2e353c9318e17034207b40ae811700323a4c105843b087a049474d420ba33a3ebc74e80071d2d04960ba8cac80f30bdc26d9104809f030c00c8e93009e32b403c84331d3d01e603c81991a9e030c00c8e93009e32b401b8e8b024a3964660910d214652aa092c0790332353c06180191d26013c6568e8b04163a5c04d839d03ba1d943b8879d024a3a22105c0790332353c06180191d26013c656803708fe12ec0204125843a2eaa03cce9f01860064749804f195a3a2c6a780f3021238b46fa807908660774526876b0eda1f844168f951d3a12fc27580a1062501e62078e8b00323a4c6a7808d09c6042471680c3195a37d401b81251f2a10ec1d0821103aa07bc03c82e11d21049665681091c5a022674d814902ea4d146cb404181e638e40524019818600642078427011232b200ccd4f021238b400c804107064e32020c1091c5a043424380f30082066471c8e788083042471690ed285e0b7a00cc019195a3a2c6a7830b090e1dcc40a8829110636a441082a1054a39647508e89043a1e5417e829f1d2e19e423140199a9e121c02181730032006c026804b1cb2365c74f861d024a082c7458e111b5201043b980131b05082e24380430416084c74a87ff08860f1c28f8e9a8427042471687731cf206640d082211c2d082e2438043021238b41f783930d120f0c03b87fb117a200c74e83fb0a9238ec6ea410d898212fc75088bd1d3904260618109195a04346ea8165219a365a0b9c0c31f41043e2438646821b042465680c3021e365c0b98e9b22d642bc74e812508960432092c0c30111043e0848cad018621fa086c5f11d31042603782010ca60424132806f04020dd2084c06f0402498c32940f1830604746ea40eb9cea38b2068c4bd090e13aa061c98701863a6406a80d101a63a7425f85f11c5a042433b810f195a353c74580f1021a030c74c80eb218e0772078c0f11d2a) (q (ReplayFast.packedGroup 6 0x375474b80191d26002c006840f000e00942208e9527a6201440487711f721e7c70b8037033206dc0de8e2d1a9e010c0778c64806f001c006840f0016110474a93d310123ee43cf8e1700122562012cdd51d2e0064749800d081e00240038cad007a009401887630f161e7c4ac8e16806332b4003807d100236646a6906d1a9d009600c8e93007a00342078007033210ac6a781c3037a38b470b8bc903e50066005800d0012111400c401f837a00ea00cce9b0e6e07d2005c00b1d3600640068e990be6115471640199d32002c74d85f31c5a006474e84dd1ce9006674c800b0bda3a6a005ce990186007c010800b1c5a00640d2803f00122d4c0038e93287a1d8c4018581004a0fec74a92ab22f500960ec8e930aa2003401280370062353a01bc007287a1db441680fd081e03440ce8e951c2e13740fb85e88063001c749943d0ed61f8407e80c326d60a849818325100e41b4744941b1d150096003943d0eca1ff43b1879b0f1600f402f800d081e002409680c3189627244618e5b1a9e01441f9814312b211e408b8e1702a2060c38c80251fd50066003800b1d26030c0cc8e5b1a9e06f40e48018801738b4018800b1baa047c85781a48017003421d8e95089232b407e840f000e030c2ea85491d3a00dc3b4880100fe353c6cc8d4d059e002a01bc5e10b1207640cc87a1283e063c70b4031801a10ec74a8449195a016471680fd081e0024061814312b2045c091811f1c2e077c6ea85d50a923a742f0858900621e840c1819d1a9e472424e91cc806332b400380c30ed2200403f8d4f1b3235349b582cd0015007e74c800d081e002400380c3003e3a4c02c8449087632b474a80311f2a050c7ce8e9d022e37542a48a2511d500c644f8e99195a03e400381990386353c01b88010eca1dc405291e908f23a5c1ce880f07d5007e00f90211959007e061801f1da2084200fc0070332070c00f400d80124f0c00640258ff20e544088c9307860f043a6860309fe4a3418f86f6803f396c6a74019867e1d0a006c00d0012161a006ce9b1332002600180091d36007c74c803107ae010421e800d003210042f985ed1c5a39d474e40199d3e3a6c00384570ac200640728e9d004a15146ea400d9f5200342b0834280833a7c0048e9b000e3a540208737146600641f880228083150c2a38e9d007f34246ea40319d363a643e8844d0be617b47168e9d03e2407a004c01f1d32146c06185350a523a4c0188479001200868668cac8013002400380f9007a50f43b2876d0ffa20b401083c1078e3a541c883951d2e3a7c04d940321ae18747508e591d8219343d14009818610442138e95001232b2018c5351d26007c74c851b000e00c420780411d2a0e4c024804f195a00f401f943c809f030c86640498a6a3a4c06184871a9e0ffc02883f31c5a06640de8e1700923e846564049800e50f43b1879b0be23a74684914d1ba901062bd840f0a6a3a4c294851b000e030c2218cad1d3e03e401e943d0ec61d943b6879b0ffa20b4020848708f6353c74b83ff07e63e5c8e094031c5a06640de81390b120c6470b8ccf22e2075c0784041800e287c1e390d70046197c75086cb143500c629a8e93003e3a6428d8007018600c474a80091f5e32b474b8427007a50f423d8395007d00c629a8e930a66007c74c8411006100fe99387648063001c0618a07090e353c028856f016d007e01f801f0fa2003200fc01f0a5214cc006804f0fe1007e01f8e9326aa146c00380c30136133c27c801f1d361f8c21f857b195a083c74f8e950726093472c8031092a477c1f8801900ae14a406182051baa152474e9193068e1c843d1844f228100c600f8e9b0fc6001c01f93550186133c27c8e9f041e15ec22c803100461d4c50f8a470b6e28cc2bd84e30bae107481e86bd1e0a0372018c46d001b001c2f0800c803f4d5406184cf09f200fc2a887d108de4a8c2398f97006200bc00f85391d2a1de402085470a8637548578e9c808338546a78551081e133c0038e9f08a6014c8108e2d0bde3a7412981fb1c2e37540ce8180807f4d5406185350f4a3a6c74a8049081e111c1eb83c91d3e00fc7c78f0d099e1cdc020805301c6015474e8ccf012e01962f78e2c80ab07546568e9b000e106470b81f103f638b46ea80f5023a28b4519866d02a5014e33c889f1d2a030c07482f505b63a8403b84cb264901062a385430082375201fc049088e32b49aa80c30f4a3a5429a8e9b0a6e14bc74b803f1d3a1784027cb2f260900fe00385430bde00fc71683ff1a9d01269aa80c30f4a14d402c8437075e13e446b84d5029e3a7c39b865900ee008c06e404187ca3a7201fc421004d00ee3cf8e16804f43544004019945e12e4519400d9e4a3a72003c1091c5a009c65680890032353c0138cad01da017c04680071d32042471680c3001a08447ca81d503de07b474e8e911baa000c207843f088a3a541d08e930a920e4c1fb907120ea0bbc1708ea100531b74745400d800e3a640138cad1d3e003421684231d26330c74a400d801a06640848e2d000e3a6400c8d4f004e32b401b80ed005200ec3d684790b9602943b9876703ba459c745403b9d423a7c44f8027000e3a640848e2d0cb201dc5738d9907063a443a28e9d062e19ba014c0191a9e009c656803701da001c74c81091c5a1b7426a8e8b218a) (ReplayFast.packedGroup 6 0x1b1c362849f0be903664f280f50e1a226c07c83ad244e036207cc9e500b6275c07a85810e1a226c2c28725111e20c406c8d6b1cba182c896907b009a35ec7d0848709ee3d5207ac07707ae1f4403789dd11d2152c27183ef089903664ec819309fa37da010c6b11ad6008400140898d62154400182b30112064c3278357113e08a4068823f04761cc43a1802f17561be406c8e5d060e0eb422286e10d7a116c10f87d315da2b0413a8a5081e7227c13640f18b760fe2077c5c907b103b62d7918081d7184c4bf40df89ca2c0a06cc7410ae5034612183de818715dc2a040bf8b760b4205bc149195902c609882fa81530af437188b90dd100a6418884300510226044859c814b1a7c34140858d620212051c0ff080e041204dc31505a90256354860905ae3fc41a2405586ca0152044c3d520ce13c401840838c6a2a9a020c041165901fe06f939880f305f491c4077922601dc2bd807900fe27e435286a114820194523407f80f215ec03b8a8b14821a8c34e8a1f128e291a03cc0770af610144e78a330bae1c4c2a8807915162904381841f147614147f9807f06d221dc0cf8be480ff0d749f0817d04020ea203cc0770af610144e78a330bae1c4c4f288e111be236c2a8840f13f20d9403c807d14821c0c11690cb23ba3e0c87484c101fa0804101836905de0e3415d877a80fb04ec0a083df0db501e62bd8077139e27e41b2840500f228cc2eb8c63147617847f9870314824ebc36d80650d6e0c3c94e805300ae35da03cc57b00ee0eb41e985310a6a0f5c2228a1f148216dc3518913139e0be424d832b13f2291c11483650c06156a03bc91300ee008c354807926aa4c4c057407980ee003c03780bb1789012644f8355275e183437c806507ae4e0436d86b10062099c01f84ef09ee0dec1a7804880ef01dc9aa829d12de0dc40368b3104b501de0e5855100ee28b44ff86b10db64e041eb870f00621c94271889710aa01e203bc913039615443868725112e215403b86b10db64e041eb803109c601e63a193130b563c942fa40778e1a1c9444787010b2627349aa8a190bae254492586750d7a138c79689f280df0f5c2c2406587ae48b2030c33b10f24cf202cd40920560b4a02bc8a3148d01562df86a70fd9014e50f9413139d01462eb8c28809f00b4256404b80ee22ba024c37b06c5010e98f93e70c0901061ee8ba4807f0a7c9c18f0e807b13fc054403b804648a201bc251000d00c640c8fd10d6239745ba83a7031100a627f80b0804f1c2c4338642804b1b040034021887604ca00fc371190100664da8d7d0556168a009c325064e178c0909356801b036406d91550dad002e5238c1b02622ae2003c007064d00260a180570649001e00380c3001a103c00580191d26007c0098199001211e424b8d4f0086008465687e3088221fc74d8e951baa151c01280a50ee61dbc82e83b50f3e12dc74e4025801a002c003840f002606640048479003e125c6a780191d26010c0108cad08823a543f18e9b018621fc6ea8547017e03bc9788e2d101206dc7dc803a8043200407691728013002c00f801300323a4c0068009000e008471681c5004a408439b8e9b22ce36642cb4025a2ce1f8c1078d99004d008674f800b003e00846a7801303320064749800d081e001c0128e95072600a474d87e3195a200445287630542200c6dd8ea10dba3a2c15682a51cb2026474440298aa21cdc00481f4804b080421f8f971d3617142f78e9d25a6073a010c00b00a2385473e87428027007c00580c30026125c1f94013818600846a78013004a0034003806f00323a4c005801f001213c4107802784ba277a012c00d081e001c4008763005e3a7c401806f0016007c26780191d263664278820f0dba1b7c2388ea1079a1054a018e94802701bc004801328da3532009ce9f1a9e0034207800710021d943d880ed00323a4c02180090286015c72c89c10c3a08d411980a10026367a00fc0191d260034207800901863a5c00f811f10fe32b474f80250286014402b80271a9d009600c8e930186007c43f8cad007a3a5c006840f000e06640128d4f100203b42419172804b007c0128e9b023e42bc74e8e970016003421f8e9509863a7c061887f195a006474980071c2a070c0de8e2d1c2e169407a858b1d1a277403b86dd1b31009600f802503f607b40328e9c804b00946a78009003e00a4061800b003e21fc00c8551001a114c26880251a9e070c71685ef0bd23a72014c0511f39009674f80c30012007c43f8019001a32b47498e97072a103c003842b01da120c0cc8d9f0c3a2c3472c401f9baa3a5c00c8e93001a103c74f801f1d360094028804b00ae353c65680279cb2353430e8d2c803f0064749800b001a103c00387e3087e32b474a84c30052009c9e984171a9e20246cc8d4d1f72007c83640298016003421f8e9509861f8c6568e9f00c2024c00c8e930a923a742698029033203ac269889f00c2001c06180f503b242dc3b1879b10ae0b6c07481f7229a385a014c00b001a10fc74a84c300323a4c3f18cad007a3a7c049840f018600c43b18803282e01dc4198e911f2a38b407d8028804b3754005800d001200942a285471d3a3a542698441006e15445a981f51f52103201bccad0aa23a5c00c8e930016002400381990856353c70a81bd03ea17849da8734804b)))) (q (q (ReplayFast.packedGroup 6 0x1b0c1d68a3303ea087a029ca1f002a28a42dd8705011223844fc86a700ae28ec03389cf04f6014c1b288a1030e1ea4509807306c205f40ca81b301a21bc2039c3650d4e0a1c07f82b7045209f41378dab19223552033c09f00c602f446640578d6223842c48057139e027c40d80990689015e00a8a29143e16244fc86a70b760664050836504f601da00aca1f11c200544e785bf00fe015c1b4835b00ce01cc4fc827b00a61a9c1b28077a3c228ec51985e1188e3fca039d25505e60a541e8406780ae0da41ae817d06b60a1c03f8a3b143e290403391ed1466291c423909e80cf290400a8073139d015e02b88b10109015e03f80671482478451d8a1f002a273c2df8843129627e45198f5f213e01e402b4067802a2384001807d00ee1b6c0328066810b421c519407f8b82486c2e0841f093601fa039c9f9011601fa038c405002a064a030c339141500a635e811d01b9001619a8a411ff6287c523802906d20012014ca47002a28a41ad9205050e28ec02b8fc7221d0016301801514520eec35180050452189c4318a3303ea20dc0384005802a28a4195812d00090046014801110a2480200ac13f002a018400140158006238404285c923f601dc00a855701322e5c03f833d194e01cc354814e80c301dc06440398c3601fc4fc8389122628140448a1f11b628a43548ff114764784057805509fe0eec38a822d0d4e03746eb86630c0209441cb885b10ca0aa405f806109963dbc42087c5063e0c8436381230fb603b4141803906da117418490468117022450f85bf06ca1aa498980af0286037203fc9f900fe0d9404f89ce80ff01540448a1f0b6e290452386030d3a1c0c46d87ef1112218440f8871108201fc514808b13f208b4097855b14260eb41de80770fa22f6451d805723c2273c0298f85014a39cc247850d05120a2c0bf80de811729045238a1f00fe28a434e87030b6e22244208a330bae209420f8a3a80ff16dc34e87030fde218404487cb045a02744fc4015802a47ec11b80fa80f717643628bbe804f1af4013405580f60154046808b004601fc0b090fb1299022e03d81cb011a022c02a807b02c2023c1f6886f1231023e1a0829111cd022e03d800300fe3ffc045800f00f60154847886f0046051c1f6408b80f61c040458091123224241aa805b01a223ec114806301fe239202ac88f111a22447b7808d011e015403fc07b02c2046202ac07b0e123ffc4b588730e0201544d786a909363fc403f88f10cea24c202ac07b1ffe25ac3808093012219e434f86810d7a4e7c49880550f1a23c2047c88f1086224403d808f012605bc9f181191ce6268a0b7c16f12de4894146835127ca33a40868807058a100c6fc416f80f6024c08c934b134505b603181658772178a046c07b00b6090c11d835500061c8c045808d01221ac43a181010f0a034496e816502d2008c01f8d5882d31824032865b0b990596017808b032a013c46882df12f60dcc46b829882c3003c03d407f852e1abc91c91ed0b360da4952869480f701ec46f807b133e058403d89ab011e024c739884310a2211441e85d30abe141403f8713049e23dc2a6895511f205941a88f731c3e26320b0c16100f7325c63d800306ae5174360857b064e0fb4096816900f6251401b890c82d3252401b891082c3058447c85c5093605a205ec0bd249d05a60b0878d11f105867ff897902c224fc0b489210b72024c04686b50e86107c0f4898d13620eec248881d10be027463789bd00ea0fb20b4cfff12f21a7c35189bd1dd626c20b0c3650b72023c04688df040e06c43d5885911ee267a0aec00f192e037209dc297071648e2088c16f27c5025e14381cc80d30444870809705bd006e2a8802d003604ec14083d700d1054e1b9858c82a31ad418d82c8829f1a4c4298696827304e46084149813e245a0a1c6010cc605ea09cc56b147504ce5af811916b104963f4835c8247198c3e0411d8cc611d208dd07b22660b6208bc0d301aa13dc18e814480f722fc41888510b6a154c2eb884b0bee0da4106406787ae4bac29e8513113e08e40cb8c61043a316201dc1170aa2008c391896d0076092c4b1837706aa1a2c2fd86a104e100ee125869d12da1544011803b211e223c42e807a80771a7408b80230eaa1a2c301869d0e4625b401d855106ca17ec44f8241045201b41958ae900cd00ee4b680030aa21f441eb89630aa21f441d6824b0e1200ea08bc1930aa21c8c2bb85b70b5a15740018a170fb2119a089c0230e021cac44783110bae174c79f898518410436a258b30821315541954101812a027a07dc077020103d635a8ff081b334349f0408981ea3d7407c80d90112277c38187070e363fec4f089db13ae175c35185b71f0643a41b486bf06b6278c1ab944a81f302244ef810901f602241ab80f881f7000c07d810d06ae2792086c0fb0112277c1a880ba81f702244ef80fb02132794082c00f017503ee03b873681b3036407a407b97b204fc03d40d9800603644ec807718f503e61a68b3a81b3036407ac9e50112072c4ef40d986ae276c193812d1269022606c80f50112276a07ac0f50326276406c86b113b61cbc27e85530df2116c31788311ad903d606c82b30005036600189db13ca226c46488c5081e03d40c980d908f2419c1ea89e10b0a1c34392889710aa3d044a885d70d1e) (ReplayFast.packedGroup 6 0xe404e8c3b053a2fcc1dd85bb0a36216c43187e5106e04e420d8521025a1bd41958b9f0e2a02440108353013201748a2835a813b02440108679013d02460098c3500722fcc0108091182204d41dd80a50a560cac61d812d0aca20d4430809c814b004c61a803917e6024460883bb026a00140528559184502961148013186a00e45f9809118220eec3518835105e21847b78d430c4e096461d409786a207f41b8871f0b1d023e637808f01b902463c48020811f00e40098c351c6e239c61d401380420cd4010809f0c12004a03cc67300d70cd404f40399ff60082013c7931bd1008603580030042009c1ab8c7b0af62cea013c02106ae0d32010c06b004e00e461a8aaf00f22fcc134802080f3009c9ac806b186a1c0c58b8003007201e45b386a5045a1fbc3ea8097056a0c1c7334079804e4d6458b8aaf00d630d400180390d76024434e801f18762e7c047831b09e203744a386e518221af419d800510d2081c09887a700f206ba048c02726b201ac61a8703155e00e443a802190a20084611406b80d616440068027155e3044002807f184501ae0018027001a00a431880598d621674278865b20ce0f541e7860909b233aa013c10500b2009c6198023211e223c3808aa90072513c5f6898503362d8202cc0270006227c01c805b06aa08ec1728fd500d601645b280a520ce13c45b18c450d7e0d6c1b481fe80d70d5402d80030072016445b86a10d4e2fc483383d509e213642579177016501660c986b70351009e001803f0d522c445548709007205dc3a1808f173228d42d58c310cce21bc1288755111e22343d388311ede1f940138091128e2624605806b0262148c0be86f5228a0d72013c29704b2009c1f14039815e02b41b280a916222d840bb80390d5e47b414b84850afe48e41bf838100b242b480e907b017228d201cc0a9015e02b41b28b61007230d405f819b00d902fe05480af16221cec61980ad02ee2e6401c8c3500460184618800306ca2d8444f86d50d6a28349cf82f909621b4c03440a9820a00e4056836516ce02a405dc29700a502a60828039015a0d945b380a909ae0caa054c105007202b41b28b670006227c35a805305264e7c17c84b101521b44034c069078902b601c80af15522abc0bb80ba807300e41ab834d015900e652a80af003a00e4a2e8a7504a22aaa05ec251007102be05f80af017a2ab205fc355015e0d945b280bd807e000a056c72328ba02fc05640af86aa02bc05e80ad017e003455740bf86ca2d9c5628c970072094459440bd817a0d94a2e8b66817b517455740af8cf2227c39d80030e12016c1aa802304760b941938727111e223441888731ede26b405682a3015e2a540228a9e815f0d945a68b571be627c2056cb6306ca2aaa052c67900461d5434f8b4106aa2fb2049c571026224f42448000812310241d586a5168102362058bdc80a70d6c62c889f00a6000a045c9890cf5021e1dd8136810b039406a80d6802315ac008408186b60d841b4817d211901fe098813c804323dc00240118ba60042009c2d706890036006831d0d62000c15983570c9e3d7444f823b0486034437c802f064e18bc40789590042004a03ac7e91b35008611d832307a21cdc22293c2801b1ac437486e309aa0084930911f0e5e1cdc00686fb0df218bc11d832300061d743c1843505ea128409540218d621b8c64b80210dd213540018445245a10d2010c021223d00f603a803d145e2c2c64b803917260d5c360879304f21cc402b8d9918ee1bec1998ca10706323c1038aa31b5e088c2f08cd480eb00f45178c9717260d5c3608793161605aca18403d81ba01d4612803d000628bc0ac806f154601dc111879080ef1ac4989403d82ba03746028569241e01d4612805b0476090c4cb872100ee30ac3558609007a04a460f407781ba30142b4920f111e01d4612835516b61c044c28101154501d606e815d0231015602a80ca80e7015482a40718c0e397403983db0e3e181c07583250c5a01c460040738e3e0c9404083cb113e4e74007860708763ea42f181271e6a085400240719e6a0c9a033c5d70e2616b410d934710ed015e436864e808711dc7ff847080274c0c00982df053100fe0b4921a80730d5ca2e802480632b64585814d125e175c015c6f50c6500a644f807d07ae2a2c63185e11ee20cac11d8243002e0a043a0937f01ba00c40328267087e13bc01f84311d7d001647080051ffe00a4520802b1ff6000c7fc878502d202ca015c0291482001411f859d000500a60028029033627e2014c0290c3600147ff82a100063fec9aa8291039a04245988e668053022406e8663000a3ffc51d85d300e2000c7fd81fd09e2273c50282510086291c00a89f91e5a0a5c36680ad01e500561b28142800b022450f8015145200ac520800513f200e401489cf01ba0d94331822a805300ac5208089000a27e411680151452287c47080030072273c59d836506a21f2c0438a46800b00a402b852b0009015e014832b002a28a450f802b148216ec28e8a47013a04b4431883701e213f45194029845200a44e780030d6a022418d834d06460d4417c86d502a613dc23e84ef00d2046c1244029943e00ac52086a3011200a4002405386e60632014d1ed00ea062c1b480288057287c00a8a290b76014c11f802b2532291c06e86bf1452)) (q (ReplayFast.packedGroup 6 0xe3c2bb820900264c4c1d280490d4e0ac40468000809301b494e81cb1686024c53440278396008c84788950f86223c00b806d253a36d419e8229269e01143aa822500f60944012909d050a0c8c02f80f7009229a44f987910aee176c039802706d625da024c1cb0e02512415789cd0002059c0b88d2302b634f2022c0230e12005c0e58b2b17422e0453b87290cce1a9c16540238046003c0a3801a8047008c0e5801b0e464d54045920f111e210c3ef819308b211a40099153096900ee11e806c806b09e466940238036000c833800f028d006e011803500360124001402380360d5400d8035217e00ec00d803500b61c8c011804f25124d3439088ce8047006c01a800300b60f5c01180a50476227c2cc82e50a7a0c9c2a883e902a6044c8f582fe8077006c01a9381000500d600d8355013e006c358830d0005006e03b801b00764d545da80350396008c9a78754806b00ec03b801b03961c8c9aa809700da018c2b18651006a33a41ad8369066204cc1b28aa0807701dc088803a80333ffc00c8012807700ec03b801b0046072c0638725111e20c40c980450eaa2ed41f08fff0026454c8d385de808b072c3e7804506ca01945ac40458396011455040778046423c4468f6f000601dc7ff84f100261404796407792ea000c35a801b00da01dc35e8f2d09de13dc23e87e90136036203bc01b0006008c847888d1ede3dd499b836900260544149806f92ea366c0c640658b72175c3c081a70825018e7ea806c8037027c35a8ffb0e8616ac2e280130046423c44881cb018a4d2c5f3845f184d005e0328355002d00662b4920f112e215444788431062055a00bc017011e005c00d80650e464f349aa807914a1005e00b8569241e223c44688971062210c7b788550032004c2e980a70f761ed483b8a83266e49641d987a103c2131c23d82ef01fa241402a4019802e019402d801b003201145294019813e018c8aa8164802f019402d889f00de004c00b816d013d005e03780130006103c032805b0476227c052801b0e12098494e8a510b820f5c00b8089012e1a2c52980190646264c52585d7029a1e0469283911fc2378407e810e80df000c00d80650ba601dc5278a5100de423c5df88910d7a4d2c22c845f1c32296a03bc0650e46040200dc00300ca01f403b873b0102006c45640818152423c44788310102019403b807d073e016c2b480d1009e48b41d680a2815301dc03e80650b0a01bc1d688ad0ad2483c4478831014724f4044408180ee01f40328013014601bc04040a38026174c3c8808881034f34456407780ee01f60cc80ad00c901de03e85c3241e223c418807703320d940404077a41e225c42a80650112192c03b801280fb019402d82290b721c043aa88b7252a161435586090ad2000c1d683d71582028c57640658396019457985b700fa295c0548ac711ea0d944b29294815302a401181cb23da0da424540a98396019403e8a57211e223c3808af30cea2b1c44b88550d6a0c6c37484e3011215dc1fa407d80fa072c0548013242e175c58440a980fa483c44b8855111a3dbc44788431062072c0328af3122a174c541933724b20ecc27284e903b60bbc02a87a10f76244c57f407d83962592032c07d00ca483a03ec1cb0ad202a2032c89710aa223c421883103963fec7ff935514ae004c0ab8afe8037000c9aa90bf04c201bc1eb835500b61c8c3aa908f073e225c03e80d100ca2154631801b011219ac3258012815b016400140a9a6aa2bfa052c24300b50276631801281231684009408181f229245608df3158501468058eaa803f007c0488a41003e244c028401f8176007c7ff8080803f30fc6148013013a2ad4002855f1ff62fe458a801f174902765208013040e30a4033c55f00cd0246002809126aa0142048c091039a0a1c55a80130b662db41b2800517f2222c13d80a1013a0cac000822919d20ae402687d70faa21543f7864b02ea310a04ec00500a202440e6814119d20c940968b6d156a2fe4050827b1116024400985b306ca001410381ad02a9024655a8b6d06ca00147ff857517f209ec10380a1012204b40da87ab10b223dc6144091800a014401a8003163a0cac9f2922f18c6440c5d28c29040a11241824081869a25a455a8005040e2c741a8808106560c6c02987f328120fcc694810306dd02061a883230daa001458e896900062ad420f8c1702621ad418d84b10236316a028c081156a014460b80b1011f3ffc00940819ff60146028888b0186305c2da894316da023c0408ab4811f0d949b8408197f2027c35480c3182e16d41c48ba51fe2004c0408099065604b413f834b104e0da4196405d89fe16d42404037846e238a013c2e305da0a0a010c29b01e5007609982450afa471a009c013001a0084009801d06ae5174360805d004e2e3c583803700790176009945d0112280405e8a36804f17840138ad51736175c3318f1a804f1b042f0814d004e3ddc01b8222804317848a98a35183a004c00e835717321e4c95440138042072c00940218006008402e808f0ce6023c02e802106aa455453e86090d560b5c0a7408f80ba0d5404f802080bb00840098913181606640228c1c80730c6c2b78297123607041b040138042004c4898c108027027461d8013186a00e45f983bb162e02445b3822d0d460a740478013186a) (q (ReplayFast.packedGroup 6 0x180c9aa80730e0600140528539025a0eb41e4801302fa011403d8081008e01440a680530bf601e4008877f1c11014e11683650ab5011e0248025045a05342af8dcf0646379a022c05d000a01140238025005e05342af8d2e808f0d9494d4045800a00ec01f85fb029a34ba01ac32b013a08a4194401981c64012008c5d70075002e0058325001607d400c8035002200e4590805e806b002c0228b89000e07d42c0886d006a145a022c1f5003e011c0228010808f4f94096801f0032017c01c8045808a0dc4572404580064f9409680450d6208ec0688071023e099c002858110da145c01a80b6808b006402a838500be016a005c04503260d440238005003e0064029858103ea053401084a1001601d462491c6808b16040028059026204b42b5800506a2000c01084a1008a0cac012802f0daa05342eb8a0d28c6382202cc5b5000a0d4402c8021004a00bc27e928b0bae4be202cc005040e16d4382801f003202c403f808f0332020401d83651f91011603e800506a200841d884a1004a013c80c802e8033011400f806300320192022c059001e1a9400f804500760084042804880b3007c0018ffb00b1021603f8004802702549d880128017002c1b28044809b3f540168665283900de0288024805b00b47eb821d18b25072019c03706ca013a011cc59283a0d82010c01f02023fec00f80330006227c04f86a90936008c010832b037e028a010c021113e0bac5e8849b0d520cf400b809906460d6c96a8361014e070437286cd05ea313408a804d0bc900ce00f809f09360c9ca2581bf06c1008e045889f010a007c04f80230126026c04a84e10cc1008e00f809f010a021c334808d0066518c011408d88ca097a043c087011a025204dc08b010a026a028c03f01420142015c02b0eb5029e1bf83268123020c04840a58036020c29d40a3896201bc09240138b46004a04dc5a5002502562d38012812711ac009408d88da004a045c18f0025021e28a8012810b171400940838b82004a037c0db01090086069802080db13448c14029856600a202fc5b50ec1006600180191b55017602f8fff00b901a6a2a82f4803f000c00f80bb0001007e18d8e67273e007c33c831b0d6a1ba418d86b509de49249f0806921fe0d7a034c743019a071c46392a0803f0d54007860312ea0c6c35a801f05f24e7c73384b109c613bc35e86d301d201a43c480f5019a0da4009819300da0edc037867d0c920c02034c6b509624e7c369897505f213bc034401f8d6a12c49cf86d312ea0be427780e906f2328c912400f801e007a00ec00f003900a60078028800b003c0024041801e0102040c00f010501f600780dc80f7003c4404079801e091203bc00f054d01d6007825480e7003c3a9406f801e02aa036c00f1ee1019e00782e880cb003c4454063801e3bf202fc00f26b101760078a9280b7003c4d04055801e263a029c00f181101460078b84809f003c52e4049801e29ba023c00f171901160078b54807f003c596403b801e2d7a01cc00f161d00de0078acc805f003c5534025801e29e2008c00f1609002e0078a9c8003003c00080971751000600780010026004460d84ff0b5a3d5c01b800a8023003c01780030002004c0128005185e00440338ab9040204fc06080ee8017003c0178025047e007c01c8bff0016001201cc00f105e17ac617403790823dbc43d9006805f003c0008013000a002c5ff85b127c62ea4195812d004a0a844dc89bf1eae004455c810b027e1d4c60d9419005e01441a5836706da0dac27284e900a9004600780010026081c0338c2e8017003c0008013004a4d540c98c1b002202c455c4001804a00dc01f80010015009e3cc817880173ffc3f980b5020e0be2000c025083e003c0008fff17fd000600780390076007c01b8229001600940018c1b1572001418d8053069a054c161832300de0004013820706b20e040d18d868017003c01b800a807f009411e80e10fe500ee1aa80248073009400783551ffe1d4a01bc0f5004900be007870500263d5c02e40278b6e15ac0434025801e027c1c38ab90b0630bc0128c1b001e000c0148005003e1d2c103855f0e06471a012c00f185e027c55c807f0009008e70180128037143c009400f8e46003c00d802317c20252011c0230006009400d86a9001e3fec44f849b00da171419e8ca7013231640a7835b06c21bf437c8373037607043ee8bd1022a0bd437240258046003c00d8ffb093601b404c835b06c20dfc0df83268047003c01c801a802f00bc0688ca6801f003c00b402181ce008200cc60922aa03443c28085255a06440744017802e006c3049155000600fc3c28085255a01d40744017802e0094333801b0032008c3918975004e4d540368721047a08dc0e5829723da0d840678369032a454c9af40278032006c4ba8027008e00ec01b813a804f1abc3a1819b0b9900960e58023156216e46128a3d0bae0cba00cc023002e072c0129355004e199c55880191825009e0e5908f112e21540129355131201140248027152d0126325808e808b4d540e58a23004f4f34047402583964d3c0118017004a199c5b48bf5044a1a9c94a85771479009602281cb0046005c380908f111e00941288ab116d219d45fa4025802e009c34d81cb0046423c4468f6f111e20c4036929d0452009484e8323060e) (ReplayFast.packedGroup 5 0x20d5c0008c970002000c00292ab0e6e15ec00c889f022e1fa2002c00f001209ac0038005001600240068005011200f42af8030801b000c0008737001e18e4135800d0f26012c009814b0021004e00380051dea3bc431e801300210036000857b0c72003c00687310032005437c86d709ee01a4a258c58802b0004007857b00321b5c39886f9002a005c000800d0af6015c327834d064e126c2288b3b0932468a00cc06f069a052200bc001001a1b5c0a29151021a0c9200ac001001a137ca0186d728964542009c00502963bca008c639000e001403684430022004c77a863d1de5004e00380150c7a004c72040159c86004e1c186e680230804008863d19b21a6413c808880233c6c2f88f12801f0dcc3e4400b9de6091c1398277194239b47e88ed480134aac000400580020da41ae835b064a0c9c0018121043a00142bd8009037e002c2b78ff68017000c44f875d245a01aa002c7370003025c00f80010452002c001802926aa019400287210022008402e889f00fa003c009801711aa02742e980191082006c0be9459007600e400a802e8037002c0018029001e001403e802126aa0194000822900323dbc1db92148033216c42788d90cc601da00bc02d00363ec2009cca71fee1e8c016801a8003004400580050e42227c001832b02820ec40008227019d0006005802126aa0cac9bc802900ca057c03e800f0002005c00d85d307ce004c03d80370cc6018200bc7210042392400b8023283a49cc332401780161c8437f800100524d54032807d076e003c00b836906b649cc30c829f0032024200bc6bf00ba1c0c3a48899116200cc42e866300c2375c01f40118016000c014801f0ebd0016005800526aa058a002c00b000600a40079355000a01cc00f875f02be008413d80110ba60f9c026801300f6020400b822d1ba2053401b4017809217ec00e4013801e00146988d4b00ce0104116814d007500460018021003e002c9aa827b00521d7c0af800f0002180c03980050026005c012803b007e01e4008814d1a3e0614698402580ba1c0c005836512961fbc450803510a21f543d4812d00ee06cc116817d26420ae200bc02100164d5413d8029001e01240278025005e08b40a685d71a4234c436a8a0d28c5004e0058003003e00a43af815f00424d5413d80130aa2003c00d889f00e6001403d8081004e0124012822d029a175c015836906b6324450694630122374400b8042804f002c001935501020174014800f000a00744a5885111ed0076005800500064d540408051029a00a4007870300f2007447b81ab004d004e0058029001e006c041805d0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36284 : (runProg 6 (evenMask 217) (s36284,get4 s36284 0) p36284).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h48 h63 h64 h76 h84 h90 h93 h94 h96 h107 h112 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u32 := (R u96 Z1606 96)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s36284 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3641,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z758,(R Z4805 u76 76),Z758,Z758⟩,⟨Z1797,(R Z5753 u107 107),Z1797,Z1797⟩,⟨(R u57 Z2509 57),Z7278,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3825,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z989,Z4996,Z989,Z989⟩,⟨Z1930,Z6761,Z1930,Z1930⟩,⟨(R Z2743 u61 61),Z7561,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4142 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),(R Z5152 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2091 57),Z6886,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7749 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z620 u29 29),Z4570,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u96 Z1638 96),Z5458,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z7049,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3677,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R (R Z4859 u76 76) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1827,(R Z5792 u107 107),Z1827,Z1827⟩,⟨Z2581,Z7392,Z2581,Z2581⟩⟩,⟨⟨Z267,Z3874,Z267,Z267⟩,⟨Z1076,(R Z5023 u107 107),Z1076,Z1076⟩,⟨Z1961,Z6801,Z1961,Z1961⟩,⟨(R u62 Z2781 62),(R Z7596 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4183 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1251 57),(R Z5185 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2157,Z6903,Z2157,Z2157⟩,⟨(R (R Z3069 u107 107) u127 127),Z7776,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z657,(R Z4616 u107 107),Z657,Z657⟩,⟨(R u65 Z1695 65),Z5494,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2342 u125 125),Z7145,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z909,(R Z4892 u76 76),Z909,Z909⟩,⟨Z1851,Z5864,Z1851,Z1851⟩,⟨Z2632,(R (R Z7451 u28 28) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z309 7),(R Z3974 u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1106,(R Z5063 u84 84),Z1106,Z1106⟩,⟨(R u7 Z1987 7),(R Z6829 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2839 63),Z7636,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u90 Z486 90),Z4322,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1377,Z5260,Z1377,Z1377⟩,⟨(R Z2188 u122 122),Z6939,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u126 Z3207 126),(R Z7821 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z687,(R (R Z4733 u76 76) u84 84),Z687,Z687⟩,⟨Z1734,(R Z5674 u107 107),Z1734,Z1734⟩,⟨(R u126 Z2380 126),(R Z7192 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3509⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3780,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z958,Z4926,Z958,Z958⟩,⟨Z1893,Z6740,Z1893,Z1893⟩,⟨Z2669,(R Z7499 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u71 Z329 71),(R Z4044 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1137 7),(R Z5128 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),Z6859,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z7708,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4494,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5286,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2250,(R Z6995 u28 28),Z2250,Z2250⟩,Z3341⟩,⟨⟨(R u7 Z719 7),(R (R Z4763 u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1758,Z5713,Z1758,Z1758⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R Z7249 u28 28),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3647,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u48 Z776 48),(R Z4839 u76 76),(R u48 Z776 48),(R u48 Z776 48)⟩,⟨(R Z1815 u107 107),(R Z5759 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2538 121),Z7287,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3840,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1027,(R Z5003 u107 107),Z1027,Z1027⟩,⟨Z1943,Z6779,Z1943,Z1943⟩,⟨Z2757,(R Z7568 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z365 71),(R Z4147 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1194,(R (R Z5159 u84 84) u107 107),Z1194,Z1194⟩,⟨(R u57 Z2099 57),Z6890,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7753 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u93 Z628 93),Z4575,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z5468,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2295,Z7064,Z2295,Z2295⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z864,(R Z4866 u76 76),Z864,Z864⟩,⟨Z1832,(R Z5805 u107 107),Z1832,Z1832⟩,⟨Z2586,(R Z7409 u116 116),Z2586,Z2586⟩⟩,⟨⟨Z286,Z3878,Z286,Z286⟩,⟨Z1082,Z5030,Z1082,Z1082⟩,⟨Z1968,Z6806,Z1968,Z1968⟩,⟨(R u126 (R u120 Z2800 120) 126),(R Z7610 u116 116),(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4211,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),Z5214,(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2166,Z6910,Z2166,Z2166⟩,⟨(R (R Z3094 u28 28) u64 64),Z7798,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z666,Z4642,Z666,Z666⟩,⟨(R u65 Z1703 65),Z5504,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2347 u125 125),Z7154,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z918,(R Z4904 u84 84),Z918,Z918⟩,⟨Z1859,Z6217,Z1859,Z1859⟩,⟨Z2652,Z7463,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z3979 u76 76) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,(R Z5068 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1995 7),(R Z6839 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z2848 u56 56),Z7663,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨Z499,(R Z4335 u107 107),Z499,Z499⟩,⟨(R Z1389 u89 89),Z5266,(R Z1389 u89 89),(R Z1389 u89 89)⟩,⟨Z2207,Z6955,Z2207,Z2207⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7827,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z696,(R Z4741 u76 76),Z696,Z696⟩,⟨Z1740,Z5683,Z1740,Z1740⟩,⟨(R u126 Z2393 126),Z7199,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3786,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z967 u84 84),Z4931,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1905,Z6745,Z1905,Z1905⟩,⟨Z2676,Z7518,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z333 71),Z4074,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1145 7),(R Z5134 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u48 Z2045 48),Z6866,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z7714,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨Z550,Z4514,Z550,Z550⟩,⟨Z1553,Z5298,Z1553,Z1553⟩,⟨(R u48 Z2254 48),Z7009,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3355⟩,⟨⟨(R u7 Z725 7),(R Z4772 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1762,(R Z5721 u107 107),Z1762,Z1762⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),(R Z7254 u28 28),(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z806 u76 76) u112 112),(R Z4845 u76 76),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1819,Z5766,Z1819,Z1819⟩,⟨(R u121 Z2547 121),Z7299,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3860,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1049 u29 29),Z5008,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1949,Z6785,Z1949,Z1949⟩,⟨(R Z2766 u125 125),(R Z7588 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4155 u84 84) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z5166 u84 84),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u121 Z2117 121),Z6894,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7759 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u93 Z637 93),(R Z4590 u107 107),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1659,(R Z5475 u107 107),Z1659,Z1659⟩,⟨(R Z2319 u61 61),Z7079,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3708,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z887,(R (R Z4872 u76 76) u107 107),Z887,Z887⟩,⟨Z1836,Z5823,Z1836,Z1836⟩,⟨(R (R Z2608 u116 116) u122 122),Z7416,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨Z293,Z3882,Z293,Z293⟩,⟨Z1092,Z5042,Z1092,Z1092⟩,⟨Z1973,Z6811,Z1973,Z1973⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7616 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨Z453,Z4231,Z453,Z453⟩,⟨Z1353,Z5248,Z1353,Z1353⟩,⟨Z2173,Z6914,Z2173,Z2173⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7804,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z676,Z4687,Z676,Z676⟩,⟨Z1718,Z5659,Z1718,Z1718⟩,⟨(R u62 Z2356 62),(R Z7165 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3759,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,(R Z4911 u84 84),Z926,Z926⟩,⟨(R Z1867 u116 116),Z6718,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2658,Z7470,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z320 71),(R Z4010 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1123 u94 94),(R Z5092 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2010 71),(R Z6843 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 Z2857 120),Z7675,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨Z514,Z4351,Z514,Z514⟩,⟨(R u96 (R u90 Z1421 90) 96),Z5272,(R u96 (R u90 Z1421 90) 96),(R u96 (R u90 Z1421 90) 96)⟩,⟨Z2242,Z6964,Z2242,Z2242⟩,⟨Z3319,Z7837,Z3319,Z3319⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4751 u76 76) u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1746,Z5696,Z1746,Z1746⟩,⟨(R u48 Z2402 48),Z7212,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3527⟩⟩,⟨⟨⟨Z156,Z3801,Z156,Z156⟩,⟨Z973,Z4954,Z973,Z973⟩,⟨Z1920,Z6750,Z1920,Z1920⟩,⟨Z2686,Z7535,Z2686,Z2686⟩⟩,⟨⟨(R u7 Z337 7),Z4099,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),(R Z5140 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2068 120),Z6875,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2941 57),(R Z7734 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z557,Z4537,Z557,Z557⟩,⟨(R u96 (R u93 Z1580 93) 96),Z5305,(R u96 (R u93 Z1580 93) 96),(R u96 (R u93 Z1580 93) 96)⟩,⟨Z2258,Z7018,Z2258,Z2258⟩,Z3373⟩,⟨⟨(R u71 Z740 71),(R Z4776 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1770,Z5728,Z1770,Z1770⟩,⟨(R u48 Z2463 48),Z7266,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3671,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R Z4853 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1823,Z5781,Z1823,Z1823⟩,⟨Z2556,Z7370,Z2556,Z2556⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3864,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1060 93),Z5016,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1955,(R Z6791 u116 116),Z1955,Z1955⟩,⟨(R Z2771 u125 125),(R Z7592 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4167 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1222 96),(R Z5178 u84 84),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2131 u107 107),Z6898,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3034 57),(R (R Z7764 u28 28) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z652,(R Z4606 u107 107),Z652,Z652⟩,⟨(R u1 Z1672 1),Z5482,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2325,(R Z7105 u116 116),Z2325,Z2325⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,(R Z4879 u76 76),Z897,Z897⟩,⟨Z1845,Z5830,Z1845,Z1845⟩,⟨Z2613,(R Z7442 u116 116),Z2613,Z2613⟩⟩,⟨⟨Z298,(R Z3895 u76 76),Z298,Z298⟩,⟨Z1101,Z5052,Z1101,Z1101⟩,⟨Z1977,(R Z6816 u116 116),Z1977,Z1977⟩,⟨(R u126 Z2816 126),Z7627,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z473,Z4240,Z473,Z473⟩,⟨Z1372,Z5253,Z1372,Z1372⟩,⟨(R Z2183 u122 122),Z6926,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u62 Z3191 62),(R Z7813 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z680,Z4713,Z680,Z680⟩,⟨Z1726,Z5667,Z1726,Z1726⟩,⟨(R u62 (R u48 Z2364 48) 62),Z7175,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z940,(R Z4916 u84 84),Z940,Z940⟩,⟨Z1871,(R Z6729 u116 116),Z1871,Z1871⟩,⟨(R Z2662 u116 116),(R Z7491 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4031 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1128 u94 94),(R Z5097 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2018 71),(R Z6847 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u120 Z2907 120),(R Z7693 u28 28),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z531,Z4474,Z531,Z531⟩,⟨(R u93 Z1487 93),(R Z5279 u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2246,(R Z6980 u116 116),Z2246,Z2246⟩,⟨Z3328,(R Z7849 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4758 u76 76) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1753,(R Z5708 u107 107),Z1753,Z1753⟩,⟨(R u63 (R u48 Z2409 48) 63),Z7223,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3534⟩⟩,⟨⟨⟨Z163,Z3809,Z163,Z163⟩,⟨Z980,Z4964,Z980,Z980⟩,⟨Z1924,Z6756,Z1924,Z1924⟩,⟨Z2719,(R Z7550 u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z341 7),Z4115,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1167 71),(R Z5146 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2078 u112 112),Z6880,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u121 Z2955 121),(R Z7742 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z569 u28 28),Z4547,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u96 Z1585 96),Z5449,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2262,Z7031,Z2262,Z2262⟩,Z3380⟩,⟨⟨(R u71 Z748 71),(R Z4782 u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1788,Z5741,Z1788,Z1788⟩,⟨(R (R u48 Z2478 48) u64 64),Z7273,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3642,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u48 Z762 48),(R Z4807 u76 76),(R u48 Z762 48),(R u48 Z762 48)⟩,⟨Z1803,(R Z5755 u107 107),Z1803,Z1803⟩,⟨(R u57 Z2512 57),Z7280,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z189 u76 76),Z3830,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z992 u28 28),Z4997,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1931,(R Z6762 u116 116),Z1931,Z1931⟩,⟨(R Z2744 u61 61),(R Z7562 u116 116),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4143 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),(R Z5153 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2093 57),Z6887,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7750 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z621,Z4571,Z621,Z621⟩,⟨(R u96 Z1640 96),Z5460,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2292 u76 76) u107 107),Z7050,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3679,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z853 65),(R Z4862 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1828,(R Z5794 u107 107),Z1828,Z1828⟩,⟨Z2582,Z7398,Z2582,Z2582⟩⟩,⟨⟨Z268,Z3875,Z268,Z268⟩,⟨Z1077,(R Z5024 u107 107),Z1077,Z1077⟩,⟨Z1963,Z6802,Z1963,Z1963⟩,⟨(R u62 Z2789 62),Z7605,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4206,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u90 Z1328 90),Z5210,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2159,Z6904,Z2159,Z2159⟩,⟨Z3071,Z7777,Z3071,Z3071⟩⟩,⟨⟨Z660,Z4627,Z660,Z660⟩,⟨(R u65 Z1698 65),Z5495,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2344 u125 125),Z7148,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z910 90),(R Z4894 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1853,Z5953,Z1853,Z1853⟩,⟨Z2635,(R Z7452 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z312 7),(R Z3975 u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1108,(R (R Z5064 u84 84) u107 107),Z1108,Z1108⟩,⟨(R u7 Z1990 7),Z6831,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2840 63),Z7639,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨(R Z488 u76 76),Z4330,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1384,Z5262,Z1384,Z1384⟩,⟨Z2194,Z6942,Z2194,Z2194⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7823,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z689,(R Z4734 u76 76),Z689,Z689⟩,⟨Z1735,(R Z5675 u107 107),Z1735,Z1735⟩,⟨(R u126 Z2382 126),Z7195,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3512⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3782,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z961,Z4927,Z961,Z961⟩,⟨Z1894,Z6741,Z1894,Z1894⟩,⟨Z2670,Z7508,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z330 71),(R Z4050 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),(R (R Z5129 u84 84) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,(R Z6861 u116 116),Z2030,Z2030⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7710 u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R Z545 u107 107),Z4495,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5287,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2251,(R Z6996 u28 28),Z2251,Z2251⟩,Z3351⟩,⟨⟨(R u7 Z720 7),(R (R Z4764 u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1759,Z5715,Z1759,Z1759⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7250 u28 28),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3649,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z779 u32 32),(R (R Z4840 u76 76) u107 107),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1816 u107 107),Z5762,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2541 121),(R Z7288 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z194,Z3854,Z194,Z194⟩,⟨Z1030,Z5004,Z1030,Z1030⟩,⟨Z1945,Z6780,Z1945,Z1945⟩,⟨Z2758,(R Z7578 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u71 Z366 71),(R Z4150 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1203 u32 32),(R (R Z5160 u84 84) u107 107),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2100 57),(R Z6891 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3020 57),(R Z7754 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u93 Z631 93),Z4582,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z5469,(R (R u96 (R Z1655 u94 94) 96) u128 128),(R (R u96 (R Z1655 u94 94) 96) u128 128)⟩,⟨Z2310,Z7071,Z2310,Z2310⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3694,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z868,(R (R Z4868 u76 76) u107 107),Z868,Z868⟩,⟨Z1833,(R Z5807 u107 107),Z1833,Z1833⟩,⟨Z2596,Z7412,Z2596,Z2596⟩⟩,⟨⟨Z288,Z3879,Z288,Z288⟩,⟨Z1084,Z5031,Z1084,Z1084⟩,⟨Z1969,Z6807,Z1969,Z1969⟩,⟨(R u126 Z2803 126),Z7613,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R Z436 u89 89),Z4212,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z5216,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨Z2167,Z6911,Z2167,Z2167⟩,⟨(R (R Z3097 u28 28) u64 64),Z7799,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨Z669,Z4643,Z669,Z669⟩,⟨(R u65 Z1704 65),Z5653,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2348,(R Z7156 u116 116),Z2348,Z2348⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z919,(R Z4906 u84 84),Z919,Z919⟩,⟨Z1862,(R Z6409 u28 28),Z1862,Z1862⟩,⟨Z2655,Z7464,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z317 7),(R Z3990 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1115,(R Z5069 u84 84),Z1115,Z1115⟩,⟨(R u7 Z1996 7),(R Z6840 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2852 120),Z7667,(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨Z500,Z4338,Z500,Z500⟩,⟨(R Z1390 u89 89),(R Z5268 u107 107),(R Z1390 u89 89),(R Z1390 u89 89)⟩,⟨Z2210,Z6956,Z2210,Z2210⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7828 u116 116),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4742 u76 76) u107 107),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1741,Z5685,Z1741,Z1741⟩,⟨(R u126 Z2394 126),(R Z7200 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3789,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z968 u84 84),Z4932,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1911,(R Z6746 u116 116),Z1911,Z1911⟩,⟨Z2680,(R Z7520 u116 116),Z2680,Z2680⟩⟩,⟨⟨Z334,Z4082,Z334,Z334⟩,⟨(R u7 Z1146 7),(R Z5136 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2053 u56 56),(R Z6867 u116 116),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2935 57),(R Z7716 u116 116),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z551,Z4531,Z551,Z551⟩,⟨(R u63 Z1571 63),Z5299,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u48 Z2255 48),Z7011,(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3357⟩,⟨⟨(R u71 Z733 71),(R Z4773 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1763,(R Z5723 u107 107),Z1763,Z1763⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z7255 u28 28) u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,(R Z4847 u76 76),Z811,Z811⟩,⟨Z1820,Z5774,Z1820,Z1820⟩,⟨(R u121 Z2548 121),Z7300,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3861,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u93 Z1051 93),Z5010,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1950,Z6786,Z1950,Z1950⟩,⟨(R Z2767 u125 125),(R Z7589 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4158 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z5167 u84 84),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u121 Z2119 121),Z6895,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7761 u28 28) u116 116),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4602 u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u1 Z1663 1),(R Z5476 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2320 u61 61),(R Z7080 u116 116),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z888 u26 26),(R (R Z4874 u76 76) u107 107),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1837,Z5824,Z1837,Z1837⟩,⟨(R (R Z2610 u116 116) u122 122),Z7419,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z294,Z3883,Z294,Z294⟩,⟨Z1093,Z5043,Z1093,Z1093⟩,⟨Z1974,Z6813,Z1974,Z1974⟩,⟨(R u126 (R u120 Z2812 120) 126),Z7623,(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R Z461 u26 26),Z4232,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1358,(R Z5249 u107 107),Z1358,Z1358⟩,⟨Z2175,(R Z6915 u116 116),Z2175,Z2175⟩,⟨(R (R Z3120 u122 122) u128 128),Z7808,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z677,Z4695,Z677,Z677⟩,⟨Z1720,(R Z5663 u107 107),Z1720,Z1720⟩,⟨(R u62 Z2358 62),(R Z7168 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3760,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z928,(R (R Z4912 u84 84) u107 107),Z928,Z928⟩,⟨(R Z1868 u116 116),Z6720,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2659,Z7483,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4014 u76 76) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1124 u94 94),(R (R Z5093 u84 84) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2012 71),(R Z6844 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u120 Z2858 120),(R Z7683 u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨Z515,Z4362,Z515,Z515⟩,⟨(R u90 Z1424 90),Z5273,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u48 Z2243 48),Z6967,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3321,(R Z7838 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4753 u76 76) u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1749,Z5698,Z1749,Z1749⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z7213 u116 116),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3528⟩⟩,⟨⟨⟨Z160,Z3803,Z160,Z160⟩,⟨Z974,Z4955,Z974,Z974⟩,⟨Z1921,Z6751,Z1921,Z1921⟩,⟨(R Z2689 u56 56),Z7541,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u7 Z338 7),Z4102,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1161 71),(R Z5142 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2069,(R Z6876 u116 116),Z2069,Z2069⟩,⟨(R u57 Z2945 57),(R (R Z7739 u28 28) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z559,Z4539,Z559,Z559⟩,⟨(R u96 (R u93 Z1581 93) 96),Z5308,(R u96 (R u93 Z1581 93) 96),(R u96 (R u93 Z1581 93) 96)⟩,⟨(R u48 Z2259 48),(R Z7020 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3375⟩,⟨⟨(R u71 Z742 71),(R Z4778 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1773,Z5730,Z1773,Z1773⟩,⟨(R u48 Z2472 48),Z7267,(R u48 Z2472 48),(R u48 Z2472 48)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),(R Z4854 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1824,Z5784,Z1824,Z1824⟩,⟨Z2560,Z7373,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3866,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1064 93),Z5017,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1956,Z6793,Z1956,Z1956⟩,⟨Z2772,(R Z7593 u28 28),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z392 1),(R Z4170 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z5179 u84 84),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨Z2136,(R Z6899 u116 116),Z2136,Z2136⟩,⟨(R u121 Z3046 121),(R (R Z7766 u28 28) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z653,(R Z4613 u107 107),Z653,Z653⟩,⟨(R u65 Z1689 65),Z5483,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2330,(R Z7126 u116 116),Z2330,Z2330⟩,Z3441⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z899 90),(R Z4881 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1846,Z5833,Z1846,Z1846⟩,⟨Z2619,(R Z7446 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z304 7),Z3899,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1102,(R Z5058 u84 84),Z1102,Z1102⟩,⟨(R u7 Z1981 7),Z6817,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z2818 126),(R Z7628 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u90 Z476 90),Z4245,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1373,Z5254,Z1373,Z1373⟩,⟨(R Z2185 u122 122),Z6928,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u62 Z3192 62),Z7814,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z682,Z4714,Z682,Z682⟩,⟨Z1729,Z5668,Z1729,Z1729⟩,⟨(R u62 Z2365 62),Z7184,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3775,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z941,(R Z4917 u84 84),Z941,Z941⟩,⟨Z1874,Z6735,Z1874,Z1874⟩,⟨(R Z2663 u116 116),Z7494,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4041 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1129,(R Z5098 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z6852,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u120 Z2908 120),(R (R Z7695 u28 28) u116 116),(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4478 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R Z5280 u107 107),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R u48 Z2247 48),Z6988,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3333,(R Z7851 u116 116),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1754,Z5709,Z1754,Z1754⟩,⟨(R u63 (R u48 Z2411 48) 63),Z7224,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3545⟩⟩,⟨⟨⟨Z164,Z3818,Z164,Z164⟩,⟨Z982,Z4991,Z982,Z982⟩,⟨Z1925,Z6757,Z1925,Z1925⟩,⟨Z2735,Z7553,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z342 7),(R Z4123 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1169 71),(R (R Z5148 u84 84) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,(R Z6881 u116 116),Z2083,Z2083⟩,⟨(R u121 Z2956 121),(R Z7743 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4554 u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u93 Z1590 93),Z5452,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2282,(R Z7032 u116 116),Z2282,Z2282⟩,Z3382⟩,⟨⟨(R u71 Z749 71),(R Z4802 u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1789,Z5743,Z1789,Z1789⟩,⟨(R (R u48 Z2479 48) u64 64),Z7274,(R (R u48 Z2479 48) u64 64),(R (R u48 Z2479 48) u64 64)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3644,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u48 Z765 48),(R Z4811 u76 76),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R Z1813 u107 107),(R Z5756 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u57 Z2518 57),Z7283,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z190 u84 84),Z3833,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z994 u28 28),Z5000,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1936,Z6764,Z1936,Z1936⟩,⟨Z2749,Z7563,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z363 71),(R Z4145 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1177,(R Z5155 u84 84),Z1177,Z1177⟩,⟨(R u57 Z2095 57),Z6888,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7751 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z625 u29 29),Z4573,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u96 Z1649 96),Z5462,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z7051 u116 116),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3689,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R Z4863 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1830,(R Z5802 u107 107),Z1830,Z1830⟩,⟨Z2584,Z7400,Z2584,Z2584⟩⟩,⟨⟨Z269,Z3876,Z269,Z269⟩,⟨Z1079,(R Z5025 u107 107),Z1079,Z1079⟩,⟨Z1965,Z6803,Z1965,Z1965⟩,⟨(R u62 Z2790 62),Z7607,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4209,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),Z5211,(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨Z2161,(R Z6907 u28 28),Z2161,Z2161⟩,⟨(R Z3092 u64 64),(R Z7780 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z663,Z4631,Z663,Z663⟩,⟨(R u65 Z1700 65),Z5497,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2345 u125 125),(R Z7150 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z913 u84 84),(R Z4896 u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1855,Z6041,Z1855,Z1855⟩,⟨Z2637,Z7454,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z3977 u76 76) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1109,(R Z5065 u84 84),Z1109,Z1109⟩,⟨(R u7 Z1992 7),Z6835,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2842 63),(R Z7647 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z493,Z4331,Z493,Z493⟩,⟨Z1387,Z5263,Z1387,Z1387⟩,⟨Z2196,Z6946,Z2196,Z2196⟩,⟨(R u63 Z3231 63),Z7824,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z691,(R Z4739 u76 76),Z691,Z691⟩,⟨Z1736,(R Z5676 u107 107),Z1736,Z1736⟩,⟨(R u126 Z2384 126),Z7196,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3515⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3783,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z964 u84 84),(R Z4928 u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1897,Z6743,Z1897,Z1897⟩,⟨Z2674,(R Z7512 u28 28),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z331 71),(R Z4051 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),(R Z5132 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u48 Z2032 48),Z6864,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R u120 Z2928 120) u128 128),Z7712,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨Z547,Z4498,Z547,Z547⟩,⟨(R u62 Z1520 62),Z5288,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2252,(R Z6998 u28 28),Z2252,Z2252⟩,Z3352⟩,⟨⟨(R u7 Z722 7),(R (R Z4766 u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1760,(R Z5717 u107 107),Z1760,Z1760⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z7252 u28 28),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3651,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z787 96),(R Z4843 u76 76),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R Z1817 u107 107),Z5763,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2542 121),(R Z7290 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3858,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1044 u29 29),Z5006,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1946,Z6782,Z1946,Z1946⟩,⟨Z2761,Z7581,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z367 71),(R Z4151 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1205 u56 56),(R (R Z5161 u84 84) u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u57 Z2102 57),Z6892,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3021 57),(R Z7756 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z632,Z4583,Z632,Z632⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z5471,(R (R u96 (R Z1656 u94 94) 96) u128 128),(R (R u96 (R Z1656 u94 94) 96) u128 128)⟩,⟨(R Z2316 u61 61),Z7075,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3696,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z877,(R (R Z4870 u76 76) u107 107),Z877,Z877⟩,⟨Z1834,(R Z5809 u107 107),Z1834,Z1834⟩,⟨Z2605,(R Z7413 u28 28),Z2605,Z2605⟩⟩,⟨⟨Z289,Z3880,Z289,Z289⟩,⟨Z1088,Z5032,Z1088,Z1088⟩,⟨Z1971,(R Z6808 u28 28),Z1971,Z1971⟩,⟨(R u126 Z2806 126),Z7614,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z440,Z4215,Z440,Z440⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5220,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2169,Z6912,Z2169,Z2169⟩,⟨Z3107,Z7800,Z3107,Z3107⟩⟩,⟨⟨Z674,Z4675,Z674,Z674⟩,⟨Z1712,Z5657,Z1712,Z1712⟩,⟨(R u62 (R u48 Z2351 48) 62),Z7158,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z922,(R Z4909 u84 84),Z922,Z922⟩,⟨(R Z1865 u116 116),Z6713,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2656,(R Z7466 u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z318 71),(R Z4002 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1118,(R Z5071 u84 84),Z1118,Z1118⟩,⟨(R u7 Z1997 7),(R Z6841 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2854 120),Z7668,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨Z503,Z4347,Z503,Z503⟩,⟨(R Z1391 u89 89),Z5269,(R Z1391 u89 89),(R Z1391 u89 89)⟩,⟨Z2212,Z6960,Z2212,Z2212⟩,⟨Z3317,(R Z7830 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R Z701 u94 94),(R Z4745 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1743,Z5693,Z1743,Z1743⟩,⟨(R Z2396 u112 112),Z7202,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3799,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z969,Z4933,Z969,Z969⟩,⟨Z1914,Z6748,Z1914,Z1914⟩,⟨Z2681,(R Z7522 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u7 Z335 7),Z4090,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),(R Z5138 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2059 120),Z6870,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2939 57),Z7727,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z553,Z4532,Z553,Z553⟩,⟨(R u63 Z1572 63),Z5301,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2256,Z7012,Z2256,Z2256⟩,Z3359⟩,⟨⟨(R u71 Z736 71),(R Z4774 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1764,Z5726,Z1764,Z1764⟩,⟨(R u48 Z2459 48),(R Z7256 u28 28),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z4849 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1821,Z5775,Z1821,Z1821⟩,⟨(R u121 Z2550 121),Z7303,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3862,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1054 93),Z5013,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1951,Z6789,Z1951,Z1951⟩,⟨(R Z2769 u125 125),(R Z7590 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z386,(R Z4165 u84 84),Z386,Z386⟩,⟨(R u120 Z1212 120),(R Z5168 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2126 121),Z6896,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7762 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4603 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u1 Z1666 1),(R Z5477 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2321 u61 61),Z7096,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3430⟩⟩,⟨⟨⟨Z35,Z3712,Z35,Z35⟩,⟨(R Z890 u26 26),(R Z4877 u76 76),(R Z890 u26 26),(R Z890 u26 26)⟩,⟨Z1838,Z5826,Z1838,Z1838⟩,⟨(R Z2611 u122 122),(R Z7421 u116 116),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z295,Z3884,Z295,Z295⟩,⟨Z1098,Z5045,Z1098,Z1098⟩,⟨Z1975,Z6814,Z1975,Z1975⟩,⟨(R u126 (R u120 Z2813 120) 126),Z7624,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z462,Z4235,Z462,Z462⟩,⟨(R Z1363 u28 28),Z5250,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2177,Z6924,Z2177,Z2177⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7810 u116 116),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z678,Z4703,Z678,Z678⟩,⟨Z1723,Z5664,Z1723,Z1723⟩,⟨(R u62 (R u48 Z2360 48) 62),(R Z7170 u116 116),(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z935,(R Z4913 u84 84),Z935,Z935⟩,⟨(R Z1869 u116 116),(R Z6721 u28 28),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2660 u116 116),(R Z7484 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4018 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1126 u94 94),(R Z5094 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2013 71),(R Z6845 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2863,(R Z7688 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z518,Z4363,Z518,Z518⟩,⟨(R u96 Z1427 96),Z5275,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2244,(R Z6969 u116 116),Z2244,Z2244⟩,⟨Z3322,(R Z7844 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z705,(R (R Z4756 u76 76) u84 84),Z705,Z705⟩,⟨Z1750,Z5700,Z1750,Z1750⟩,⟨(R u48 Z2406 48),(R Z7217 u28 28),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3531⟩⟩,⟨⟨⟨Z161,Z3806,Z161,Z161⟩,⟨Z976,Z4958,Z976,Z976⟩,⟨Z1922,Z6753,Z1922,Z1922⟩,⟨Z2690,Z7547,Z2690,Z2690⟩⟩,⟨⟨(R u7 Z339 7),Z4103,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1163 71),(R Z5143 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2072 120),Z6878,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2947 57),(R Z7740 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z561,Z4540,Z561,Z561⟩,⟨(R u96 (R u93 Z1582 93) 96),Z5444,(R u96 (R u93 Z1582 93) 96),(R u96 (R u93 Z1582 93) 96)⟩,⟨(R u48 Z2260 48),Z7023,(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3376⟩,⟨⟨(R u71 Z745 71),(R Z4779 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1782,Z5738,Z1782,Z1782⟩,⟨(R (R u48 Z2475 48) u64 64),Z7269,(R (R u48 Z2475 48) u64 64),(R (R u48 Z2475 48) u64 64)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3674,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),(R Z4855 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1825,(R Z5790 u107 107),Z1825,Z1825⟩,⟨Z2576,Z7378,Z2576,Z2576⟩⟩,⟨⟨Z247,Z3868,Z247,Z247⟩,⟨(R u93 Z1067 93),Z5019,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1957,Z6795,Z1957,Z1957⟩,⟨(R u62 Z2777 62),(R Z7594 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4171 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z5181 u84 84),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨Z2145,Z6900,Z2145,Z2145⟩,⟨(R u121 Z3048 121),(R (R Z7768 u28 28) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z654,(R Z4614 u107 107),Z654,Z654⟩,⟨(R u65 Z1692 65),Z5484,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2332,(R Z7133 u28 28),Z2332,Z2332⟩,Z3443⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z907 90),(R Z4889 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1848,Z5855,Z1848,Z1848⟩,⟨Z2620,(R Z7449 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z305 7),(R Z3903 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1103,(R Z5061 u84 84),Z1103,Z1103⟩,⟨(R u7 Z1984 7),(R Z6819 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2825,(R Z7630 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u90 Z483 90),Z4246,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1375,Z5258,Z1375,Z1375⟩,⟨(R Z2186 u122 122),Z6933,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u62 Z3193 62),(R Z7817 u116 116),(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z683,Z4715,Z683,Z683⟩,⟨Z1731,Z5670,Z1731,Z1731⟩,⟨(R u62 Z2367 62),Z7189,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3505⟩⟩,⟨⟨⟨Z88,Z3776,Z88,Z88⟩,⟨Z942,(R Z4919 u84 84),Z942,Z942⟩,⟨Z1876,Z6737,Z1876,Z1876⟩,⟨(R Z2664 u116 116),Z7496,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4042 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1132 7),(R Z5100 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z6856,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 Z2914 120),Z7698,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4482,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z5281 u107 107),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R u48 Z2248 48),(R Z6990 u116 116),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3337,(R Z7852 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4760 u76 76) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1755,Z5711,Z1755,Z1755⟩,⟨(R u63 Z2413 63),Z7244,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3546⟩⟩,⟨⟨⟨Z165,Z3823,Z165,Z165⟩,⟨Z983,Z4992,Z983,Z983⟩,⟨Z1927,Z6759,Z1927,Z1927⟩,⟨(R Z2740 u61 61),Z7557,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4130 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1171 71),(R Z5149 u84 84),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),Z6884,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2961 121),(R Z7745 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z599,(R Z4556 u107 107),Z599,Z599⟩,⟨(R u93 Z1591 93),Z5454,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2289 u107 107) u112 112),Z7042,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,Z3384⟩,⟨⟨(R u71 Z751 71),(R Z4803 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1790,Z5745,Z1790,Z1790⟩,⟨(R (R u48 Z2480 48) u64 64),Z7275,(R (R u48 Z2480 48) u64 64),(R (R u48 Z2480 48) u64 64)⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3645,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u48 Z771 48),(R Z4838 u76 76),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1814,(R Z5757 u107 107),Z1814,Z1814⟩,⟨(R u121 Z2535 121),(R Z7285 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3837,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1023,Z5002,Z1023,Z1023⟩,⟨Z1937,Z6775,Z1937,Z1937⟩,⟨Z2755,(R Z7564 u116 116),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z364 71),(R Z4146 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1182,(R (R Z5157 u84 84) u107 107),Z1182,Z1182⟩,⟨(R u57 Z2097 57),Z6889,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3018,(R (R Z7752 u28 28) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z626,Z4574,Z626,Z626⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5467,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R (R Z2294 u76 76) u112 112),Z7053,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z859 u89 89),(R Z4864 u76 76),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1831,(R Z5803 u107 107),Z1831,Z1831⟩,⟨Z2585,Z7407,Z2585,Z2585⟩⟩,⟨⟨Z270,Z3877,Z270,Z270⟩,⟨Z1081,(R Z5027 u107 107),Z1081,Z1081⟩,⟨Z1966,(R Z6804 u116 116),Z1966,Z1966⟩,⟨(R u62 Z2792 62),Z7608,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z428 65),Z4210,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5212,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨Z2162,Z6909,Z2162,Z2162⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7792 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z664,Z4634,Z664,Z664⟩,⟨(R u65 Z1701 65),Z5501,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2346 u125 125),Z7153,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3738,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,(R Z4899 u76 76),Z917,Z917⟩,⟨Z1857,Z6089,Z1857,Z1857⟩,⟨Z2651,Z7461,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z3978 u76 76) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1112,(R Z5067 u84 84),Z1112,Z1112⟩,⟨(R u7 Z1993 7),(R Z6837 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z2843 63),(R (R Z7650 u28 28) u116 116),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z496,(R Z4334 u107 107),Z496,Z496⟩,⟨(R Z1388 u89 89),Z5264,(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2198,Z6953,Z2198,Z2198⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7825 u116 116),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z693,(R Z4740 u76 76),Z693,Z693⟩,⟨Z1738,(R Z5678 u107 107),Z1738,Z1738⟩,⟨(R u126 Z2391 126),Z7198,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3517⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3784,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z966 u84 84),Z4929,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1899,Z6744,Z1899,Z1899⟩,⟨Z2675,Z7515,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z332 71),Z4062,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R Z5133 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u48 Z2041 48),Z6865,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z7713,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨Z548,Z4506,Z548,Z548⟩,⟨(R (R (R Z1521 u26 26) u29 29) u32 32),Z5290,(R (R (R Z1521 u26 26) u29 29) u32 32),(R (R (R Z1521 u26 26) u29 29) u32 32)⟩,⟨(R u48 Z2253 48),(R (R Z6999 u28 28) u116 116),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3353⟩,⟨⟨(R u7 Z723 7),(R Z4769 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1761,(R Z5719 u107 107),Z1761,Z1761⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z7253 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3656,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u96 Z798 96),(R Z4844 u76 76),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨Z1818,Z5764,Z1818,Z1818⟩,⟨(R u121 Z2544 121),Z7294,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3859,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,Z5007,Z1046,Z1046⟩,⟨Z1948,(R Z6783 u28 28),Z1948,Z1948⟩,⟨Z2764,(R Z7586 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4154 u84 84) u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z5163 u84 84) u107 107),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u121 Z2115 121),Z6893,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),(R (R Z7757 u28 28) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u93 Z635 93),Z4584,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R Z5473 u107 107),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R Z2318 u61 61),Z7078,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z880,(R (R Z4871 u76 76) u107 107),Z880,Z880⟩,⟨Z1835,(R Z5812 u107 107),Z1835,Z1835⟩,⟨(R (R Z2607 u116 116) u122 122),Z7414,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨Z291,Z3881,Z291,Z291⟩,⟨Z1090,Z5034,Z1090,Z1090⟩,⟨Z1972,Z6810,Z1972,Z1972⟩,⟨(R u126 Z2807 126),Z7615,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z444,Z4221,Z444,Z444⟩,⟨Z1341,Z5247,Z1341,Z1341⟩,⟨Z2171,Z6913,Z2171,Z2171⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7801 u116 116),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z675,Z4679,Z675,Z675⟩,⟨Z1714,Z5658,Z1714,Z1714⟩,⟨(R u62 Z2354 62),Z7163,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z924,(R Z4910 u84 84),Z924,Z924⟩,⟨Z1866,Z6714,Z1866,Z1866⟩,⟨Z2657,Z7469,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z319 71),(R Z4006 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1121,(R Z5090 u84 84),Z1121,Z1121⟩,⟨(R u71 Z2007 71),(R Z6842 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u120 Z2855 120),(R Z7671 u116 116),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨Z512,Z4350,Z512,Z512⟩,⟨(R Z1393 u89 89),Z5271,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2214,(R Z6961 u28 28),Z2214,Z2214⟩,⟨Z3318,Z7831,Z3318,Z3318⟩⟩,⟨⟨(R Z702 u94 94),(R Z4749 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1744,Z5694,Z1744,Z1744⟩,⟨Z2401,Z7211,Z2401,Z2401⟩,Z3525⟩⟩,⟨⟨⟨Z141,Z3800,Z141,Z141⟩,⟨Z971,Z4935,Z971,Z971⟩,⟨Z1919,Z6749,Z1919,Z1919⟩,⟨Z2682,(R (R Z7529 u28 28) u116 116),Z2682,Z2682⟩⟩,⟨⟨(R u7 Z336 7),Z4097,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),(R (R Z5139 u84 84) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u120 Z2062 120),Z6874,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2940 57),(R Z7728 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z555,Z4535,Z555,Z555⟩,⟨(R (R Z1574 u29 29) u32 32),Z5303,(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2257,Z7017,Z2257,Z2257⟩,Z3372⟩,⟨⟨(R u71 Z739 71),(R (R Z4775 u76 76) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1765,Z5727,Z1765,Z1765⟩,⟨(R u48 Z2461 48),Z7265,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R (R Z4850 u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,Z5777,Z1822,Z1822⟩,⟨(R u121 Z2551 121),(R Z7322 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3863,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1058 93),Z5015,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1954,Z6790,Z1954,Z1954⟩,⟨(R Z2770 u125 125),(R Z7591 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z387,(R Z4166 u84 84),Z387,Z387⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z5170 u84 84),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u121 Z2128 121),Z6897,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3033 57),(R Z7763 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z647,(R Z4604 u107 107),Z647,Z647⟩,⟨(R u1 Z1668 1),(R Z5479 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2323,(R Z7097 u28 28),Z2323,Z2323⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3713,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z895 90),(R Z4878 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1844,Z5828,Z1844,Z1844⟩,⟨(R (R Z2612 u116 116) u122 122),Z7437,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨Z296,Z3885,Z296,Z296⟩,⟨Z1100,Z5049,Z1100,Z1100⟩,⟨Z1976,Z6815,Z1976,Z1976⟩,⟨(R u126 Z2815 126),(R Z7625 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u90 Z472 90),Z4239,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R Z1364 u28 28),Z5252,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2180,Z6925,Z2180,Z2180⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7812,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z679,Z4704,Z679,Z679⟩,⟨Z1724,Z5666,Z1724,Z1724⟩,⟨(R u62 (R u48 Z2362 48) 62),Z7173,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z938,(R Z4915 u84 84),Z938,Z938⟩,⟨(R Z1870 u116 116),Z6727,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R Z2661 u116 116),Z7490,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4030 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1127 u94 94),(R Z5096 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2016 71),(R (R Z6846 u28 28) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2877 u127 127),(R Z7690 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z519,Z4470,Z519,Z519⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5277 u107 107),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨Z2245,Z6978,Z2245,Z2245⟩,⟨Z3326,(R Z7846 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4757 u76 76) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1752,Z5703,Z1752,Z1752⟩,⟨(R u63 (R u48 Z2407 48) 63),Z7220,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3533⟩⟩,⟨⟨⟨Z162,Z3808,Z162,Z162⟩,⟨Z977,Z4960,Z977,Z977⟩,⟨Z1923,(R Z6754 u28 28),Z1923,Z1923⟩,⟨(R Z2691 u56 56),Z7548,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 Z340 7),Z4114,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1165 71),(R Z5144 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u120 Z2075 120),(R Z6879 u116 116),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z7741 u28 28),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z564,Z4546,Z564,Z564⟩,⟨(R u96 Z1584 96),Z5448,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u48 Z2261 48),Z7024,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3378⟩,⟨⟨(R u71 Z746 71),(R Z4780 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1787,Z5739,Z1787,Z1787⟩,⟨(R (R u48 Z2477 48) u64 64),(R Z7270 u116 116),(R (R u48 Z2477 48) u64 64),(R (R u48 Z2477 48) u64 64)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R Z4857 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1826,(R Z5791 u107 107),Z1826,Z1826⟩,⟨Z2579,(R Z7381 u116 116),Z2579,Z2579⟩⟩,⟨⟨Z263,Z3873,Z263,Z263⟩,⟨Z1072,(R Z5021 u107 107),Z1072,Z1072⟩,⟨Z1960,(R Z6796 u28 28),Z1960,Z1960⟩,⟨(R u62 Z2780 62),(R (R Z7595 u28 28) u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4182 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1250 57),(R Z5183 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2151,Z6902,Z2151,Z2151⟩,⟨(R u121 Z3059 121),Z7772,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z655,(R Z4615 u107 107),Z655,Z655⟩,⟨(R u65 Z1694 65),Z5486,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2336,(R Z7134 u28 28),Z2336,Z2336⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3722,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z908 90),(R Z4890 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1849,Z5858,Z1849,Z1849⟩,⟨Z2623,(R Z7450 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u7 Z306 7),Z3955,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1105,(R Z5062 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1986 7),Z6828,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 Z2836 63),Z7631,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u90 Z485 90),Z4247,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1376,(R Z5259 u107 107),Z1376,Z1376⟩,⟨(R Z2187 u122 122),Z6938,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7819,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z685,Z4716,Z685,Z685⟩,⟨Z1732,(R Z5672 u107 107),Z1732,Z1732⟩,⟨(R u62 Z2368 62),Z7191,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3506⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3778,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z943,Z4922,Z943,Z943⟩,⟨Z1879,(R Z6738 u28 28),Z1879,Z1879⟩,⟨Z2668,Z7498,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z328 71),(R Z4043 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1135 7),(R Z5127 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z6858,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 Z2920 120),Z7707,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4490,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5283 u107 107),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u48 Z2249 48),(R Z6993 u28 28),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3339⟩,⟨⟨(R u7 Z716 7),(R (R Z4762 u76 76) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1757,Z5712,Z1757,Z1757⟩,⟨(R u63 Z2415 63),Z7245,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3547⟩⟩,⟨⟨⟨Z166,Z3824,Z166,Z166⟩,⟨Z986,Z4994,Z986,Z986⟩,⟨Z1928,Z6760,Z1928,Z1928⟩,⟨(R Z2741 u61 61),(R Z7559 u116 116),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4131 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R Z5151 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),Z6885,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R Z7746 u28 28) u116 116),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩⟩,⟨⟨Z603,Z4558,Z603,Z603⟩,⟨(R u96 Z1637 96),Z5456,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z7043 u28 28),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3385⟩,⟨⟨Z754,(R (R Z4804 u76 76) u107 107),Z754,Z754⟩,⟨Z1791,Z5748,Z1791,Z1791⟩,⟨Z2507,(R Z7276 u116 116),Z2507,Z2507⟩,Z3635⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36284 ok36284)
