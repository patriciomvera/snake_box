import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s37072 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424615) (lf 828753600296828940) (lf 90117)) (node (lf 15235063971) (lf 981868287690637336) (lf 936838888755429412) (lf 15235063971)) (node (lf 120410416455883) (lf 1035951066443415604) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203773485263) (lf 9371972926716181774420) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1269899) (lf 83567178874891) (lf 7674584206371291693076) (lf 1269899)) (node (lf 1351106279510409228) (lf 8855392002071987912728) (lf 108863999950918) (lf 1351106279510409228)) (node (lf 132506252353741) (lf 8634058111277509328950) (lf 132506252353741) (lf 132506252353741)) (node (lf 206716307161204) (lf 9371999957110039068772) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 12013707411) (lf 1116992771199516679) (lf 7231871356900223533078) (lf 12013707411)) (node (lf 105015642841255) (lf 136347495432236) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410617757850) (lf 1144050653250650170) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162395) (lf 738672804676943880) (lf 3162395) (lf 3162395))) (node (node (lf 10404369013426501148682) (lf 1026937269984591883) (lf 7305766421785276301338) (lf 10404369013426501148682)) (node (lf 15235375299) (lf 1116992771199516724) (lf 15235375299) (lf 15235375299)) (node (lf 16040911047) (lf 131948912230472) (lf 16040911047) (lf 16040911047)) (node (lf 3547567) (lf 12348801032) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597573) (lf 3482023) (lf 7674638245168773726220) (lf 1597573)) (node (lf 15369281699) (lf 1080947480969248792) (lf 7305793449980110340134) (lf 15369281699)) (node (lf 42336231399437) (lf 1144042956669141044) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317723467824) (lf 1144034160575987798) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 385055) (lf 4832198663) (lf 7453277320681902964756) (lf 385055)) (node (lf 11745452199) (lf 8855446045267516456984) (lf 11745452199) (lf 11745452199)) (node (lf 14698586323) (lf 8855491097756464660534) (lf 14698586323) (lf 14698586323)) (node (lf 140204243271870) (lf 747674511809495052) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10182981059645284720644) (lf 136347495383047) (lf 855785094336987158) (lf 10182981059645284720644)) (node (lf 34638576050203) (lf 1008918473160097836) (lf 34638576050203) (lf 34638576050203)) (node (lf 105785658223678075989245982) (lf 1035944469373550656) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3211559) (lf 936833390257324040) (lf 3211559) (lf 3211559))) (node (node (lf 1302559) (lf 131948912230411) (lf 6494001599448057430048) (lf 1302559)) (node (lf 97926681115941660810297348) (lf 128649974513716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16712081639) (lf 1080989262411497544) (lf 16712081639) (lf 16712081639)) (node (lf 3195211) (lf 114355518177288) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483134469) (lf 3506553) (lf 891789698342109196) (lf 2483134469)) (node (lf 127005875298467) (lf 954846689523875864) (lf 1071957877793341482) (lf 127005875298467)) (node (lf 5436465227) (lf 1026920777310011446) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 1144050653250650198) (lf 2023651) (lf 2023651))) (node (node (lf 1695903) (lf 4295393291) (lf 7674737328758622568468) (lf 1695903)) (node (lf 16174686383) (lf 112155286732844) (lf 16174686383) (lf 16174686383)) (node (lf 117112082825364) (lf 125351037042746) (lf 117112082825364) (lf 117112082825364)) (node (lf 3547567) (lf 936856482484977732) (lf 3547567) (lf 3547567))) (node (node (lf 84023517438318590189256710) (lf 131950455947328) (lf 891795195900248086) (lf 84023517438318590189256710)) (node (lf 34638576148527) (lf 126450683002924) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504023779) (lf 1117015860944044096) (lf 15504023779) (lf 15504023779)) (node (lf 3211569) (lf 855774093314916360) (lf 3211569) (lf 3211569))) (node (node (lf 12819095703) (lf 1035951068658057312) (lf 891813892027105312) (lf 12819095703)) (node (lf 56629748359235) (lf 112155958018100) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407411765419) (lf 9371900864724097204300) (lf 131407411765419) (lf 131407411765419)) (node (lf 3391829) (lf 5903633720499123699724) (lf 3391829) (lf 3391829)))) (node (node (node (lf 581639) (lf 3506559) (lf 7305604288900155785236) (lf 581639)) (node (lf 58827831894059) (lf 918817891968155672) (lf 7674737344151785357360) (lf 58827831894059)) (node (lf 1712209) (lf 8486457137089800208438) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 8486529217773582450784) (lf 8523800679) (lf 8523800679))) (node (node (lf 14026940557) (lf 128649974415371) (lf 828750302432985110) (lf 14026940557)) (node (lf 11363716796102272647188) (lf 4295442476) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 16644833492) (lf 1026940568519524410) (lf 16644833492) (lf 16644833492)) (node (lf 3244303) (lf 76972122275848) (lf 3244303) (lf 3244303))) (node (node (lf 18143619751945) (lf 136348770959432) (lf 6494019610548032061466) (lf 18143619751945)) (node (lf 1441187619047604256) (lf 1117018059967332396) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369543845) (lf 1035940071326974024) (lf 15369543845) (lf 15369543845)) (node (lf 3440955) (lf 891806189405683720) (lf 3440955) (lf 3440955))) (node (node (lf 15100813465) (lf 1144039659006836836) (lf 7305658340891777351716) (lf 15100813465)) (node (lf 44535120453641) (lf 1144030862041055284) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030076833839) (lf 1035944469373567060) (lf 61030076833839) (lf 61030076833839)) (node (lf 3318163) (lf 693631314737446924) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548871) (lf 3441003) (lf 7453232280287582666764) (lf 548871)) (node (lf 12013887651) (lf 1080947480969183256) (lf 828759099599880230) (lf 12013887651)) (node (lf 129207314784459) (lf 1144037459110920244) (lf 129207314784459) (lf 129207314784459)) (node (lf 9372026984762366017742) (lf 9371981933915436531796) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 9887652990688889487364) (lf 981868290710913048) (lf 7231871355800711905300) (lf 9887652990688889487364)) (node (lf 4228259887) (lf 1026904284635775000) (lf 114361558089808) (lf 4228259887)) (node (lf 1080987069898670284) (lf 8412724203990356328502) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3113076) (lf 9150639029324633423974) (lf 3113076) (lf 3113076))) (node (node (lf 14161207443) (lf 4295442443) (lf 8781397859094644441110) (lf 14161207443)) (node (lf 135802505322647) (lf 5771952172) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701915) (lf 119852807815232) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293467) (lf 101165136265224) (lf 3293467) (lf 3293467))) (node (node (lf 981871590588432522) (lf 1117009263874179079) (lf 7674737332057157451802) (lf 981871590588432522)) (node (lf 46734143692867) (lf 119852807700532) (lf 46734143692867) (lf 46734143692867)) (node (lf 15503777959) (lf 1026940568519524424) (lf 15503777959) (lf 15503777959)) (node (lf 3162439) (lf 909831583300042760) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204363) (lf 3391859) (lf 891813890684928012) (lf 1204363)) (node (lf 30239724199971) (lf 819738699360550936) (lf 8781532975879558823974) (lf 30239724199971)) (node (lf 1495239061920104460) (lf 918834384642457654) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16174948529) (lf 1117015860944044118) (lf 16174948529) (lf 16174948529))) (node (node (lf 1187979) (lf 116557561364524) (lf 882806691967041556) (lf 1187979)) (node (lf 16040452263) (lf 8855464059666025971736) (lf 16040452263) (lf 16040452263)) (node (lf 14698569875) (lf 9372026953419035902006) (lf 14698569875) (lf 14698569875)) (node (lf 3219847) (lf 882787998188994582) (lf 3219847) (lf 3219847))) (node (node (lf 14295441557) (lf 139646432919563) (lf 936849887629803542) (lf 14295441557)) (node (lf 1414164371814563866) (lf 1117004865827602476) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 193520556818464) (lf 119852807929920) (lf 193520556818464) (lf 193520556818464)) (node (lf 3326247) (lf 792721498568917000) (lf 3326247) (lf 3326247))) (node (node (lf 6375612447) (lf 139646433148939) (lf 7674593220167616217120) (lf 6375612447)) (node (lf 125908377247941) (lf 112155286896692) (lf 125908377247941) (lf 125908377247941)) (node (lf 1974501) (lf 1080990361923141704) (lf 1974501) (lf 1974501)) (node (lf 3342667) (lf 6051198665889813790732) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630814725) (lf 3375485) (lf 5903633724897170210836) (lf 4630814725)) (node (lf 12416589991) (lf 1026904284635545624) (lf 891813893100847152) (lf 12416589991)) (node (lf 5302214727) (lf 1026920777310076982) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 9150593986731289870426) (lf 1859763) (lf 1859763))) (node (node (lf 1140957193) (lf 116553870114827) (lf 8781559987581718446100) (lf 1140957193)) (node (lf 3691421747) (lf 125351036878892) (lf 3691421747) (lf 3691421747)) (node (lf 65427317907527) (lf 1117004865827602490) (lf 65427317907527) (lf 65427317907527)) (node (lf 3227913) (lf 675616911396012040) (lf 3227913) (lf 3227913))) (node (node (lf 87421443301523) (lf 139646432968715) (lf 936831192174034966) (lf 87421443301523)) (node (lf 140200551833775) (lf 1008926169741606956) (lf 140200551833775) (lf 140200551833775)) (node (lf 15772475619) (lf 1080989262411497536) (lf 15772475619) (lf 15772475619)) (node (lf 3375413) (lf 765703198936973320) (lf 3375413) (lf 3375413))) (node (node (lf 53330676293663) (lf 1080987063388209163) (lf 7674701306558673305632) (lf 53330676293663)) (node (lf 56630687883331) (lf 1053954470104891444) (lf 56630687883331) (lf 56630687883331)) (node (lf 130857655943338) (lf 9150566957436944203852) (lf 130857655943338) (lf 130857655943338)) (node (lf 3539285) (lf 6493929530858903093260) (lf 3539285) (lf 3539285)))) (node (node (node (lf 40133852209157) (lf 100064618266635) (lf 6493974571253223391252) (lf 40133852209157)) (node (lf 95668988559498) (lf 1080947480969412632) (lf 891817192172601406) (lf 95668988559498)) (node (lf 62127843418185) (lf 9371900852629469298742) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986798647) (lf 9371981940512506298464) (lf 7986798647) (lf 7986798647))) (node (node (lf 936845490254913676) (lf 136348502523956) (lf 7674566193072293806102) (lf 936845490254913676)) (node (lf 34638307581975) (lf 123151745237036) (lf 34638307581975) (lf 34638307581975)) (node (lf 136354475966616) (lf 1026943867054456890) (lf 136354475966616) (lf 136354475966616)) (node (lf 3178773) (lf 747678904554258440) (lf 3178773) (lf 3178773))) (node (node (lf 10268893333) (lf 112159246434380) (lf 8781415875692177211418) (lf 10268893333)) (node (lf 5033730115) (lf 1117019159478976556) (lf 5033730115) (lf 5033730115)) (node (lf 56631493189671) (lf 116554004594760) (lf 56631493189671) (lf 56631493189671)) (node (lf 3211583) (lf 855780690384781320) (lf 3211583) (lf 3211583))) (node (node (lf 1335331) (lf 1117021359509012586) (lf 828759099465662500) (lf 1335331)) (node (lf 1477224663142154248) (lf 126450683002932) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 110621361578709332567638062) (lf 8412697198885266473044) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3440993) (lf 6493974566855176880140) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 286739) (lf 3260783) (lf 7010528436916257636364) (lf 286739)) (node (lf 29140078338083) (lf 918817891967991832) (lf 855785095410728998) (lf 29140078338083)) (node (lf 8043708269824413548682) (lf 1117018059967332404) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9372026984762097385646) (lf 9150666041026793046100) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 13758472325) (lf 1026904287253135384) (lf 8781397857995132813332) (lf 13758472325)) (node (lf 7449468971) (lf 8265123213309972791320) (lf 8781541996272953114686) (lf 7449468971)) (node (lf 1080987069898670224) (lf 8486529194683838267446) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1720444884563640382) (lf 9372063008604333998182) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1220629) (lf 116553870163979) (lf 7305676347593705472022) (lf 1220629)) (node (lf 9076653869361651925142) (lf 126450682888236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701855) (lf 128649974579264) (lf 69825498701855) (lf 69825498701855)) (node (lf 3244321) (lf 936831191234035720) (lf 3244321) (lf 3244321))) (node (node (lf 10403094669) (lf 119852807929867) (lf 1071941381092261914) (lf 10403094669)) (node (lf 46734412161093) (lf 128649974464564) (lf 46734412161093) (lf 46734412161093)) (node (lf 135805726941383) (lf 1144034160575987784) (lf 135805726941383) (lf 135805726941383)) (node (lf 3293511) (lf 909834881834975240) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597603) (lf 3539315) (lf 1071957875780075532) (lf 1597603)) (node (lf 10847144907794593103878) (lf 8412535036313332006936) (lf 8781541983078813581350) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 1026920777309962294) (lf 112713566560397) (lf 112713566560397)) (node (lf 958515) (lf 1117018059967332438) (lf 958515) (lf 958515))) (node (node (lf 1695889) (lf 123154362794028) (lf 101165002637332) (lf 1695889)) (node (lf 62126769446959) (lf 9371981900930087698456) (lf 62126769446959) (lf 62126769446959)) (node (lf 1531287650685304900) (lf 123151745286202) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3293443) (lf 101166210785318) (lf 3293443) (lf 3293443))) (node (node (lf 30238247673875) (lf 112155286831115) (lf 7674701301061115166742) (lf 30238247673875)) (node (lf 35738356244527) (lf 1026937269984591916) (lf 35738356244527) (lf 35738356244527)) (node (lf 1859683) (lf 1008926169741606976) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 891800691847462920) (lf 3260715) (lf 3260715))) (node (node (lf 4228112407) (lf 1117012563415990362) (lf 7305676353091263610912) (lf 4228112407)) (node (lf 1026937276964839618) (lf 123151745351732) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1925227) (lf 1117021358502264904) (lf 1925227) (lf 1925227)) (node (lf 3490125) (lf 828743704692031500) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074183301) (lf 3473789) (lf 6493929535256949604372) (lf 11074183301)) (node (lf 1450149) (lf 1143997876692008984) (lf 1071957878195994672) (lf 1450149)) (node (lf 7449731143) (lf 1144014369366540342) (lf 7449731143) (lf 7449731143)) (node (lf 958565) (lf 9150612001129799385178) (lf 958565) (lf 958565))) (node (node (lf 2214731785) (lf 119852807651339) (lf 7010456384819777716246) (lf 2214731785)) (node (lf 3691405347) (lf 136347495333932) (lf 3691405347) (lf 3691405347)) (node (lf 12618104422856248672326) (lf 1117009263874179130) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178765) (lf 747674506507681800) (lf 3178765) (lf 3178765))) (node (node (lf 711652314142883974) (lf 5771952135) (lf 828752501724708890) (lf 711652314142883974)) (node (lf 139650796011678) (lf 1117012562409111596) (lf 139650796011678) (lf 139650796011678)) (node (lf 8634112179769926238370) (lf 1117019159478976576) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3522869) (lf 882796790993436680) (lf 3522869) (lf 3522869))) (node (node (lf 10625612834976808763408) (lf 1144037459110920203) (lf 8781532972581023940640) (lf 10625612834976808763408)) (node (lf 98531217821735768159698950) (lf 116554004594740) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 62129856929895) (lf 9150611993433217990732) (lf 62129856929895) (lf 62129856929895)) (node (lf 3490135) (lf 7305586270103599759372) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9740205138888510980100) (lf 123154362793995) (lf 7453205263087864905748) (lf 9740205138888510980100)) (node (lf 1053937981793255562) (lf 8265060162915189489688) (lf 1071961177267748926) (lf 1053937981793255562)) (node (lf 62127843385361) (lf 1035927976699150390) (lf 62127843385361) (lf 62127843385361)) (node (lf 16712130791) (lf 9372026976508780085344) (lf 16712130791) (lf 16712130791))) (node (node (lf 3422724115) (lf 100059450884107) (lf 6493992586751244533782) (lf 3422724115)) (node (lf 11437512784544503578646) (lf 139646432919596) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 50033349713947) (lf 1035953265466703930) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162391) (lf 882786895388639240) (lf 3162391) (lf 3162391))) (node (node (lf 10805780629) (lf 1035940073541779532) (lf 792718203121172506) (lf 10805780629)) (node (lf 13356277955) (lf 1117024657037197356) (lf 13356277955) (lf 13356277955)) (node (lf 13208400242012121219110) (lf 1053958868151468104) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3326271) (lf 936845484885409800) (lf 3326271) (lf 3326271))) (node (node (lf 6644080675) (lf 1117024658312331376) (lf 891813892295540772) (lf 6644080675)) (node (lf 58829174317131) (lf 139646433148980) (lf 58829174317131) (lf 58829174317131)) (node (lf 140203907735787) (lf 9371927890719907987540) (lf 140203907735787) (lf 140203907735787)) (node (lf 3375461) (lf 7453205258689818394636) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1106053) (lf 3375473) (lf 8781415867995595816972) (lf 1106053)) (node (lf 55528894275589) (lf 1008889885857579032) (lf 936849888703545382) (lf 55528894275589)) (node (lf 8634058124478159274122) (lf 1117019159478976564) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 202317723713616) (lf 1026940568519524438) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 385041) (lf 1116976279532273688) (lf 7305676346494193844244) (lf 385041)) (node (lf 11879702699) (lf 9150566928849641881624) (lf 1071964470836445252) (lf 11879702699)) (node (lf 6107603027) (lf 8634112154473037873206) (lf 6107603027) (lf 6107603027)) (node (lf 17114775790) (lf 90167805509640) (lf 17114775790) (lf 17114775790))) (node (node (lf 46732801155093) (lf 125351036928011) (lf 7305703369191469744150) (lf 46732801155093)) (node (lf 16711622839) (lf 139646433034284) (lf 16711622839) (lf 16711622839)) (node (lf 69825364418591) (lf 1026932871938015296) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195173) (lf 765696601867108360) (lf 3195173) (lf 3195173))) (node (node (lf 1319061) (lf 126450683002887) (lf 7231862355198526914592) (lf 1319061)) (node (lf 46734143692805) (lf 116553870213172) (lf 46734143692805) (lf 46734143692805)) (node (lf 9076870067985174806694) (lf 1117015860944044104) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3424585) (lf 936857579513495560) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1409359877) (lf 3408249) (lf 855760901323079692) (lf 1409359877)) (node (lf 15503515811) (lf 9150404799263056248856) (lf 882806693443436586) (lf 15503515811)) (node (lf 114362968260748) (lf 954863182198341686) (lf 114362968260748) (lf 114362968260748)) (node (lf 811091) (lf 1117021358502264918) (lf 811091) (lf 811091))) (node (node (lf 1302663) (lf 136348502523948) (lf 7674728321559367811092) (lf 1302663)) (node (lf 62126769446929) (lf 9372026936926361485336) (lf 62126769446929) (lf 62126769446929)) (node (lf 14295916741) (lf 136347495432250) (lf 14295916741) (lf 14295916741)) (node (lf 3416479) (lf 107764488511556) (lf 3416479) (lf 3416479))) (node (node (lf 47832447000599) (lf 119856096297024) (lf 882787996645490710) (lf 47832447000599)) (node (lf 35738356211743) (lf 1144030862041055276) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181492323) (lf 1117012562409111616) (lf 7181492323) (lf 7181492323)) (node (lf 3440941) (lf 747687700647411720) (lf 3440941) (lf 3440941))) (node (node (lf 10805829783) (lf 1026943867054456839) (lf 7674638256163890004000) (lf 10805829783)) (node (lf 8412670172895966150788) (lf 131948912115764) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1630363545428901930) (lf 1144050653250650184) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3260753) (lf 7453151215494289850380) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1105927) (lf 3383707) (lf 7453160227091591118868) (lf 1105927)) (node (lf 1400875) (lf 1035911484024553496) (lf 7674728336952530599984) (lf 1400875)) (node (lf 16040730831) (lf 9150503894947532996662) (lf 16040730831) (lf 16040730831)) (node (lf 8523817079) (lf 9371999951612480929882) (lf 8523817079) (lf 8523817079))) (node (node (lf 5436088337) (lf 126452897726516) (lf 693636812295585814) (lf 5436088337)) (node (lf 29140480991253) (lf 954863182198259756) (lf 29140480991253) (lf 29140480991253)) (node (lf 16711950549) (lf 125351037157434) (lf 16711950549) (lf 16711950549)) (node (lf 3293453) (lf 882782497342062600) (lf 3293453) (lf 3293453))) (node (node (lf 1253401) (lf 125353386082376) (lf 828753601236353050) (lf 1253401)) (node (lf 35738356162593) (lf 1117015860944044076) (lf 35738356162593) (lf 35738356162593)) (node (lf 1603345245797105700) (lf 1144050653250650176) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3506487) (lf 91265773649928) (lf 3506487) (lf 3506487))) (node (node (lf 10625756967207516176400) (lf 1080989263955099748) (lf 8781541979780278698016) (lf 10625756967207516176400)) (node (lf 126457663250566) (lf 1035944469373550644) (lf 126457663250566) (lf 126457663250566)) (node (lf 62129856897071) (lf 9150666036628746534988) (lf 62129856897071) (lf 62129856897071)) (node (lf 3162463) (lf 6272586616372495335436) (lf 3162463) (lf 3162463)))) (node (node (node (lf 221195) (lf 83565836697611) (lf 6272631656766815633428) (lf 221195)) (node (lf 26941055082509) (lf 9150503878454858579992) (lf 107764488323140) (lf 26941055082509)) (node (lf 101553901350691461298454544) (lf 1144014369366655030) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 16577781943) (lf 9150621013826612281444) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570224147) (lf 1008906378532012043) (lf 7674584207470803320854) (lf 5570224147)) (node (lf 105015777091751) (lf 119852807749676) (lf 105015777091751) (lf 105015777091751)) (node (lf 120410684874907) (lf 1144040757645852730) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293463) (lf 81370168852488) (lf 3293463) (lf 3293463))) (node (node (lf 1269787) (lf 116557292945492) (lf 891813891624452122) (lf 1269787)) (node (lf 13624729795) (lf 1008906378532012084) (lf 13624729795) (lf 13624729795)) (node (lf 16040911075) (lf 119852807929928) (lf 16040911075) (lf 16040911075)) (node (lf 3440961) (lf 107764488110088) (lf 3440961) (lf 3440961))) (node (node (lf 6644129827) (lf 83567715909656) (lf 7674701308757696561188) (lf 6644129827)) (node (lf 99739700883462732043010058) (lf 1080983764853276724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 140203907735759) (lf 8486529211176512684116) (lf 140203907735759) (lf 140203907735759)) (node (lf 3506533) (lf 828752500785184780) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 155653) (lf 3457383) (lf 7010510422517748121612) (lf 155653)) (node (lf 11476983971) (lf 1008889885857513496) (lf 6494019617145101828134) (lf 11476983971)) (node (lf 129206509478091) (lf 1053965465221333044) (lf 129206509478091) (lf 129206509478091)) (node (lf 140203773485231) (lf 8634112170965712289876) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1400971) (lf 83571943997464) (lf 6272640663966070390804) (lf 1400971)) (node (lf 1433647) (lf 9150539907251877609496) (lf 1071965575314260038) (lf 1433647)) (node (lf 123709085556881) (lf 8855419040162426601526) (lf 123709085556881) (lf 123709085556881)) (node (lf 25233924212) (lf 9150666049822886068324) (lf 25233924212) (lf 25233924212))) (node (node (lf 14161191059) (lf 1116992772206690358) (lf 7305658333195195957270) (lf 14161191059)) (node (lf 105015642841239) (lf 139646432968748) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410617757850) (lf 112155286896704) (lf 120410617757850) (lf 120410617757850)) (node (lf 3195163) (lf 747680004065902600) (lf 3195163) (lf 3195163))) (node (node (lf 85232590957989897410068490) (lf 1026937272601968724) (lf 7453340374375221149722) (lf 85232590957989897410068490)) (node (lf 8338874188302428700867) (lf 1144014369366392884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911015) (lf 136347495612488) (lf 16040911015) (lf 16040911015)) (node (lf 3195205) (lf 130854232637448) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204359) (lf 3506545) (lf 792710506539778060) (lf 1204359)) (node (lf 15369281669) (lf 1116976278525083672) (lf 7453367402570055188518) (lf 15369281669)) (node (lf 44535388872717) (lf 1117024657037197364) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194321) (lf 1026943867054456918) (lf 16175194321) (lf 16175194321))) (node (node (lf 647199) (lf 4832198667) (lf 7674638249566820237332) (lf 647199)) (node (lf 12819226795) (lf 9371954879332323426328) (lf 12819226795) (lf 12819226795)) (node (lf 14295916739) (lf 9150639002936354357302) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 891794097932124180) (lf 3162371) (lf 3162371))) (node (node (lf 10268876947) (lf 136348502523962) (lf 882806692101259286) (lf 10268876947)) (node (lf 32439015923739) (lf 1026932871938015276) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 1080980466318344256) (lf 1843297) (lf 1843297)) (node (lf 3227943) (lf 84668703784968) (lf 3227943) (lf 3227943))) (node (node (lf 2214846491) (lf 136347495612423) (lf 828753601639006240) (lf 2214846491)) (node (lf 117111747289283) (lf 131948912050228) (lf 117111747289283) (lf 117111747289283)) (node (lf 1974503) (lf 1117018059967332424) (lf 1974503) (lf 1974503)) (node (lf 3244363) (lf 5534689831825006821388) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630618117) (lf 3539321) (lf 8781541968785162420236) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 83568655548440) (lf 7305766430581369323562) (lf 8486322024707295297670)) (node (lf 5436465223) (lf 1035927976698970166) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 8412724223781565628506) (lf 2023635) (lf 2023635))) (node (node (lf 1695919) (lf 9060286516) (lf 891794096388620308) (lf 1695919)) (node (lf 16174686353) (lf 116553870114860) (lf 16174686353) (lf 16174686353)) (node (lf 52232641470535) (lf 126450682888250) (lf 52232641470535) (lf 52232641470535)) (node (lf 3383707) (lf 107759992029252) (lf 3383707) (lf 3383707))) (node (node (lf 84023517546404981246148614) (lf 131948912050187) (lf 8781541974282720559126) (lf 84023517546404981246148614)) (node (lf 69823216705591) (lf 131948912230444) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772459235) (lf 1144037459110920256) (lf 15772459235) (lf 15772459235)) (node (lf 3244337) (lf 891802890870751240) (lf 3244337) (lf 3244337))) (node (node (lf 855771900802187414) (lf 1053965467167572064) (lf 936849888300892192) (lf 855771900802187414)) (node (lf 47834058006599) (lf 1008918473160097844) (lf 47834058006599) (lf 47834058006599)) (node (lf 129207851638955) (lf 1026932871938097228) (lf 129207851638955) (lf 129207851638955)) (node (lf 3424597) (lf 6051207673089068548108) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1237127) (lf 3539327) (lf 6051252713483388846100) (lf 1237127)) (node (lf 58827831861283) (lf 954846689523990552) (lf 891809489551409200) (lf 58827831861283)) (node (lf 44535523156041) (lf 8634031089679745056822) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523800663) (lf 8855464099248444571744) (lf 8523800663) (lf 8523800663))) (node (node (lf 11879587985) (lf 128652189450292) (lf 7010483406417541988374) (lf 11879587985)) (node (lf 1387172460461588500) (lf 4832313388) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15034122392) (lf 1080983764853276730) (lf 15034122392) (lf 15034122392)) (node (lf 3260687) (lf 675621309442588680) (lf 3260687) (lf 3260687))) (node (node (lf 1261025489527685128) (lf 139647037456456) (lf 828755800259641370) (lf 1261025489527685128)) (node (lf 175926222913568) (lf 1144039658134208556) (lf 175926222913568) (lf 175926222913568)) (node (lf 125909249589412) (lf 1080976068271767624) (lf 125909249589412) (lf 125909249589412)) (node (lf 3473723) (lf 909820588183601160) (lf 3473723) (lf 3473723))) (node (node (lf 15100813457) (lf 1080990363466727526) (lf 828755800930730020) (lf 15100813457)) (node (lf 44535120437257) (lf 119852807929908) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291535) (lf 1080980466318360660) (lf 69826438291535) (lf 69826438291535)) (node (lf 3342687) (lf 8781343810401557757964) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 155659) (lf 3457387) (lf 747674510265991180) (lf 155659)) (node (lf 15235113123) (lf 1116976278525018136) (lf 7231916401692590342182) (lf 15235113123)) (node (lf 129206509461699) (lf 1035953265466703924) (lf 129206509461699) (lf 129206509461699)) (node (lf 9372026984762366017710) (lf 8855491114249139077204) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 9887797105876965343236) (lf 1008889888475185176) (lf 7305658332095684329492) (lf 9887797105876965343236)) (node (lf 7449485359) (lf 1080947480969527320) (lf 1071971072872398928) (lf 7449485359)) (node (lf 1008921229322190992) (lf 8486511180285328752694) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2089087) (lf 9371999958209550696550) (lf 2089087) (lf 2089087))) (node (node (lf 12013756563) (lf 9060286522) (lf 6494019608349008805910) (lf 12013756563)) (node (lf 135801968320663) (lf 119852807815212) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690001999) (lf 123151745351744) (lf 53332690001999) (lf 53332690001999)) (node (lf 3326235) (lf 882787994900283400) (lf 3326235) (lf 3326235))) (node (node (lf 10805797013) (lf 1117009264881107028) (lf 891797394923503642) (lf 10805797013)) (node (lf 55530236715075) (lf 123151745237044) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407143526599) (lf 1053962166686400584) (lf 131407143526599) (lf 131407143526599)) (node (lf 3211591) (lf 936853181466918920) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 3424627) (lf 909828289194442764) (lf 1597579)) (node (lf 56628540137507) (lf 7822239225953552613400) (lf 7453376409769309945894) (lf 56628540137507)) (node (lf 1495239061920055308) (lf 954863182198292534) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 132507124760752) (lf 1144037459110920278) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1187975) (lf 9060401196) (lf 891813891221798932) (lf 1187975)) (node (lf 16040583343) (lf 9150611964845915668504) (lf 16040583343) (lf 16040583343)) (node (lf 981901281160872082) (lf 9372062982216054931510) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3227907) (lf 936831193717538838) (lf 3227907) (lf 3227907))) (node (node (lf 14295408773) (lf 4832362503) (lf 101165136855062) (lf 14295408773)) (node (lf 1414162721943142426) (lf 116554004594732) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 193520556703776) (lf 125351037157440) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162411) (lf 101165807435784) (lf 3162411) (lf 3162411))) (node (node (lf 2080595991) (lf 1008926172627337306) (lf 747685505382268960) (lf 2080595991)) (node (lf 117111747289221) (lf 116553870278708) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040037) (lf 1117019159478976584) (lf 2040037) (lf 2040037)) (node (lf 3391821) (lf 6124985642184786214924) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000375941) (lf 3391869) (lf 6051207677487115059220) (lf 10000375941)) (node (lf 1450151) (lf 1035911484024504344) (lf 909828291610361904) (lf 1450151)) (node (lf 6375989323) (lf 1035927976699035702) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 9371954915616207143002) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 116557561364532) (lf 936830092662407188) (lf 2214731789)) (node (lf 3959857203) (lf 126450682724396) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 981901273039798330) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260681) (lf 693631310173929480) (lf 3260681) (lf 3260681))) (node (node (lf 100615582834835) (lf 112159246352456) (lf 8781587010278994346006) (lf 100615582834835)) (node (lf 140200551833759) (lf 1026940568519524396) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504007331) (lf 1117018059967332416) (lf 15504007331) (lf 15504007331)) (node (lf 3391797) (lf 792724797103849480) (lf 3391797) (lf 3391797))) (node (node (lf 35736342700049) (lf 1117015861950873696) (lf 7305793446681575456800) (lf 35736342700049)) (node (lf 98530627489893313900199942) (lf 1080976068271767604) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 129207784521898) (lf 9150593979034708475980) (lf 129207784521898) (lf 129207784521898)) (node (lf 3359063) (lf 828744804203675660) (lf 3359063) (lf 3359063)))) (node (node (node (lf 40133852274697) (lf 9060286475) (lf 828750302298767380) (lf 40133852274697)) (node (lf 1053937981793255562) (lf 1116976278525247512) (lf 909831590682116158) (lf 1053937981793255562)) (node (lf 62128917192781) (lf 981884780365398070) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986667575) (lf 9150639026026098540640) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 136347495333899) (lf 720658410059857942) (lf 1204243)) (node (lf 65424633159703) (lf 126450682773548) (lf 65424633159703) (lf 65424633159703)) (node (lf 1794139) (lf 1035951066443415610) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 765693303332175880) (lf 3195157) (lf 3195157))) (node (node (lf 101715631349911) (lf 1008918475777507404) (lf 828759098794573850) (lf 101715631349911)) (node (lf 5033746499) (lf 1144040757645852716) (lf 5033746499) (lf 5033746499)) (node (lf 61029808136231) (lf 1008922871206674504) (lf 61029808136231) (lf 61029808136231)) (node (lf 3244351) (lf 882802288551657480) (lf 3244351) (lf 3244351))) (node (node (lf 2617548835) (lf 1144042956669141003) (lf 7010555471708161441828) (lf 2617548835)) (node (lf 1477224663142137864) (lf 128649974693940) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 110621361578709332299202606) (lf 8486484175180238897236) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3490145) (lf 828750301761896460) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 7305676342096147333132) (lf 548883)) (node (lf 55528894275619) (lf 954846689523826712) (lf 882806693175001126) (lf 55528894275619)) (node (lf 8634004080183119200394) (lf 1144039658134208564) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9372022478413690945710) (lf 9372026969911710318676) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 918813498284261508) (lf 1035911486239457304) (lf 6494019607249497178132) (lf 918813498284261508)) (node (lf 4228243495) (lf 8412697165899917639704) (lf 891820484667686980) (lf 4228243495)) (node (lf 1080987069898653840) (lf 8855464076158700388406) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 1720444884563509310) (lf 9150666053121420951658) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 29138736029715) (lf 5771837451) (lf 7674611229068567592982) (lf 29138736029715)) (node (lf 9076626847213796245654) (lf 128649974579244) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909938767) (lf 131948912115776) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277089) (lf 82469680496648) (lf 3277089) (lf 3277089))) (node (node (lf 1269909) (lf 123154362794070) (lf 6125057710773940551712) (lf 1269909)) (node (lf 55530505183301) (lf 131948912001076) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941351) (lf 1026943867054456904) (lf 135805726941351) (lf 135805726941351)) (node (lf 3342663) (lf 936856480001851400) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7158066364012550996100) (lf 3162487) (lf 7305766414088694906892) (lf 7158066364012550996100)) (node (lf 10847144912193109417990) (lf 8486322012608304431128) (lf 8781559997477323096102) (lf 10847144912193109417990)) (node (lf 114912724033677) (lf 1035927976698921014) (lf 114912724033677) (lf 114912724033677)) (node (lf 974947) (lf 1144039658134208598) (lf 974947) (lf 974947))) (node (node (lf 1302667) (lf 123151745122315) (lf 1071957876316946452) (lf 1302667)) (node (lf 35737416605713) (lf 9150638986443679940632) (lf 35737416605713) (lf 35737416605713)) (node (lf 1531287650685304852) (lf 125351036977210) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3318163) (lf 909820591069544490) (lf 3318163) (lf 3318163))) (node (node (lf 47830433718291) (lf 9060401216) (lf 855766398881218582) (lf 47830433718291)) (node (lf 35738356244511) (lf 1035944469373550636) (lf 35738356244511) (lf 35738356244511)) (node (lf 6913040483) (lf 1026940568519524416) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 909815090625380360) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 1117012563684425818) (lf 828759099197227040) (lf 6375596055)) (node (lf 954875284410613892) (lf 125351037042740) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61030076604459) (lf 1144042956669141064) (lf 61030076604459) (lf 61030076604459)) (node (lf 3178833) (lf 7010429357724455305228) (lf 3178833) (lf 3178833)))) (node (node (node (lf 13221666949) (lf 3506557) (lf 828744804740546580) (lf 13221666949)) (node (lf 1515685) (lf 83567716073496) (lf 7305766433879904206896) (lf 1515685)) (node (lf 7449862223) (lf 918834385313693750) (lf 7449862223) (lf 7449862223)) (node (lf 958549) (lf 9371972930014716657754) (lf 958549) (lf 958549))) (node (node (lf 3288473609) (lf 123154362794036) (lf 7231817313704694988822) (lf 3288473609)) (node (lf 12282388643) (lf 139646432870444) (lf 12282388643) (lf 12282388643)) (node (lf 12618104422856248672278) (lf 1144030862041055290) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3195149) (lf 765688905285599240) (lf 3195149) (lf 3195149))) (node (node (lf 819738705199775878) (lf 9060401224) (lf 7305649328194964455450) (lf 819738705199775878)) (node (lf 139650795946142) (lf 1144034160575987756) (lf 139650795946142) (lf 139650795946142)) (node (lf 1876069) (lf 1144040757645852736) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 891803990382395400) (lf 3359031) (lf 3359031))) (node (node (lf 10625756950164884619280) (lf 1035953267681312868) (lf 7453376406470775062560) (lf 10625756950164884619280)) (node (lf 113263053914246) (lf 981901273039798324) (lf 113263053914246) (lf 113263053914246)) (node (lf 69826572574827) (lf 9371972922318135263308) (lf 69826572574827) (lf 69826572574827)) (node (lf 3359067) (lf 7674521151578461880332) (lf 3359067) (lf 3359067)))) (node (node (node (lf 9740205143287027277830) (lf 126452897726475) (lf 720657310548230164) (lf 9740205143287027277830)) (node (lf 26941055131685) (lf 8412634115505134338072) (lf 891820490707484740) (lf 26941055131685)) (node (lf 101553310987325458780586000) (lf 1053942375477067830) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130743) (lf 9372063005305799114848) (lf 16712130743) (lf 16712130743))) (node (node (lf 5570207763) (lf 100059853537291) (lf 828752501456273430) (lf 5570207763)) (node (lf 11437512780695877238806) (lf 4832362540) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224275530) (lf 1117018059967332410) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211543) (lf 891794094777597960) (lf 3211543) (lf 3211543))) (node (node (lf 12416393365) (lf 1080976069815566412) (lf 8781442897289941483546) (lf 12416393365)) (node (lf 13624713411) (lf 1144046255204073516) (lf 13624713411) (lf 13624713411)) (node (lf 13208364209366475784230) (lf 1080980466318344264) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3350935) (lf 96763331870728) (lf 3350935) (lf 3350935))) (node (node (lf 2886000675) (lf 1144046255204073483) (lf 936849888569327652) (lf 2886000675)) (node (lf 50032947060803) (lf 1008926169741606964) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507192090831) (lf 8412724220483030745172) (lf 132507192090831) (lf 132507192090831)) (node (lf 3391845) (lf 7674566187574735667212) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1138821) (lf 3408241) (lf 828759097855049740) (lf 1138821)) (node (lf 10773132750418740527108) (lf 1026904284635496472) (lf 101166210596902) (lf 10773132750418740527108)) (node (lf 1679437) (lf 1144040757645852724) (lf 1679437) (lf 1679437)) (node (lf 202317723713584) (lf 1035947767908483158) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 647185) (lf 1143997877296545816) (lf 828759098391920660) (lf 647185)) (node (lf 11879702695) (lf 9371927857734559154200) (lf 936857580453101638) (lf 11879702695)) (node (lf 6107619411) (lf 8855473083357955145782) (lf 6107619411) (lf 6107619411)) (node (lf 140204243271870) (lf 108859503460360) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 46732801122309) (lf 126450682773515) (lf 7453277321781414592534) (lf 46732801122309)) (node (lf 136901614297241) (lf 954875276826345516) (lf 136901614297241) (lf 136901614297241)) (node (lf 105784551419033653416149022) (lf 1117004865827602496) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227941) (lf 101165404733448) (lf 3227941) (lf 3227941))) (node (node (lf 1319053) (lf 126452897726550) (lf 7305649331493499338784) (lf 1319053)) (node (lf 55531042086981) (lf 5771886644) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175128805) (lf 1144037459110920264) (lf 16175128805) (lf 16175128805)) (node (lf 3457353) (lf 108857959956488) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483101701) (lf 3424633) (lf 8781505939988143390732) (lf 2483101701)) (node (lf 12282355879) (lf 9371765728147973521432) (lf 891813892698193962) (lf 12282355879)) (node (lf 112713499443340) (lf 100061330014262) (lf 112713499443340) (lf 112713499443340)) (node (lf 811059) (lf 1144042956669141078) (lf 811059) (lf 811059))) (node (node (lf 1433735) (lf 136348770959404) (lf 882786897133862932) (lf 1433735)) (node (lf 11215908654132681342992) (lf 9372062965723380514840) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916693) (lf 116553870278714) (lf 14295916693) (lf 14295916693)) (node (lf 3449251) (lf 114361558278224) (lf 3449251) (lf 3449251))) (node (node (lf 47832446984211) (lf 123154362794048) (lf 8781532967083465801750) (lf 47832446984211)) (node (lf 69823350956087) (lf 119852807929900) (lf 69823350956087) (lf 69823350956087)) (node (lf 6913024067) (lf 1144034160575987776) (lf 6913024067) (lf 6913024067)) (node (lf 3457325) (lf 765702099425329160) (lf 3457325) (lf 3457325))) (node (node (lf 12819112095) (lf 1026943869403299936) (lf 792721501656055840) (lf 12819112095)) (node (lf 1026937276964839556) (lf 136347495497780) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1630361895557480490) (lf 8412670172889455689804) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3293521) (lf 7674512144379207122956) (lf 3293521) (lf 3293521)))) (node (node (node (lf 73735) (lf 3408255) (lf 7674521155976508391444) (lf 73735)) (node (lf 32438747504683) (lf 1080947480969347096) (lf 882802290296651824) (lf 32438747504683)) (node (lf 13893198023) (lf 954863182332723254) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 9150666044325327929434) (lf 8121147495) (lf 8121147495))) (node (node (lf 5436219409) (lf 126450682724363) (lf 6051252714582900473878) (lf 5436219409)) (node (lf 1387137825643986964) (lf 1053942375476805676) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101239449) (lf 136347495612474) (lf 15101239449) (lf 15101239449)) (node (lf 3326221) (lf 891789696731021320) (lf 3326221) (lf 3326221))) (node (node (lf 18143619768341) (lf 126452897726536) (lf 7010510430214329516058) (lf 18143619768341)) (node (lf 175926223028272) (lf 1144037459110920236) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134604253569890156580) (lf 954875276826345544) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3522871) (lf 792726996127137800) (lf 3522871) (lf 3522871))) (node (node (lf 10805829785) (lf 1117018060974129252) (lf 7674755349754201849888) (lf 10805829785)) (node (lf 1035941177349128326) (lf 1053958868151468084) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826572574799) (lf 9372062994310682837068) (lf 69826572574799) (lf 69826572574799)) (node (lf 3211615) (lf 828747003226963980) (lf 3211615) (lf 3211615)))) (node (node (node (lf 352267) (lf 83571943833624) (lf 6493992585651732906004) (lf 352267)) (node (lf 1351106279510458404) (lf 9371864807339775852568) (lf 1071964475802632260) (lf 1351106279510458404)) (node (lf 123709085573325) (lf 8265123229802647207990) (lf 123709085573325) (lf 123709085573325)) (node (lf 2039929) (lf 9371981942711529554020) (lf 2039929) (lf 2039929))) (node (node (lf 3422773267) (lf 1053942375476805639) (lf 738672808569372694) (lf 3422773267)) (node (lf 105015777091735) (lf 123151745286188) (lf 105015777091735) (lf 105015777091735)) (node (lf 14698561738) (lf 1117021358502264890) (lf 14698561738) (lf 14698561738)) (node (lf 3326231) (lf 1071938082556772360) (lf 3326231) (lf 3326231))) (node (node (lf 50031738740763) (lf 1008922871206674439) (lf 909828290133966874) (lf 50031738740763)) (node (lf 14161600707) (lf 1035927976698888244) (lf 14161600707) (lf 14161600707)) (node (lf 15504007367) (lf 123151745466440) (lf 15504007367) (lf 15504007367)) (node (lf 3473729) (lf 108863999754248) (lf 3473729) (lf 3473729))) (node (node (lf 11208532131) (lf 918817891967926296) (lf 7674728330355460833316) (lf 11208532131)) (node (lf 99740291179273090748661770) (lf 1117012562409111604) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 140203907735727) (lf 8634103163766457532500) (lf 140203907735727) (lf 140203907735727)) (node (lf 3539301) (lf 7010501415318493364236) (lf 3539301) (lf 3539301)))))) (node (node (node (node (node (lf 286725) (lf 3359083) (lf 7231871351402665394188) (lf 286725)) (node (lf 12013854883) (lf 1026904284635430936) (lf 828755801064947750) (lf 12013854883)) (node (lf 120410282221763) (lf 1080987063388209204) (lf 120410282221763) (lf 120410282221763)) (node (lf 140203773452495) (lf 8855473099850629562452) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1663115) (lf 918817895927611416) (lf 6494001592850987663380) (lf 1663115)) (node (lf 3288719403) (lf 981868287690981400) (lf 936859785516154954) (lf 3288719403)) (node (lf 132505178579089) (lf 9150566945342316298294) (lf 132505178579089) (lf 132505178579089)) (node (lf 2040055) (lf 9372026978707803340900) (lf 2040055) (lf 2040055))) (node (node (lf 10403111059) (lf 1116992772475125814) (lf 7674593214670058078230) (lf 10403111059)) (node (lf 100617327796375) (lf 112155286896684) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034775) (lf 116553870278720) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244315) (lf 765694402843820040) (lf 3244315) (lf 3244315))) (node (node (lf 14698143899) (lf 1035944471588290644) (lf 855768597904474138) (lf 14698143899)) (node (lf 1613893) (lf 4832313396) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 139646433149000) (lf 16577781959) (lf 16577781959)) (node (lf 3227973) (lf 882809985133166600) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335431) (lf 3539313) (lf 855785093665898508) (lf 1335431)) (node (lf 125355399856260) (lf 1143997876691959832) (lf 7674728331454972461094) (lf 125355399856260)) (node (lf 1495239061920104516) (lf 1144046255204073524) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16175194289) (lf 1035951066443415638) (lf 16175194289) (lf 16175194289))) (node (node (lf 647215) (lf 112155286667275) (lf 8781442893991406600212) (lf 647215)) (node (lf 16040452267) (lf 8486529178191163850776) (lf 16040452267) (lf 16040452267)) (node (lf 14295916691) (lf 9371999931821271629878) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 936830094205911060) (lf 3187075) (lf 3187075))) (node (node (lf 14295408787) (lf 136347495383051) (lf 891813891356016662) (lf 14295408787)) (node (lf 1414164371814629418) (lf 1035940071326973996) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332689952801) (lf 1117009263874179136) (lf 53332689952801) (lf 53332689952801)) (node (lf 3260711) (lf 738678302235164680) (lf 3260711) (lf 3260711))) (node (node (lf 2214846487) (lf 136348502523990) (lf 7231871362397781671968) (lf 2214846487)) (node (lf 125907840311491) (lf 136347495432244) (lf 125907840311491) (lf 125907840311491)) (node (lf 2040039) (lf 1144039658134208584) (lf 2040039) (lf 2040039)) (node (lf 3260747) (lf 5682263784414951669772) (lf 3260747) (lf 3260747)))) (node (node (node (lf 2483200005) (lf 3187075) (lf 936825694615896076) (lf 2483200005)) (node (lf 12416508069) (lf 981868287690752024) (lf 7674737340853250474026) (lf 12416508069)) (node (lf 6376005711) (lf 1053942375476887606) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 8486511200076538052698) (lf 2023603) (lf 2023603))) (node (node (lf 7600842271574581133446) (lf 4832264203) (lf 8781541973183208931348) (lf 7600842271574581133446)) (node (lf 131953275027600) (lf 119852807651372) (lf 131953275027600) (lf 131953275027600)) (node (lf 52232641470487) (lf 131948912115770) (lf 52232641470487) (lf 52232641470487)) (node (lf 3178761) (lf 936857581996605510) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279848181766) (lf 136347495432199) (lf 7674755344256643710998) (lf 84023517546408279848181766)) (node (lf 96114251527134608588390430) (lf 136347495612460) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15369789635) (lf 1035953265466703936) (lf 15369789635) (lf 15369789635)) (node (lf 3260721) (lf 936838887815544840) (lf 3260721) (lf 3260721))) (node (node (lf 1318945) (lf 1053965465221333003) (lf 101165807943712) (lf 1318945)) (node (lf 56630151028807) (lf 1026932871938015284) (lf 56630151028807) (lf 56630151028807)) (node (lf 130857656139978) (lf 1117004865827684428) (lf 130857656139978) (lf 130857656139978)) (node (lf 3473749) (lf 6124994649384040972300) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1368199) (lf 83571943604235) (lf 6125039689778361270292) (lf 1368199)) (node (lf 90068884478223274941366282) (lf 1008889885857742872) (lf 936845485825196080) (lf 90068884478223274941366282)) (node (lf 62127843434569) (lf 8855392018564662329398) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523800631) (lf 9371972933313251541088) (lf 8523800631) (lf 8523800631))) (node (node (lf 14027071633) (lf 131950455947316) (lf 7231844335302459260950) (lf 14027071633)) (node (lf 1499191) (lf 116553870164012) (lf 1499191) (lf 1499191)) (node (lf 16644735128) (lf 1117012562409111610) (lf 16644735128) (lf 16644735128)) (node (lf 3293455) (lf 720657306387382280) (lf 3293455) (lf 3293455))) (node (node (lf 1261025489527668744) (lf 139646433034251) (lf 7674611231267590848538) (lf 1261025489527668744)) (node (lf 1597507) (lf 1053968763756265516) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 1117004865827602504) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 93464796938248) (lf 3522875) (lf 3522875))) (node (node (lf 123705863905425) (lf 1117019160485757030) (lf 7231889378995314442276) (lf 123705863905425)) (node (lf 1477224663142154308) (lf 123151745466420) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 69826438291503) (lf 1117009263874195540) (lf 69826438291503) (lf 69826438291503)) (node (lf 3375457) (lf 6051252709085342334988) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 286731) (lf 3539307) (lf 8781397853597086302220) (lf 286731)) (node (lf 8338730055520019054755) (lf 1143997876691894296) (lf 7305703377987562766374) (lf 8338730055520019054755)) (node (lf 129207314800843) (lf 1053967664244621364) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 9150639019429028773972) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 81000834017446539126980612) (lf 1026904286984699928) (lf 7453232284685629177876) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 1116976278525362200) (lf 130854232637534) (lf 3154468903)) (node (lf 1080978823360118928) (lf 9150593966940080570422) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 69826438225983) (lf 9150666050922397696102) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 14161240211) (lf 4832313355) (lf 828755799991205910) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 123151745351724) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701911) (lf 125351037042752) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178785) (lf 891795194289242120) (lf 3178785) (lf 3178785))) (node (node (lf 10805797005) (lf 1117009265149542484) (lf 936833391197290522) (lf 10805797005)) (node (lf 46734412128323) (lf 125351036928052) (lf 46734412128323) (lf 46734412128323)) (node (lf 131407143526567) (lf 1080983764853276744) (lf 131407143526567) (lf 131407143526567)) (node (lf 3227975) (lf 104459913379848) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 3473779) (lf 936849886958714892) (lf 1335443)) (node (lf 56628540203047) (lf 819738700836945944) (lf 7674737338654227218470) (lf 56628540203047)) (node (lf 114912724082885) (lf 100061329965110) (lf 114912724082885) (lf 114912724082885)) (node (lf 974965) (lf 1035953265466703958) (lf 974965) (lf 974965))) (node (node (lf 1302673) (lf 5771722763) (lf 909828289731313684) (lf 1302673)) (node (lf 1450033) (lf 9371972893730832941080) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 116553870213178) (lf 1744981) (lf 1744981)) (node (lf 3260675) (lf 765696606900404250) (lf 3260675) (lf 3260675))) (node (node (lf 954846693886673028) (lf 9060286528) (lf 1071957876451164182) (lf 954846693886673028)) (node (lf 1564735) (lf 981901273039798316) (lf 1564735) (lf 1564735)) (node (lf 15101206689) (lf 136347495612480) (lf 15101206689) (lf 15101206689)) (node (lf 3195179) (lf 855771894291628040) (lf 3195179) (lf 3195179))) (node (node (lf 4228112411) (lf 1035947770123173978) (lf 828755800662294560) (lf 4228112411)) (node (lf 125907840311429) (lf 5771952180) (lf 125907840311429) (lf 125907840311429)) (node (lf 2040049) (lf 1144040757645852744) (lf 2040049) (lf 2040049)) (node (lf 3440973) (lf 6272559594774731063308) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 6124994653782087483412) (lf 11074117765)) (node (lf 1515687) (lf 1080947480969297944) (lf 936849889374634032) (lf 1515687)) (node (lf 7449731147) (lf 1053942375476953142) (lf 7449731147) (lf 7449731147)) (node (lf 135255098540210) (lf 8486529214475047567450) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 3288473613) (lf 9060401204) (lf 6272586621870053474326) (lf 3288473613)) (node (lf 3557187619) (lf 128649974415404) (lf 3557187619) (lf 3557187619)) (node (lf 65427317907479) (lf 1008922871206674490) (lf 65427317907479) (lf 65427317907479)) (node (lf 3293449) (lf 720652908340805640) (lf 3293449) (lf 3293449))) (node (node (lf 100615985504407) (lf 112155286896651) (lf 6272613645666841002010) (lf 100615985504407)) (node (lf 105015575691422) (lf 1035947767908483116) (lf 105015575691422) (lf 105015575691422)) (node (lf 15772442819) (lf 1144039658134208576) (lf 15772442819) (lf 15772442819)) (node (lf 3424565) (lf 101166210138120) (lf 3424565) (lf 3424565))) (node (node (lf 53330676293657) (lf 1144037459110920199) (lf 7674728328156437577760) (lf 53330676293657)) (node (lf 98531217785703672605851654) (lf 1117004865827602484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1071985919098699946) (lf 8486529206778466173004) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3408215) (lf 7010438364923710062604) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9739988966106397196292) (lf 112159246352395) (lf 7231844334202947633172) (lf 9739988966106397196292)) (node (lf 128654538793098) (lf 1143997876692123672) (lf 936853188446388286) (lf 128654538793098)) (node (lf 62128917192777) (lf 1008906378532274230) (lf 62128917192777) (lf 62128917192777)) (node (lf 113039213253971785714155574) (lf 9371999954911015813216) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 1543675923) (lf 136348770959412) (lf 6125057705276382412822) (lf 1543675923)) (node (lf 11437260579116744491030) (lf 131948912001068) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232909905995) (lf 1117015860944044090) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227925) (lf 792714901499052040) (lf 3227925) (lf 3227925))) (node (node (lf 10805780631) (lf 1008918476045942860) (lf 7305703371390492999706) (lf 10805780631)) (node (lf 5570617411) (lf 1117021358502264876) (lf 5570617411) (lf 5570617411)) (node (lf 65427854647335) (lf 1026937269984591944) (lf 65427854647335) (lf 65427854647335)) (node (lf 3277119) (lf 891809487940616200) (lf 3277119) (lf 3277119))) (node (node (lf 2885984291) (lf 1117024657037197319) (lf 7305703376888051138596) (lf 2885984291)) (node (lf 1663051) (lf 131948912230452) (lf 1663051) (lf 1663051)) (node (lf 110621361574202983892762670) (lf 8855419056655101018196) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3514795) (lf 7231844329804901122060) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548899) (lf 3309935) (lf 7453250294686092181516) (lf 548899)) (node (lf 29140078338053) (lf 83568655499288) (lf 891813892429758502) (lf 29140078338053)) (node (lf 8634058124478226456714) (lf 1053968763756265524) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 1974385) (lf 9372062998708729348180) (lf 1974385) (lf 1974385))) (node (node (lf 139275) (lf 1080947482513244184) (lf 828755799856988180) (lf 139275)) (node (lf 7449468967) (lf 8486484142194890063896) (lf 8781541999571487998020) (lf 7449468967)) (node (lf 1728595) (lf 9150611981338590085174) (lf 1728595) (lf 1728595)) (node (lf 1720444884026638398) (lf 9372063010803357253738) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 46732801122323) (lf 119852807700491) (lf 828759098526138390) (lf 46732801122323)) (node (lf 9076653869361651826838) (lf 131948912115756) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451415) (lf 136347495497792) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326241) (lf 1071939182068416520) (lf 3326241) (lf 3326241))) (node (node (lf 1269901) (lf 123151745466379) (lf 6493992592248802672672) (lf 1269901)) (node (lf 42336097181701) (lf 136347495383092) (lf 42336097181701) (lf 42336097181701)) (node (lf 131407143297191) (lf 1035951066443415624) (lf 131407143297191) (lf 131407143297191)) (node (lf 3375433) (lf 107758448312328) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1089541) (lf 3252619) (lf 7453340366678639755276) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 8633895965198249279512) (lf 936839988267057190) (lf 88859811120685952352403462)) (node (lf 114362968260804) (lf 1080963973643714614) (lf 114362968260804) (lf 114362968260804)) (node (lf 974931) (lf 1117019159478976598) (lf 974931) (lf 974931))) (node (node (lf 1433739) (lf 128651921014828) (lf 7305793440084505690132) (lf 1433739)) (node (lf 62126769446957) (lf 9371999915328597213208) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308434414017740820) (lf 126450682822714) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3326211) (lf 936842188833816618) (lf 3326211) (lf 3326211))) (node (node (lf 30238650343447) (lf 5771886603) (lf 7305793441184017317910) (lf 30238650343447)) (node (lf 69823350956091) (lf 1080980466318344236) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181475939) (lf 1035947767908483136) (lf 7181475939) (lf 7181475939)) (node (lf 3375405) (lf 936836688792256520) (lf 3375405) (lf 3375405))) (node (node (lf 6375858207) (lf 1144034160575987723) (lf 7231916398394055458848) (lf 6375858207)) (node (lf 1026932878448541828) (lf 126450682888244) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1630363545429098570) (lf 1117024657037197384) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3211601) (lf 7231790286609372577804) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221798021) (lf 3539325) (lf 7231799298206673846292) (lf 13221798021)) (node (lf 1515697) (lf 1008889885857677336) (lf 7305793455477668479024) (lf 1515697)) (node (lf 14027448523) (lf 8412634131997808754742) (lf 14027448523) (lf 14027448523)) (node (lf 958517) (lf 9371981937213971415130) (lf 958517) (lf 958517))) (node (node (lf 5435957257) (lf 123154631229492) (lf 7305604289999667413014) (lf 5435957257)) (node (lf 12282388627) (lf 100059450884140) (lf 12282388627) (lf 12282388627)) (node (lf 12618104419007622332438) (lf 119852807929914) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3244301) (lf 792710503452475400) (lf 3244301) (lf 3244301))) (node (node (lf 819742003801809030) (lf 5771952139) (lf 6272640667264605274138) (lf 819742003801809030)) (node (lf 1144019320927797406) (lf 1026943867054456876) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 55531981545509) (lf 1117021358502264896) (lf 55531981545509) (lf 55531981545509)) (node (lf 3408183) (lf 909818389160312840) (lf 3408183) (lf 3408183))) (node (node (lf 10625756967207516225552) (lf 1035953267949748324) (lf 7674737335355692335136) (lf 10625756967207516225552)) (node (lf 1035941177349128326) (lf 1008922871206674484) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 69826572574823) (lf 9371981929517390020684) (lf 69826572574823) (lf 69826572574823)) (node (lf 3391835) (lf 8781325796003048243212) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1138699) (lf 131950455947275) (lf 8781370836397368541204) (lf 1138699)) (node (lf 26941055131661) (lf 8486421091800106762264) (lf 909834889216999492) (lf 26941055131661)) (node (lf 101553901283135817486237712) (lf 1080963973643943990) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 17114783975) (lf 8634112179761805312100) (lf 17114783975) (lf 17114783975))) (node (node (lf 1812127763) (lf 100064618414134) (lf 7231862349700968775702) (lf 1812127763)) (node (lf 11437512784544503480342) (lf 116553870213164) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1558297154224275482) (lf 1144039658134208570) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227927) (lf 909808493555515400) (lf 3227927) (lf 3227927))) (node (node (lf 12416458905) (lf 1080976070084001868) (lf 855785094605422618) (lf 12416458905)) (node (lf 14161584323) (lf 1144050653250650156) (lf 14161584323) (lf 14161584323)) (node (lf 13208400238163494748198) (lf 1117009263874179144) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375425) (lf 1071953475719790600) (lf 3375425) (lf 3375425))) (node (node (lf 3422871587) (lf 1144050653854679160) (lf 101166076379172) (lf 3422871587)) (node (lf 58829979623499) (lf 1026940568519524404) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090799) (lf 8855446078252865290324) (lf 132507192090799) (lf 132507192090799)) (node (lf 3424613) (lf 720652912501719052) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204357) (lf 3441009) (lf 7010555458514021908492) (lf 1204357)) (node (lf 10773348923200854310916) (lf 1035911484024455192) (lf 1071957877524906022) (lf 10773348923200854310916)) (node (lf 44535388921925) (lf 1080992560946430004) (lf 44535388921925) (lf 44535388921925)) (node (lf 1657386792661942320) (lf 1080983764853276758) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 253963) (lf 3490021387) (lf 7231916391796985692180) (lf 253963)) (node (lf 12819243183) (lf 8412724187497681911832) (lf 8781587036667273412678) (lf 12819243183)) (node (lf 5839151171) (lf 9150620988537844842550) (lf 5839151171) (lf 5839151171)) (node (lf 17114775742) (lf 114357061681160) (lf 17114775742) (lf 17114775742))) (node (node (lf 10182836929063844724740) (lf 128649974464523) (lf 7674638250666331865110) (lf 10182836929063844724740)) (node (lf 16711622809) (lf 112155958018092) (lf 16711622809) (lf 16711622809)) (node (lf 105785658228184424664121374) (lf 1008922871206674496) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3309861) (lf 882790193923571720) (lf 3309861) (lf 3309861))) (node (node (lf 1220749) (lf 128649974693899) (lf 7674584212968361459744) (lf 1220749)) (node (lf 97926090784102505085681668) (lf 125351036977204) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16711999717) (lf 1035953265466703944) (lf 16711999717) (lf 16711999717)) (node (lf 3490121) (lf 936859778536783880) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630585349) (lf 3449251) (lf 7305793435686459179020) (lf 4630585349)) (node (lf 15503581351) (lf 83567179153432) (lf 936849888971980842) (lf 15503581351)) (node (lf 114362968211596) (lf 981884780365217846) (lf 114362968211596) (lf 114362968211596)) (node (lf 679987) (lf 1117024657037197398) (lf 679987) (lf 679987))) (node (node (lf 1695879) (lf 139646432804875) (lf 8781532965983954173972) (lf 1695879)) (node (lf 11216124826914795126800) (lf 4295393324) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 117112149942421) (lf 5771952186) (lf 117112149942421) (lf 117112149942421)) (node (lf 3482023) (lf 12348989534) (lf 3482023) (lf 3482023))) (node (node (lf 47832447049751) (lf 123151745286155) (lf 7453376400973216923670) (lf 47832447049751)) (node (lf 69823350956079) (lf 123151745466412) (lf 69823350956079) (lf 69823350956079)) (node (lf 6913024035) (lf 1026943867054456896) (lf 6913024035) (lf 6913024035)) (node (lf 3522861) (lf 792723697592205320) (lf 3522861) (lf 3522861))) (node (node (lf 10671579287) (lf 1026943867054456843) (lf 855785095008075808) (lf 10671579287)) (node (lf 1630279) (lf 139646433034292) (lf 1630279) (lf 1630279)) (node (lf 131407411962059) (lf 8486457149184428113996) (lf 131407411962059) (lf 131407411962059)) (node (lf 3342673) (lf 666609716973174796) (lf 3342673) (lf 3342673)))) (node (node (node (lf 188423) (lf 3441023) (lf 675621314274443284) (lf 188423)) (node (lf 32438613270563) (lf 1116976278525181976) (lf 8781532981377116962864) (lf 32438613270563)) (node (lf 16040714443) (lf 8043735279319965663286) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 9372026973210245202010) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715085) (lf 128649974415367) (lf 6125039690877872898070) (lf 10805715085)) (node (lf 1387172460461703204) (lf 1116992771199516716) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16711852185) (lf 139646433148986) (lf 16711852185) (lf 16711852185)) (node (lf 3162383) (lf 909804095508938760) (lf 3162383) (lf 3162383))) (node (node (lf 13745439023113) (lf 131950455947336) (lf 7674593216869081333786) (lf 13745439023113)) (node (lf 175926223028256) (lf 1035953265466703916) (lf 175926223028256) (lf 175926223028256)) (node (lf 1603345245796859940) (lf 112155958018120) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3359035) (lf 101166478606344) (lf 3359035) (lf 3359035))) (node (node (lf 15100813471) (lf 1117018061242564708) (lf 936836689732173856) (lf 15100813471)) (node (lf 44535120453701) (lf 1080980466318344244) (lf 44535120453701) (lf 44535120453701)) (node (lf 69826572574767) (lf 1008922871206690900) (lf 69826572574767) (lf 69826572574767)) (node (lf 3244383) (lf 7305604284502109274124) (lf 3244383) (lf 3244383)))) (node (node (node (lf 614411) (lf 83566776221707) (lf 828752501322055700) (lf 614411)) (node (lf 1351106279510458380) (lf 8412670144302153367576) (lf 909835988728627270) (lf 1351106279510458380)) (node (lf 132505178595533) (lf 8412697182392592056374) (lf 132505178595533) (lf 132505178595533)) (node (lf 206716307161204) (lf 8855491123045232099428) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10134659219) (lf 1053942375476805643) (lf 6494001593950499291158) (lf 10134659219)) (node (lf 135802505339063) (lf 125351036977196) (lf 135802505339063) (lf 135802505339063)) (node (lf 14698561690) (lf 1117024657037197370) (lf 14698561690) (lf 14698561690)) (node (lf 3490073) (lf 693636807732150280) (lf 3490073) (lf 3490073))) (node (node (lf 10404224882845061103626) (lf 1008922871206674443) (lf 936849887898239002) (lf 10404224882845061103626)) (node (lf 15235342531) (lf 1053942375476805684) (lf 15235342531) (lf 15235342531)) (node (lf 15504007335) (lf 125351037157448) (lf 15504007335) (lf 15504007335)) (node (lf 3506497) (lf 111063023042568) (lf 3506497) (lf 3506497))) (node (node (lf 11476967587) (lf 954846689523761176) (lf 7674737337554715590692) (lf 11476967587)) (node (lf 99740291233317385855918090) (lf 1144034160575987764) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203773485287) (lf 8855464092651374805076) (lf 140203773485287) (lf 140203773485287)) (node (lf 3359079) (lf 6272640659568023879692) (lf 3359079) (lf 3359079)))))) (node (node (node (node (node (lf 548869) (lf 3391851) (lf 7305658327697637818380) (lf 548869)) (node (lf 15235080355) (lf 1035911484024389656) (lf 8781415882289246978086) (lf 15235080355)) (node (lf 129206375243971) (lf 1117015860944044084) (lf 129206375243971) (lf 129206375243971)) (node (lf 140203773452463) (lf 9150621005030519259220) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1155085) (lf 83571944112152) (lf 828753600833699860) (lf 1155085)) (node (lf 3288719399) (lf 1008889885857857560) (lf 111063023206474) (lf 3288719399)) (node (lf 132506252353681) (lf 9371927874227233570870) (lf 132506252353681) (lf 132506252353681)) (node (lf 2039993) (lf 9372063007504822370404) (lf 2039993) (lf 2039993))) (node (node (lf 12013723795) (lf 1144014369366392843) (lf 747680007824130070) (lf 12013723795)) (node (lf 105015642742935) (lf 116553870278700) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034767) (lf 5771952192) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277083) (lf 792716001010696200) (lf 3277083) (lf 3277083))) (node (node (lf 14698111123) (lf 1080980467862077524) (lf 8781505947684724785178) (lf 14698111123)) (node (lf 42336097181763) (lf 112155286782004) (lf 42336097181763) (lf 42336097181763)) (node (lf 16577781927) (lf 1008926169741606984) (lf 16577781927) (lf 16577781927)) (node (lf 3342661) (lf 891817184522125320) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597575) (lf 3359091) (lf 882806691430170636) (lf 1597575)) (node (lf 1368103) (lf 819738698957897752) (lf 882796792738512934) (lf 1368103)) (node (lf 12248998395249496195084) (lf 1144050653250650164) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507191877809) (lf 1080987063388209238) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 81605370723245044590002182) (lf 116553870049291) (lf 855785094202769428) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 8634103130781108699160) (lf 12819226791) (lf 12819226791)) (node (lf 14698569923) (lf 9150666024534118629430) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 101165137043478) (lf 3195139) (lf 3195139))) (node (node (lf 10268876933) (lf 136348770959418) (lf 909828289865531414) (lf 10268876933)) (node (lf 1414164371814629402) (lf 1080976068271767596) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 193520556818512) (lf 1144030862041055296) (lf 193520556818512) (lf 193520556818512)) (node (lf 3309863) (lf 747685501624123400) (lf 3309863) (lf 3309863))) (node (node (lf 4228128799) (lf 136347495612427) (lf 7305658338692754096160) (lf 4228128799)) (node (lf 125908377182403) (lf 139646432968756) (lf 125908377182403) (lf 125908377182403)) (node (lf 16712081637) (lf 1053968763756265544) (lf 16712081637) (lf 16712081637)) (node (lf 3293515) (lf 5903624713299868942348) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630683653) (lf 3219847) (lf 1071933684510867468) (lf 4630683653)) (node (lf 1368229) (lf 1008889885857628184) (lf 882806693846089776) (lf 1368229)) (node (lf 7449747535) (lf 1116992771199598646) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 8855446081551400173658) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 112155286732811) (lf 7674755343157132083220) (lf 1187857)) (node (lf 1466419) (lf 123151745187884) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 136347495497786) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211529) (lf 666609712007053320) (lf 3211529) (lf 3211529))) (node (node (lf 84023517546408279781031942) (lf 136348770959424) (lf 8781559988681230073878) (lf 84023517546408279781031942)) (node (lf 96114251522628260181950494) (lf 139646433148972) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15369789603) (lf 1053967664244621376) (lf 15369789603) (lf 15369789603)) (node (lf 3309873) (lf 90166262005768) (lf 3309873) (lf 3309873))) (node (node (lf 35736342749209) (lf 1080987064931844192) (lf 1071957877122252832) (lf 35736342749209)) (node (lf 56630687899719) (lf 1035940071326974004) (lf 56630687899719) (lf 56630687899719)) (node (lf 130857656139946) (lf 1144026463994560588) (lf 130857656139946) (lf 130857656139946)) (node (lf 3490133) (lf 6272568601973985820684) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1630343) (lf 9060057099) (lf 6272613642368306118676) (lf 1630343)) (node (lf 90068884532267569981440010) (lf 1026904284635660312) (lf 882809992917844030) (lf 90068884532267569981440010)) (node (lf 53331750395977) (lf 9150539923744552026166) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798679) (lf 8855473106447699329120) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027202705) (lf 131948911951883) (lf 7305631311597431685142) (lf 14027202705)) (node (lf 30239992635415) (lf 119852807700524) (lf 30239992635415) (lf 30239992635415)) (node (lf 16644833432) (lf 1144034160575987770) (lf 16644833432) (lf 16644833432)) (node (lf 3326223) (lf 738671705165299720) (lf 3326223) (lf 3326223))) (node (node (lf 88520954929301) (lf 954875280248963148) (lf 765696605356900378) (lf 88520954929301)) (node (lf 4765294659) (lf 1080990361923141676) (lf 4765294659) (lf 4765294659)) (node (lf 61029808365607) (lf 1144026463994478664) (lf 61029808365607) (lf 61029808365607)) (node (lf 3162431) (lf 101166881308680) (lf 3162431) (lf 3162431))) (node (node (lf 1008894837821472912) (lf 1080992560946429963) (lf 7305676355290286866468) (lf 1008894837821472912)) (node (lf 1477220814650114056) (lf 125351037157428) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 110620845065368920025317422) (lf 1144030862041071700) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3408225) (lf 6125039685380314759180) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548875) (lf 3162479) (lf 828755799320117260) (lf 548875)) (node (lf 1351717) (lf 83567715975192) (lf 8781442903887011250214) (lf 1351717)) (node (lf 129207314768067) (lf 1080989262411497524) (lf 129207314768067) (lf 129207314768067)) (node (lf 9372026984762365821102) (lf 9371999948313946046548) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 13758505101) (lf 1026904284635267083) (lf 7674593213570546450452) (lf 13758505101)) (node (lf 4228243499) (lf 1143997876692238360) (lf 7674737351848366751806) (lf 4228243499)) (node (lf 8855446076609906966672) (lf 9371954895824997842998) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1720444884563640414) (lf 9372026979807314968678) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 7748434236364146507923) (lf 112155286781963) (lf 7231889371298733047830) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 125351037042732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701903) (lf 126450682888256) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211553) (lf 909809593067159560) (lf 3211553) (lf 3211553))) (node (node (lf 1319067) (lf 119855827861590) (lf 8781587012478017601562) (lf 1319067)) (node (lf 55531042021443) (lf 126450682773556) (lf 55531042021443) (lf 55531042021443)) (node (lf 127008828350631) (lf 1117012562409111624) (lf 127008828350631) (lf 127008828350631)) (node (lf 3260743) (lf 891820483057057800) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597587) (lf 3506547) (lf 101164465766412) (lf 1597587)) (node (lf 10846928735012479320070) (lf 8264961083723387158552) (lf 891803991993270310) (lf 10846928735012479320070)) (node (lf 114912724082829) (lf 1008906378532044854) (lf 114912724082829) (lf 114912724082829)) (node (lf 958563) (lf 1080989262411497558) (lf 958563) (lf 958563))) (node (node (lf 1433745) (lf 119852807585803) (lf 936849887495585812) (lf 1433745)) (node (lf 35737416622125) (lf 8855473066865280729112) (lf 35737416622125) (lf 35737416622125)) (node (lf 46734814781461) (lf 5771886650) (lf 46734814781461) (lf 46734814781461)) (node (lf 3285391) (lf 891802894025146404) (lf 3285391) (lf 3285391))) (node (node (lf 1237015) (lf 4832362507) (lf 7305766419586253045782) (lf 1237015)) (node (lf 35738356244535) (lf 1008922871206674476) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101198496) (lf 139646433148992) (lf 15101198496) (lf 15101198496)) (node (lf 3244331) (lf 882793492458504200) (lf 3244331) (lf 3244331))) (node (node (lf 6375596059) (lf 1080983766665396314) (lf 7010528447911373914144) (lf 6375596059)) (node (lf 125908377182341) (lf 119852807815220) (lf 125908377182341) (lf 125908377182341)) (node (lf 136355549855972) (lf 1080992560946430024) (lf 136355549855972) (lf 136355549855972)) (node (lf 3457357) (lf 6493920523659648335884) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221601413) (lf 3441021) (lf 6272568606372032331796) (lf 13221601413)) (node (lf 12416589989) (lf 1116976278525132824) (lf 101166881685552) (lf 12416589989)) (node (lf 6375989319) (lf 1116992771199664182) (lf 6375989319) (lf 6375989319)) (node (lf 991349) (lf 8855464095949909688410) (lf 991349) (lf 991349))) (node (node (lf 5435957261) (lf 5771788299) (lf 828747003898052630) (lf 5435957261)) (node (lf 3959873587) (lf 131948911951916) (lf 3959873587) (lf 3959873587)) (node (lf 65426780905495) (lf 1026937269984591930) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326217) (lf 738667307118723080) (lf 3326217) (lf 3326217))) (node (node (lf 6715326495144419672198) (lf 116557292929096) (lf 7231844337501482516506) (lf 6715326495144419672198)) (node (lf 139650796011694) (lf 1080983764853276716) (lf 139650796011694) (lf 139650796011694)) (node (lf 15772442787) (lf 1080990361923141696) (lf 15772442787) (lf 15772442787)) (node (lf 3473717) (lf 855775192826560520) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293649) (lf 1144037459715145824) (lf 882793494203629600) (lf 53330676293649)) (node (lf 98531217821735768226848774) (lf 1144026463994478644) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1957999) (lf 8855464088253328293964) (lf 1957999) (lf 1957999)) (node (lf 3424599) (lf 7231799293808627335180) (lf 3424599) (lf 3424599)))) (node (node (node (lf 79791760533807327459983364) (lf 9060401163) (lf 7305631310497920057364) (lf 79791760533807327459983364)) (node (lf 128654337392778) (lf 7822338305145354944536) (lf 104465953439806) (lf 128654337392778)) (node (lf 53331750363153) (lf 1026920777310191670) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114800375) (lf 9150666047623862812768) (lf 17114800375) (lf 17114800375))) (node (node (lf 1812111379) (lf 139646432870411) (lf 6272631657866327261206) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 136347495383084) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 1144037459110920250) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277077) (lf 101165002031112) (lf 3277077) (lf 3277077))) (node (node (lf 12416393367) (lf 1026932874287022156) (lf 7674638252865355120666) (lf 12416393367)) (node (lf 6644359235) (lf 1144042956669141036) (lf 6644359235) (lf 6644359235)) (node (lf 13208400242012121219142) (lf 1035944469373550664) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3309887) (lf 909823886718533640) (lf 3309887) (lf 3309887))) (node (node (lf 3422855203) (lf 1117024658043895920) (lf 882806693040783396) (lf 3422855203)) (node (lf 50033081294923) (lf 136347495612468) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507192090855) (lf 9150566961834990714964) (lf 132507192090855) (lf 132507192090855)) (node (lf 3162467) (lf 7305631306099873546252) (lf 3162467) (lf 3162467))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342703) (lf 765688908775505932) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 981868287690702872) (lf 909828290939273254) (lf 55528894341157)) (node (lf 8634058123378647646346) (lf 1080990361923141684) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 62129856716849) (lf 1008926169741606998) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 253969) (lf 1080947480969019403) (lf 7231889370199221420052) (lf 253969)) (node (lf 7449600047) (lf 8855419023669752184856) (lf 936856480941473860) (lf 7449600047)) (node (lf 5839167571) (lf 9371972910223507357750) (lf 5839167571) (lf 5839167571)) (node (lf 140204310388927) (lf 9372063014101892137072) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 29138736029701) (lf 123154631229498) (lf 7231916392896497319958) (lf 29138736029701)) (node (lf 12416639129) (lf 136347495497772) (lf 12416639129) (lf 12416639129)) (node (lf 69825364418639) (lf 112155958018112) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178789) (lf 720660604922314760) (lf 3178789) (lf 3178789))) (node (node (lf 10805747853) (lf 125353654517846) (lf 828752502127362080) (lf 10805747853)) (node (lf 55531042054213) (lf 4832362548) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805189808295) (lf 1080987063388209224) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408201) (lf 909835981346619400) (lf 3408201) (lf 3408201)))) (node (node (node (lf 872488965) (lf 3375481) (lf 7674701295563557027852) (lf 872488965)) (node (lf 12282290339) (lf 8855256894083166552088) (lf 828759099868315690) (lf 12282290339)) (node (lf 936861435992506508) (lf 1116992771199549494) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 974899) (lf 1144040757645852758) (lf 974899) (lf 974899))) (node (node (lf 1695883) (lf 136347495268359) (lf 7453367392674450538516) (lf 1695883)) (node (lf 62125695672337) (lf 9150666008041444212760) (lf 62125695672337) (lf 62125695672337)) (node (lf 1531287650685190164) (lf 131948912050234) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3350935) (lf 101166881873968) (lf 3350935) (lf 3350935))) (node (node (lf 47830836387863) (lf 119852807749643) (lf 7674728322658879438870) (lf 47830836387863)) (node (lf 35738356211759) (lf 1117009263874179116) (lf 35738356211759) (lf 35738356211759)) (node (lf 6778806307) (lf 1080983764853276736) (lf 6778806307) (lf 6778806307)) (node (lf 3391789) (lf 87967238717448) (lf 3391789) (lf 3391789))) (node (node (lf 10805829787) (lf 1144034161448697946) (lf 7305703374689027883040) (lf 10805829787)) (node (lf 1026937276495052932) (lf 128649974579252) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1630363545429098538) (lf 1144046255204073544) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3244369) (lf 7305577262904345001996) (lf 3244369) (lf 3244369)))) (node (node (node (lf 882795696851353733) (lf 3359103) (lf 7305586274501646270484) (lf 882795696851353733)) (node (lf 101166882275492) (lf 1026904284635594776) (lf 7453367408067613327408) (lf 101166882275492)) (node (lf 14027448519) (lf 8633995060882726027318) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 9150639022727563657306) (lf 2023543) (lf 2023543))) (node (node (lf 3288604689) (lf 125351036878859) (lf 7674539171474529533974) (lf 3288604689)) (node (lf 100067571941522) (lf 100059853537324) (lf 100067571941522) (lf 100067571941522)) (node (lf 12618104422856248573974) (lf 123151745466426) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3260685) (lf 101164465094664) (lf 3260685) (lf 3260685))) (node (node (lf 819742003734659206) (lf 123154362794056) (lf 6494001596149522546714) (lf 819742003734659206)) (node (lf 1144019320927797406) (lf 1080987063388209196) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1603345245797105732) (lf 1117024657037197376) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3424567) (lf 936839987327189000) (lf 3424567) (lf 3424567))) (node (node (lf 87046201075363972919787536) (lf 1080989262411497479) (lf 891800693458386976) (lf 87046201075363972919787536)) (node (lf 126457193447558) (lf 1026937269984591924) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129856897103) (lf 9150639015030982262860) (lf 62129856897103) (lf 62129856897103)) (node (lf 3440987) (lf 6125012663782550487052) (lf 3440987) (lf 3440987)))) (node (node (node (lf 106507) (lf 83571943768088) (lf 6125057704176870785044) (lf 106507)) (node (lf 24741897609229) (lf 8855355973274968883224) (lf 936856486981271620) (lf 24741897609229)) (node (lf 101553901350691461298487312) (lf 1116992771199778870) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17114783927) (lf 8855473108646722584676) (lf 17114783927) (lf 17114783927))) (node (node (lf 3422740499) (lf 1008906381149601846) (lf 7305649325995941199894) (lf 3422740499)) (node (lf 105015777091763) (lf 5771886636) (lf 105015777091763) (lf 105015777091763)) (node (lf 1558295504352788506) (lf 1117019159478976570) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277079) (lf 936830091722391560) (lf 3277079) (lf 3277079))) (node (node (lf 828750302635278484) (lf 1117004865827602439) (lf 882806692369694746) (lf 828750302635278484)) (node (lf 15235326147) (lf 100059853537332) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012120989734) (lf 1144030862041055304) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3408193) (lf 104465953177608) (lf 3408193) (lf 3408193))) (node (node (lf 6644097059) (lf 819738698689380376) (lf 7305766427282834440228) (lf 6644097059)) (node (lf 58829979639883) (lf 1035947767908483124) (lf 58829979639883) (lf 58829979639883)) (node (lf 140203907735783) (lf 9150593983432754987092) (lf 140203907735783) (lf 140203907735783)) (node (lf 3457381) (lf 6125057699778824273932) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1335429) (lf 3457393) (lf 7305703363693911605260) (lf 1335429)) (node (lf 10773348927598900822020) (lf 1053925882802372632) (lf 7305766428382346068006) (lf 10773348927598900822020)) (node (lf 44535388921869) (lf 1117021358502264884) (lf 44535388921869) (lf 44535388921869)) (node (lf 1657386792661942320) (lf 1117012562409111638) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 647179) (lf 3892674571) (lf 7305703368091958116372) (lf 647179)) (node (lf 16040468655) (lf 8486511163792654336024) (lf 16040468655) (lf 16040468655)) (node (lf 6107586627) (lf 9371981917422762115126) (lf 6107586627) (lf 6107586627)) (node (lf 17114710206) (lf 666609718516678668) (lf 17114710206) (lf 17114710206))) (node (node (lf 10182981044251920580612) (lf 131948912001035) (lf 8781442895090918227990) (lf 10182981044251920580612)) (node (lf 136351858475160) (lf 981896874993221676) (lf 136351858475160) (lf 136351858475160)) (node (lf 105785658228184424395685918) (lf 1026937269984591936) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162407) (lf 909811792090447880) (lf 3162407) (lf 3162407))) (node (node (lf 87971266199692) (lf 131950455947350) (lf 6272640670563140157472) (lf 87971266199692)) (node (lf 97926681079912863791333380) (lf 126450682822708) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892581) (lf 1053967664244621384) (lf 1892581) (lf 1892581)) (node (lf 3162443) (lf 1071967769371164680) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409392645) (lf 3473785) (lf 8781532961585907662860) (lf 1409392645)) (node (lf 15503646887) (lf 83567716024344) (lf 101166479032362) (lf 15503646887)) (node (lf 1695823) (lf 1008906378532094006) (lf 1695823) (lf 1695823)) (node (lf 13651122103079349665842) (lf 1144046255204073558) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1433759) (lf 3892740107) (lf 7453376399873705295892) (lf 1433759)) (node (lf 11216124835161333678096) (lf 4832264236) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14295802005) (lf 123151745351738) (lf 14295802005) (lf 14295802005)) (node (lf 3514795) (lf 909831586185822270) (lf 3514795) (lf 3514795))) (node (node (lf 84022336846697872777953286) (lf 128649974513675) (lf 7674737329858134196246) (lf 84022336846697872777953286)) (node (lf 69823350956063) (lf 125351037157420) (lf 69823350956063) (lf 69823350956063)) (node (lf 106993846205060452603936802) (lf 1035951066443415616) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 3178801) (lf 101166075904008) (lf 3178801) (lf 3178801))) (node (node (lf 12819095707) (lf 1035951066443415559) (lf 882806692772347936) (lf 12819095707)) (node (lf 47833655337027) (lf 954875276826345524) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407411962027) (lf 9150539935839179931724) (lf 131407411962027) (lf 131407411962027)) (node (lf 3375445) (lf 8781316788803793485836) (lf 3375445) (lf 3375445)))) (node (node (node (lf 319495) (lf 3473791) (lf 8781325800401094754324) (lf 319495)) (node (lf 58827831877675) (lf 1143997876692058136) (lf 7453376415266868084784) (lf 58827831877675)) (node (lf 16040714439) (lf 8412670160794827784246) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 9372063002007264231514) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456909) (lf 128651921014836) (lf 6493974572352735019030) (lf 11879456909)) (node (lf 1387172460461703188) (lf 1144014369366392876) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16711950489) (lf 1008926169741606970) (lf 16711950489) (lf 16711950489)) (node (lf 3211535) (lf 936825693675814920) (lf 3211535) (lf 3211535))) (node (node (lf 18143619768329) (lf 136348502523976) (lf 747682206847385626) (lf 18143619768329)) (node (lf 1441187619047604256) (lf 1080989262411497516) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369789637) (lf 1026932871938015304) (lf 15369789637) (lf 15369789637)) (node (lf 3391803) (lf 882798990016725000) (lf 3391803) (lf 3391803))) (node (node (lf 123705863954585) (lf 1144039658134208523) (lf 828753601907441700) (lf 123705863954585)) (node (lf 40136939708425) (lf 1117009263874179124) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324327) (lf 1026937269984608340) (lf 69826438324327) (lf 69826438324327)) (node (lf 3277151) (lf 7453178237092054122508) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1155211) (lf 83571943931928) (lf 7305649324896429572116) (lf 1155211)) (node (lf 1351104630041640972) (lf 8486457120597125791768) (lf 936857586492899398) (lf 1351104630041640972)) (node (lf 132506252353743) (lf 8486484158687564480566) (lf 132506252353743) (lf 132506252353743)) (node (lf 206716307161204) (lf 9150639028225121796196) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10403094675) (lf 1080963975187660854) (lf 828753600967917590) (lf 10403094675)) (node (lf 101717107859607) (lf 126450682822700) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698496154) (lf 1144046255204073530) (lf 14698496154) (lf 14698496154)) (node (lf 3522841) (lf 720658405899026440) (lf 3522841) (lf 3522841))) (node (node (lf 10404368998033136959498) (lf 1026937272333533268) (lf 101165405290522) (lf 10404368998033136959498)) (node (lf 14161633475) (lf 1080963973643681844) (lf 14161633475) (lf 14161633475)) (node (lf 16577847527) (lf 126450683002952) (lf 16577847527) (lf 16577847527)) (node (lf 3522881) (lf 114361557975048) (lf 3522881) (lf 3522881))) (node (node (lf 12013838499) (lf 83568655433752) (lf 891802892481642532) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 1026943867054456884) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407411994831) (lf 9150611997831264501844) (lf 131407411994831) (lf 131407411994831)) (node (lf 3408231) (lf 6494001588452941152268) (lf 3408231) (lf 3408231)))))))
set_option maxRecDepth 524288 in
private def p37072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b743708845106a1b143c69405079510660428418a80f0f8c2395401835a01e4a005405800e01c2a01c2e926bd500607a82e9273d4ffe33592c6a7fb00dc04653fb8ace4b1a9fbc44100b60dac9fb53f980b64fde1f083cca7eb1ecc23a53a7851a4e9a9aad355014d1b9e37380a6a7e71a341a353f1814e1b7442286c500e14fbe02d815f02814fb62d983fea5bb149496e53eb8d921eda9f4c6dd014d4f9e346835909de34ea9a7d34f04611db63b680a690532134414863ea7cb022436cc6d90e4d4f7e02d93dea7c71b243a153e181a201ce02d8072a7bf00ec03653dd82be0344143935ea7b7016c9a353d986b20afa9bdc52508f14d7e02d937b0fc21c9c1178011000a4d7a9bdc05b0d9a1be49bd5373a6e608ca1a2c68d06891db637188130ed91aa600b80a70d521a9a399c7e10e6509c60418270a7af030c2484785906a1e123c9c7730f251c263f08708a6df4dbc05346df8dbe029a357c321014e1abc0be52dd814e11e496e86dca7ab4e8c0e853d380b60324044806f27a31b2436a53cf81ea04fa9e6c49b0a0a13d29e5c29d06a54f2619a835aa78f216c3afc84d0ebd1cc64098730a78b06fc1538352a7871ef43b986daa7831ccc36cc7e10db14efe41d87788d671acc3de53bd8fc21ac233fc67f10971a2441c884d10954e6e32a939a8fab21343ea483b907a20ea372c6e5014d4eee3e887ed10c11f0642687c0a7730b2c16f532f86b61d76997875ca76f120431553b585960b7632a82dca767198c2868692a763193c32c867ea75f1a0463953ad859e0d0c19346eb8dd6211c36353ab88b203129cdc2cb27354ea6132872d814e1aa4396472b908a1caa9d3c0a726e64d2a9d2c8350e454e8e38886c9906a1b229cac05f27294e860af81d0a73f01740539375028d4e7639f82bea7370b749918326a73321643ae539781ca14b40f35395807201b2369c8470da54d269a482bca58f18fc34492c7104d4e4e99b8692a683193c9a053918ab24d5e31f93570fe14e3e9748558a71b211c3965373a6e61c8a9c5c05f27014e260d19387814e022c9b7c6dd108a1b4235bc7930d67029c35b86e68d4b1c7c39386a50d661b143c8936ea70b1b84053536fa6de01c29c1c8350f194e060f98230a6ff0dac26583d0a6fb03140148150a6f701b4001813e8e831b4c4238740a6f3021422a80c4a6ef4dd40535371a6e2029a37ac8350de94dd637a9373906a1b829b8c6e325e204fa3a3c6b30e8d4dbe00383cc8de32114378536d80ba00ec068815f268f01b405393470d894dae4098706a6b74d6c38f5369835604fa9b3c8450e3d1c0e423870284e307f41384789908a1e22357c7030d53211c36f400982fe1c0c38386a90d5e1b7c3d280a700120fe29b2c70710261e929b1c70d03a54d569aa86e4a6c31c7c422870c8def1bdc4098724a6bf04fc036935d8de24d6e42286c4a6b3211c375535790b2209a9a6c08326994d5611793538d661c9a9a8c5350b6a4cd699a8804900f2134403534f8e4e029c35986e4a69b0a8c1364189810206229a5c1f3045d0626082818885770aec9a4c0a70e7e4d1e42286dc903f186c35ec6bd103d1b0e32c86c30d214d1699b8690a687118421a4351810206221a7c351017e0d3a3adc0c106a51b06360875aa6474c8c3ae4207840a081c3264857a666149a16dc111041e0b6a361c8570d8620dc33e5341a66e4c5299fc08f08794cf632d867ca62b196434952cba62a1d723a5c84d0e951aee41d86bb0ef20d6a427c84f25954cee329849709654ce633383c709a14cde42b93358d8621264248688a6671ae43f35331840200ca997c6c30ee94cb63328692a65707341ae53298eea1d4e42c87528f871f0c35d9327909e1a223a6c74d06ba1aec3bc532590ae4c8e42c8748a6430b7c973c68925ce1d3298fc35d263b1ddc35cc6b910961a2294ec5d5078e4a7298dc13905e120ae415863ea63320f43e146fd8cde1a6a35fc6bf0df94c5e3df87d390b21f4a98ac859106d4c4e35d875705e14c4626887bf0f9721643e5530fa6161932986c83d0e994c2e016802f0aa14c26335813909a54c1e151826883970ae40e58362a60b0a841355303875210d2980c40908694bfe347861910ae216440c52fd8a4e124e41d883d0fd1122624480b109254bee332833b05dd4be6329849709614bde00e802f07654bd60fe8268a5af0de496b4767908a1d9a1e9c06707a54bce3c792f190261bda977c3d50af715ec2c2864ca5db02dc05e8032a5d719442ae92e98d121fd4973c83d109d08060ff82010c994b96033845b07a54b8e343817509d14b8608184aa8fb321143ec52df88e61e2496ec8450f654b6e33786750b5d4b6614f8610a5af021422d8410a5a302141b992d0a5ab019c1b883d4a5a7115c24852d1885a115420852cf88ae0f4a966c68906b6212c4268776a597193c34452c989e61a243e992c790b22122962c2a504d94b0e1018268a5830fd42dc52bf8c9e19fc2ac92bd90721fce42687f2a57709ec95cc6890e76208442852b787ea13da95ac59525514ace42c88568d03193c32e8680a563193c32f8680894b128c2528032a55f193c340863705b94ab615a8620a5570b3c1978324a553080c1508242a54f1414952c49b09e54a8e233929ea5430ad413d467d8c9e19f26e5c46908da372a94fc3c707c9) (ReplayFast.packedGroup 6 0xc84396535ba6b608c2a53d3ed076552962fc8698a94714140e954a183d64f7ca4fd35b045d527622287eca937018c0e080c4a93300dc1f1842300de525e9e8808aa6c71bc49b154958be21722a49c28d03e601ec02f9385274a5132a40d3a52901506e031941aa923106c045548f8a66156aa46c0c9006e01b2a45c0c30915522619081ad02f94f760f6826527ba0872a43c367079517ce2f980c4893f0704031849ea90b0544a41c02f07a552061729368a8ff074c045947d8da61c3aa3dd3ed076d51e618483030c9951de2a185caa8eb1bb436a547383824e52a38c0fd02d205429d1d3a303a54f0613b93c0a8df0b2c192546d88ae5172a35c423011551a60b58154a8cf1ba4386811d03a2519616e874b0eee0d6a356c14125e21ab2a31c45709155186167832728bf4e64424545d86e20f4aa2dc68709c951662658146a8af1fb49b153f58fda4fd2a2ac2ab0c21514e3f085e8a88351041a65451a5ce0b72a27c11f0dde1ab2a26c22f28970b941a6544983820552a23c201044951163648070a8871ad43a4544185561a62a1fc367079950f622b83daa87703f40a754358f6611caa0fd2e90ab550562b083b6a8231f44413540b8d9201b2a03c1a300724e02a02c6c10c7d5006070843301254ff62b093f986e20eda177c2ef0d721d529e0c04103da02249e08264a7df4d7403653ed86ee0dd432653e9835e1fb29f2c06d26ba4d2a9eec71b0e5d4f663f58526a7ab039424553d3884a4ee63d8882ea72b03f40a8538982be4d2a18ad3a5045d0c3618686450629029e06d80a6801301f4004537f80ee4f929b7c07726dd4d3e02f934ea6e7017c9b9537b81964e22977c06725dd4db606d941090b31124a0546a580c21a9242ac1a526d91dbe147876e90a70354a034851888a4dea426c28927b1211e03e93ec908b0a4ca00483d88964dfa41ac07727a520ce0d2941e9063019ca0a482b834a4fba410c1a527b9205e22193f8902b01dc9fe407180b601c2036c05b00d901be02d806e8ab719442ad417d80f205f2117c05f045d023603b808c84cb01ec132417f80f205fa0c1c07903050f3603083cc811301dc04443fb80fa0fea1e5c06107950f4603083d0879f01841e7418180f2060211ac05f046908ce02f8232828f01740a3414180ba05020a1c05d0285051602e8144827f017409f43f980fa0fe21fec07d07f9022e03b808a902711ac21242e18caa0b8216fc65505bd0b8e32a82e2896f194c25b44b58ca612d2259c6530965099e03d826687ff01f41ff46838c9e1a0a258c65309611576328855c8aaf19442ab45598ca21562407c83d1055200641e88008f9f20f43e74799907a1e623abc83d0ead1fd641e87f48f5721343d54737909a1cda355c8350d551c6e41a871a8ddb20d4376466d908a19b229fc8450a7d1fb642293e88d472114351479f908a203a3c0c8450f3d1dfe3c0877e8ecb1e043b247518f021d4239ec7810e791bfe3c086fe8fd71fb43f547d18fda1f423e3c7ed0f8d1ec63f687b08f3b1fb43ce480b9042202a401c82110051ebe41087ae8f3720843cd47f790421fda35ac8590d69201642c88048ffb21643fe47738ee6205a3f1c7730fc51ef63b987bc8f0f1dcc3c347e18fc2205238ec7e10e391f7e40987de8e27204c38946a7908e1a9a3c1c8470f051c6642387188d132154344482f90a61a22416c8510d1119b6419866c8c7f20c431f4827905e18fa3f7c82d0c7d1ad6413863e8a7f1fbc29f40178d6a005a358c6b1002d1ab635680168d571aac00b46a78d4e005a351c6a3002d4e06068805b27a94da602f9404a69703d402e9368a60f068ca1a53058caa4ee297ac08326094b960419306a59f020c97a52c380ce4b3a208c0850821024e03f8092a56b019495a4413810a104a20bc085082d090e032824284d3020c134426b810609aa136c08304d94aa604192c284df020c137414f80c6053a0abc06302ad0546031815087af019c1eb43d980ce0f6238fc37925c91c0603292a8893f0aac9d5432381ae068c0f98079050e017c077816100724e5436288450d461c0438f8017286a05fc9c0934b0a76127c19194398cd24b1aa1bc15928614f569ea806ca86b01e4077817ca8671534019543181fa054e0318152a85f1d3c39dc8210e7550b60699394a79f06e40aac06302a91dbe03d81ad06421dbc0be476d835a017c17493ce8dbb15841da40a7814e111429286dd108a1c343d981d7056a11da1eac023005e0f52289c5150a261db41a3542b8c4650a6296849087b7019c1ed542781ca12423b7c70704cd1dae34384e68e6317c434f47078e621c1a393c7e10edd1c2638487268e470d1c39188350ed51ea63b987a8a84b211438053e5850e03349a5827527c9508e22c8438a84301dc0668279008202229dec017277a1c9aa0fc0ed02b604fa1dcc02f0771507616592c6a83706e406254198296043a396c72d04cd4b1604192c4a82f146c33193448463017c11840a781b6111405346e38dc6029aa0ac0e708ae03129b7d36f0119504e16080c48ddf204c377541187c2185c23a540f86b20742a06c7890d89502e02d807d0d6e4fdaa04c8250f021dfc1b153ed86d64fb29b9d373014d5016146934a8f43211c3d04415810a10529bac05b014e1b7442286c500e200149a7478d814e4dd40a046e1814e)) (q (ReplayFast.packedGroup 6 0xa1c3c85657850e4d3a352c6a504614ca6994835cacab07acb29c2950461511623994450f6d594697683daac9f117c1ed564da34e0f848d4564b886259261b98410ac8f19dc34d5645851603349c247a787f6179c3f087a6ac8713bc0c153f3836a0a5c9f95641835603d40a3563f80ba06cc372563d87021932b1dc0ab01520dcc029803282cf059c0a84235851a08d2b1cc3af00a2158ab1bc45d0b7a0e042095635a9de14ba86cd0d9087158ce4028748ac6305e4193537d80c64df2b17c5f72c5b19d434c5535872e54d425a86390c7a156caf082deaa6b1f143e487f70ea254d2b15c63b05c158a61cb96278a6a155ab12c3930aad588e1cb9528895f18e4257855aac43150ca3b953f0b89587e204843aac3b14cc2ab84250f621fe2b0dc82d0f5e10aaa9cc5352a7216d2b0cc50909e54ee69dc8812ac2f174429c85b4877300741dc561586760d72b09d27b1f060f7c94151eb8caa47aab08cf4d24260f7c90a560fa40a485c2d9921cac1b1fd440e560b8a6a1564a95d52b0ff54d6e9ad8070ac13021403f8438ac0f19a429c92c6ac0b0cb434d560384f2403ab00c7e71d761ae2affc4690c3157f62998651258d57ee14687ecabf311b4ae555f78c461242afac46b10ad57ce99985288f871f0c99d51519fb609dc8a855f1a5661a42af7c39b0aad57b641395eb8f8e12c2af4c5cf0d21579e33e95e5ab4620e2af1c5592bc31fdc3a755df85920b7a9ced4cf27390fce98693b487df0fbc1f986a8abbb09dc139901ca3d74b9c9da4ffb9ff609d48f555db810a020427f55d987ea16d2aebc4990965573e04280812b9d4c6e335931aabab14d412f83f50b75574e16f95d18ea21f22ae7c4a10a0157362bc864cab9720b4ae4c6bd0c31571e12f832b0b6e57164058762903f207c41655c3905a57063fb8556ab7f202c2db55bda66a16daaddc82d0d7a1872adcc08501065252adbc5350ab156d632f95b4a6274c4c42e55a78ea2569aadac2f10cfa1b0442155b3892210e2ad8c2cb264156be197931eab5b1af441655ab89325406a809326ab531f0c25855a7908619f235bc6b7079556960278092ab47195435c55a184be21249cc8324ab3f0824105864cab3b017c0f586a2ab3711341b5856b07a1566603e844b0fd9565e14981b52709565606680d71d99564e025959181be024aac7c5b104d556363308690ab17038cac4c1bb0189561e22f83d8ab0b18a422b848cab07470492492692b0306ecab543c981ea06ac02e86df270a4e7c35393a5079208d2957c35d0eee1de43a5883b255d4af62ae92bd0cf925be29a855a929756044a5839712dd56061cd839112b155fe327884b256155f615a92ccaaf7186cabcc6bd107d52fea5f83ca85eb039406e8fba85db0bb431b82f4aaef0a1c1459090aaeb00dc20f808aaae713bc1fc54c384ea530aab8c051025955be9b586d7011555b60d580f502f955ae14e834ca21309248845569a8161b52ab3d3d10111559604182a30189558e07680f51f4955860858350aabf1a9c363478d80ba1e32aaec0550065556e33c864caab30da41b3925eaaaf0a140f6827304c91d063a082bc857f185c15f5555837a04140ab553d88b654f29bbc1a526ee0512aa9c1bf05460d32aa8d30d0ef1553e246852eaa9b4acc347554b8a661562aa4c7fd0fe14e462999390aa8f1fac43055458ba61a42aa1c6551091550619a86890eca0ca2a9fc2a5259d123e070848eaa7b0de41ed553b8ca620b2a9cc5570fea2022a9bc7c3096d54d6170863b0ab50eee32a882c87630ec401083baaa6720b435e8620aa630384049552f809e10c41b983b2aa5b0b24a95c75105b954a63e087f30aae18e42585527892e1f04258552589421302a91c3350651548603b807b29d5547e1d484c0aa3b212440285b8aa370b2419d82f0aa3320b440585baaa2f0ea42b155158ec24c3498255138cb25446327867eaa1f174c2dc550d8a861712a85c40909f554263e0850d2a0f1f9c293550580f201f4a6984992a071f5ca80d319096553fe41c867ca9fb04ac26054fb8a8e151401954f988c2149aa7bc4a109f553d632184faa9e717ec2fc80c529de121c29754f18cba19f49df835ca9df078c0ee80c4a9db071429754eb856a09f2a74c73b0ec5246e1c2843491b7246ca74865511b553a603c807b10924e6419582cb11b5539e32a884905964e6419554e58cba19faa71c2cb065553863288848a9b301f403b94d8a9bf01f403d94d4a9bb193ca6dc6570cfd53662358428a9af20ec33e54d58a6a16eaa69c49909ed1e4602f879127064d4ca68d385001a08c2a67c07d089a1fb2a66c07f01ba0312a65c5710fdf200c3f7518586420d1a86cc41508320dcc21e50d1a1a206aca6550d1a1b243440d99184a1b306c40d681b521b1532e0d781ad226553261e694c7a81a01c2979c05d099620f49798146a98b15242e254c3819a1084021936ea98300f41ef83cd297f503403754bda97a3ccc0648ff0a97b03440658edca977116430654b98c4a0b12a3ec08928fa074aa5bc359034e4e02a5ac1b105d204faa59c0cf0086108c04653bda77a08c29aac07900be0a4c0d69354a96306ec0f354af83820542a19c54f286516462b283d88b17162c2c8864ca95b0a7416254ab8cee1a62a54c37d06f61932357c07b051e1aba396c07b051e) (q (ReplayFast.packedGroup 6 0x2764751508180f24dea274c03b129e05cc27496bf00ca018c84190812bee18a4b3f91d1234a46d48728451052a07ac069819d1246064c7f682e5229e01dc1e45083817a02ac2489081a0be473283ac06700c6016483a8fd122324dfc888507581a2057c41093e522d941c61499402a09f168c24849e5a5fa2792751c13b209e019c7518856a0cf10bc7db504fa12a04ec1ef86d9219522d612990808f4f095485146d9817a02ac24584912bee22d40329089217a15ac14a84510836185405d80250db242dc1b587a70b6216cc13590968db301948448629213a034c85e8295083602ec012842f1f6a09a484b827527161b6440a48b5883618a430a842d086622d4827905f82ea59fa45ac065210a3eac0329091211a02ec01282690b92420c13a85b31169413e0318059209e417c852907521923efc069828702be069403e844920b300dc9a3504f80c60164228904f297a41c482c90a11f72057c0d28077006e42b2827c56b052a114405d806300b2009403e836b0f4e16c42d9826b209e3eb48499067006e03240af81a5215b01b43649644a12b04ec05e80bb0156019c03280252d9e42bc85590870922122c1ef8615083642a421695f7215a42cc224836b052a15ac3d385b10b6609ac84a56cfad9e5b560b8967ead9f253c03196cf02b259ac1ef84e9097e5b4e89196d182be46fa97ed2fd0d055b3e4a784e1097e019c09d96592bee584c05e80ab091649e4b66c41b00ce0194031805907be00f490a912523820a5406881a500da1b1436394cf0da649f4217808b2051596693f941587be49da8ffc02700325052377d659001e0f4209dc94f00ce04ec3778f7b2d2a47fc85596cb897e13828ffc6ef00ce04ec7bd8063224a11bc4a7815d007203b48ff96c98d8e5b1e9ac969d823e513e25684e0a6ef00e404551ff80ce3dec01c8063224a057403646ef8276019c03191410276276403386ef218527be01b88e5aad2022a377c94f08de04ec47296c509c212b40ac80ed00ca019c9178039023e1bbc36593df285a47fc127926293b305ccb6249878c7a18dc26849739132221c32e8683107220dc3a587cb10f60b7c31e84d09283019c03190e702ba41ba47fc4090b8923a6174829326ed239609d887580ce3e6a09dc46d129e0f7447489ef0d0620e43e0813b130e4be44cf413bad3a119c23688e912e612b44a789ef07ba0f8403196c502ea267c7ca83a904aa0c5c4a088e511fe04ec78382c92b6a0d6477f413b91d211b44a783bf13de1a0c41c874b02b211b443a805913b20c5c47288ff059204ec16f82dd008a084ca2756c5929e139ab61c1eb2cad5b064a784e0ad7f05cc25f84e8ad7b05d40f356bb8cb219fa474c3dd07c223a47ca56b982e6139ab5bc36b07f15ad605c802306a15ace24c84b10f7e1f4c9cc84f5260e0744b58c33106495abe37a8144ad5b1404b55c195087123a6013801911d216a41db4e99817602e41aa49f584aa18aa491c129063d23a6b4e83e108c2253c12a82530b4616a4315892311d227a632789db90961a0a474c8b911d2085c4ed4923804a02ec1348f3b00ca3ce42e78e991072216c341892313ca22e412f856d13d21a3c2f889f49d333a6435c497192d20f1c4b856a985d24dc2af2d5e50d055a9e10b855cad3b0f741f08f79097e119c237894f2d3a5a9605c80ab02b2079cb44569d80c63c2477780ed095a139c0bb819b1dae00fca3ac08b28ea047ab4dc07700fa21b476b84311ef959c6437878caccb018c78481ab034a3c6c0c78f2a92c70a541438f830c4a3d9a4a7c0b90156274c343894f12c613740f3966507c20f747bc84bf2d125a4c2d09668accb1374343966b2d39258e03380270032258c7bd96652d29258e013801907c20f74b4d495dad2a3dea4abc7f30f99250649d846d1281253e34286872ce2220c4ab84dd129e254cb5287f9104616942d685ab12c62572b38c0b9015605640f386872ce24712a64c015000a5322b52c0630f8e1fac99d8529022207140bb56a3807a01bc1cf87830d8d5a86299855692c72564032895b2a96083c12b82ad0c36173c2ea869912c55a7e1f19134ad3b16b4b498882ad3759947bc569980ce5a641f083e321695a660338ef307ba3bc2b44c0632d115a5e3319392826304d409886a8ad2b0f841f19272ad27222c2368894845b4f7c362822d0fd951961649464a9830d9ca605691aa56552a9f1d3e305795a3e3c1839cad1b198497fc5d525fd5a26b4296891dde018cb45c15b1e115a2603196851e555a1e011801902595a16b42815f02c2414ab42d06b02ba4382b41c15d2251274e34389d302b2018cb3f96819f0244ac0af91c4acff02e405581e6acfb05740af9072acf7018c7898f3702b63be2b3ccf812256057485849d38d0e019490d89d30d0e019c94495f7250215ac94649d38d0e02f405589d311261684248928893a71a1c26e80bd0156009c00c9289092216842d3895b130a274c1db839724f159de34993d910c159d61ad96738efe218ab38c95711060734496566f82be058482d46eb823e1bac036566daba24c12b35c06700c644947bd815f238159a64498883078e221ab33c06322523dfc0af91c2accb16ac1db56638cce504499c56618a4e1f2c3f255f7817a02acafb565f82324ceab2ec6cb0f1e0f841e5800700dd596e9ae8144acb3) (ReplayFast.packedGroup 6 0x9c00c90c920de057c05383b520ba1584438885520fd029e033806320ae3bcc0af909f0366035402c841b014e3edc21890bf09f6566425086c523fe4f7c83f40a780ce018c82b8ef302be427c0d9844501aa016403b803726de029c84c50c98d0e05d427284b9217b063c27e50bb83d608ba84fc06500ce422c143909984aa427a835c0bd00ce01dc03e8fb72c9642fa761cec31359418612f92aa93df17542b749b1935a13a44d88ec300ce14b42918063004e006482b906f036627bc1d984db09b2019c779806320ae057c0688065211602ec01281d304d20c7c3889481213127be0338ef300c6415c0af80d10366148c20d84331f6e00dca3f49b189d226b403380bd0156122c761842d217e432425c84fb086627bc230838520c226c43418ea307c9418603384ef2d6a41824f7c4dd2d6a59fc0cf49ad817a02ac0338027003242ec83583b3076e106c21989ad20524bf40338f7b019214b4b3589ee935b42ec013801920d60ecc21684e900c626b47778f091efa132c0c98f1b09fe5b8a4d6d6672176009c00c906b076610b41db84e900c65b6485e83c70996064c89390cf09fe13bc2cf89acadb302f405592fca17b0e14b4384df12f242f44d25667a176009c00c906b076610cc20d84e9017a02ac032806300b2414c8438fb10366132c01b80c923fe41f41e2909b0c52124429681772d12221a835d0bb09d202f4055806700ca018c25f8eef2156414c84384cb2cce41ac29684912cfe18a40ac96e12135599e03190531dde07140af8177110d42ee03390bb097e4a5e77790ab07c242ba85dc4e900ca018c02c90bb089e5b648578f7f225248640d984cb23fe4a5c8f99667238600ec068806d0d8a1e2437881451056002c009822d07a15b6627490bb07c23bbc94b8f2b0a4a14bc03196d91e1142ee2748067215649fc94b91c10a4a42ea94bc171252d42ee0338f7b2cd642ec8e056e389de263ab70c44f00b206cc265886f2dbf034c14387ed0f1a1b14001806cadbb019477480671de6009c00c84810c460ed477d859b0ad6266ab6dc5252db3132c4c956d78ad65952b67c1f3269d5b2e10b82e32d8b57842ae55a784f2569c1e256c1851a4e2ab5fc0d300ce01948f09007007659f613c95691029569e43b8137115555de00c9530878b0a1c0f5827926de02341e286d5274a08c28a7c065050e0a147a44ef9817600941348ef91d9e09cc7694ef984ea09e479d497f84ee3d6a274cef909d23e044bf82551ee53d96172807726e525fe343817300ca3d6405d8059004a4a5c7ca831f033a0b94770826900864dfc7b249678d0e05cc272494b9296259c1c9897e93cb0b9418f49d98b8209aa4b9c2551ed913a62748ef900ce27641f183df13ca136c26c929b00ce018c296914123ae057c4b949e587be019c8a7928093b313a477c89d913c942ee068806700c60f8489281a523fe42ec8f851cdab4e4c128a4d1c307c24702848d1cb07c247324f2c9e521220f8489c9149252f12fcb43514982e605c48e25139a52e14b48e7509180ce4a4c9408ec3897e453a4f2c067004600644f29293250212fc0b9812c93cb03444f2806500c60f84848914909b6136425f888710ca226489c8ec324f2489c1e383c30cba131c33e883703ea07dc143925b84aa496a8a4d14924f2453e0b99686a293034401380190766106c219968702e627bc817509181a2018c94b9149097e06948ff90bb24012796011801902b2279425f812c93cb019c03189e507c24a4a4f2d2970a5a44e40af91ce89d3276484884e9229e2702274c94f1df25b2c4ec8ef9212213a405e80ab13ca3de41ee904f1efd52f605e80ab209d27964a796b91df113a6013801909d212fc83944e987be0f8405e80ab00ce018c2d184912cb244dc0b9888b02be13a412991fa93870e140338065107220fc3f9879b13ca0fac2cc864d0bee17f416389c7138620a4234853512d60ea44dd514f878e264a85ed0bd0d0542468488ef9297a27644a789cb017a02ac033806500c65b140b981712d2a596490a91252382264c46984910c521974924867d229e2082848cef9129e019c84854bd9df212fcb6052fd8b5212428a7c8390e96577a864c68709c142f641c87c1096d4176b4c802700320ecc1da84db110a11a42d488949df3019c8618ef907be0f844ec905d219602f40558065092257dc36c90b3210e15ac2d189c0a0bb3be41ef83e120b942ee9d193dea16f1c4c0e950a5804e0064839c59f076d417603190cb20ba42ec29690732cfa4294856c0bd0156009c00c848d07660ed42cd84db2cd14296068841b086627bc7de5097a6ba20aa1b7c0651dd20a1c1b6c2551dd907de0d2934e83eb07dc0fa86b485d715ac14a938527060f44009836f06da4e7c17582e70cfa1ad441b49e5870a14c42af85571375276629189d913ca3be284ac0631dc6069405e80ab0922019477480671de6016431495f71dda3becabb80d708a215ac84a83d1001e004c3c650958f1e4e0c9789385001605024f2c523129e276403389e521235ae47bd4f4584a63d124f2d6c5129e04ec4ec80bd015601940b98f7f1e9a1244afb89e51f054236341889893cb15ac2d189e4a1071a0c1f58ea38f3a2102098c2551ee103de14380590dbe1b94b2b86a726a615b42b480f701f208bc35a8131106e19f444c49d9a12a)))) (q (q (ReplayFast.packedGroup 6 0x46dc13482e526fe46c2754c0f71d523ae40338ec105d641ba760c1750ed53ae607b806721565b548e04ea9817a26b4055848b045a00f407b84e900ce0714754966b2bee5b349414ea98352034405e80ab0916019c031805905d6415c0af909f2bee4314229806d0d8a56643f690bf00ee419a4d6c22d07c603dc033927f218205cc34389ad09cd3a961748820935b0664297496782be1e9e9d1806c8ddf1b14036461f84f20232116c0f7014e019c93990b5045a0baca76819923950bae34396b8845b019c05380f724e642d40b9876b014e03dc0338063226a14b48e5815f08c249cc85a817307ca1a1c0b2c79b113220fc34140f7814e019c03183df07c208b417580f72cb21e9c89140f7845a01ac1f083df09d2113c053806500c6059489b8ec1244a06cc265868710de094c12a80f682cb0bac11683df014e018c296816520aa057c836416585d614b40b28481045a01a41ef80a709d2187c265815f133e095445591b5056a24ca30fc41b089e018c872806300ca440402c819d04aa064c7e7911721a601dc143937a85d708b40ac83df014e1dac0ac8063224659fcb68422d82ca0f841ef84e9089e029c05e80ab00ce019402c822d0366132c4b3965924260bac24895f70c52584c923856b01a61bbcb6f42eb80ca484c75c84cb0366113c02c84810a5a221c8df84df01a2267c43796e1134a0bac34195790c3d259e27480a707be0f840b2822d00ca259c0b9908904aa5b8484e496789d2029c1ef83e102ca08b4449c4cb110d132612a9258845b113c05e80ab00ca018c89191371d524154880868702e6219444c822d09222254341852d107e20dc87286bd01a206a4b348565110e132426181f52cae1882116c17300c6019488084810c4644ec2b594bd112505961f083df014e13a405e80ab00c6059411688872cd2132c89b85a3091908b627480a707be0f840b2822d0d0e139c22780bd01560194031806b12ce44dc880848d0c4614b4abb913b21ca3f3c14a856b03523d9418f496780d60594116868709ce0f841ef84e9089e029c03281b30996057c43789a50c9e094c12a8967244a03de8fd925903d603da4b3c64f017a02ac0328059091a188c29691a505d64742116c3e107be029c05e80ab00ce018cb2c9123045a122c3d3c15f0db314b48df416589d2029c1ef83e102ca05640b9822c82cb018c82a84cb02c908b61f083df014e13a405e80ab00ce019403196592246484c24696e10c52491a0b2c44f017a02ac032806300b242a485c905521121b6424681b30a5a18a4abb906d213a3ed40af80772dbd03de07b83c12cad029e0138019045a0ecc25f80a7135a13a405e80ab00c605940ac84db02ea122c3d38ee31dca5b6c77b47a780ca018c1f0905b211e5b843d34165935a1a1c0138019045a0ecc25f83b509d2029c22780bd01560194031805902ca0f842d4848d20b6423c75281b3099621bc4d28887133e1a0c035883f05d657220b2c9ad0d0e139c00c8027045a0ecc25f80a709d2018c77184cb12ce5b740b2852e92cf25a405e80ab091a267c2348ef6845b26b411684bf12cd1bfe03181a903663bfa1b6c0651eae0364793422d89d2029c4d6836d0dfe3b0c26583850d0e08b41f5879b107e22d634189a4845b26b434384e9014e0db437f8ec3099606cc227806504aa08b445a84330862423c75290a3218e01f41b580f6916b019402c8fbb1f563ebc216852d1f723e9c03e815f2dbd08b6227841b1d8606cc12a84cb00ca016403b80c9116a10b4296825320964214834907b1df6057c9ef822d2cb5412e064803700ee019402c904b02be5b7c03690770d8e09e4369808ca097019402c9065078a418a77dc05920d2428483d815f107a50349ef48b5916a428a761c41b00c6416c219852d1f4641240d48ec304aa4142761c0631dc6032401b8065209a01641e2825320951bfe1b680a7135a0e1427480630dfe132c77186d920b51bfe1b684e9014e113c4d6838500ca018c37f86870db2416c8478ea503663b0c7dd8431218e0dac12a90a300fa03de14380d300b25b7c9c2815900d24e0c07b83d1002208ac9cf4ec3870a1b6420d87a7116b032401b8065211e01641e288b48dff113c0318ef71dc63b0c216843303663bd476380bd015612440328ee900b257dc3148efb1dda566c9c1964486db13a4053844f135a018c1f08ee309961bfc1d4836d0a4614949718ee486db3b0c2b08ee706de018c77181b30836016482e86b301b60db2359c6b308ed417623889b09d8701dc03e8ec708623bd24d8c0651dd207ac1b780631dc606cc02c86e70fc6147c9a7868b0c2a02f405d85650baa184477d46ff814e0f844d6836f0d0e13a40318ee3099606cc0328ee90836113c4d886ff0c2a11c42d7856504a61e4477383d103d6003c9a746ff86de1a1c0318ee3036602f402c81651dca036423b87b30fb256643f6851b1dea01dc275964b1d8d05960e28175110e26940b286ff10861a0a4d8c9ad014e0f8427480b90156148c29296bd1dc9029e4d684e900ce26c476190c1014e148c292905f20dd029e0338ef3213e1a1c03190570366111406a8065211601640138019014e41ac9c286e70d924e943de905d076a106c23b86150b5e1594129823103d641fa82ec56120fe07ac9ef822f02b22792053c0671de6427c222806320ae) (ReplayFast.packedGroup 6 0x2e4033806500c6016403686c50de205f4916913f231220cc3b6887482fb005c053816101a200e403686c5284a019c0318ea311160c5c18e893b11a623dc4e582c91d5e4354ada81a301de0cbc0be4eaf81a200e44b3c1a512cd3a6e1758017014e0584088806700c649fc0bb8ea31115093e0538195049e005c01c838b1d460194033922d034a058406880bb017200941349245051a500c9af8875a8964a3a1c5c1a51df5093e0338063224a44fc7e88ea30176019c031802504d222c4888827504ee446412790f685d7019c03182eb034a06a48a0432392064f44a1642eb817a02ac175848b0836124400b80a7064618a430a816101a200e405d80b900ce018c02c806d0d8a1b1c36686f10da61d1c4818fd1203e20cc42682e5069a40ca191c0bd01560bac248848b002e029c0b080d1007200640128433085e01b436286cb0d9a1c4c3a381d1064616a411243238c521854068803900ce019402c862307160c8c91592310516533a191c0bb004a065413483228717019c92f807d07150c8e0b080d100ce0d6414382bd10ea454c757832323cd21d614380bb0172019c13994a12896490a1c5c06700ca018c906911924aa47b407695592b390bae00b80a702c2034401c82eb28161c42175c523002e029c0b080d103a5005e03380a7017602ac00c8f7b002e0e2c7988e9b10ea3e6417580cb01ae3b6c7b6953109020b12175c52300ce018c786815b05d521d6291806700c63c340ad88749d37019c0318f0d014e3dec00b838b1e620694076815b02821bd438886f31d363e6406c81d31d47149409d4e9b817a02ac245841b0da6019c0318f0d1e6203b40328f530176016401289731db610cc2178f8f1f2e011c1b489b104d23d824d8c07b03e61a9a4b9c03f1207032c045438b82ea59fc03380631e1a03b4291852d1f323e6c437897300ce018c78681b3088a01947a980bb0172016414380db273e1b9c17282e90fc63e1c28f868b06a9005e033838b1f32029c0318f0d002e04e40ad81371e623e6c222806500ce3d4c05d8059004a066c76d826900ee033c9d38f60911357ec36840179112019c00b8f7b28b6136444c865d00ce3a6c33f488980ce3dec0ba80a700ce005c2918f3107163e6443ac0d905d7019c0318f0d034a03b40328f53017602e402c81d30e221bd441994b505ca0baa1c5c067002e14b41c58f3089d300fc06594748717029c03380631e1a056c2308f7b0d0e0fa43cd883f0d06226418b80670d0e018c786806507163d4a266c0bb01720d3207bc71103a5005e05380671ef603dc00b84610d0e0fa43cd883f0d060c5c03280671ea6018c786838b817602e448182e905d70d347c3422d8c8e130200bc067014e3dec07b831d00ce3e640538f7b01ee018c78681751e6221d42928871088a131426680d9034a03b40328f531d36044427089cb045a0e14023867d106e07d400b84c10c8e0bac2d7856504aa595c7b642eb84a6158a00bc87100b2185400b85a91375005e1c9838b08ee1ef400b422d8cfa3a8c1f340f780ce018c78680b90156139c4a780f71f3208b40f38f30845b056c292888a81ef019c273894f09c6018c7868111017a02ac245967f1e62056c44585051112128427d842d0981029e03384e901ee08b44d880a71d720bac7794eb980c61a1c76082eb1dc63b94265909502b2139a053c0bd045a02ac4d8849101ee029c274806700ca018c02c8eef1ef63d347848f79089e06cc26583672bee18a4b098f670ad60f443c989231d7126c607b80a700ce26c47bd8f7907ba3dfa4d8c0a701ee26c2773c0671e5e3cd41ee8f30936326c40b9822d0ed526b61ee8f5692ff3b7c1ee8ed886df3dac1ee8f70845b03dc05384e900ce08b41b7897f1e620664779497f92fe3bc40cc8f2e92ff25fc29689ad1d87095479449ad80c625fc2968eff09963b94129819d135925fe1ee89b103323cd2491c077050e0334373436f845a03dc05380671ef63de479583dd0a5a3dfa116c22d0a4603dc05384e900ce06a41b78eef1ef63de422783dd06ce3dfc491897f1d73067476b497f8db602f4055805900ee032c02186e712c65244246492380ce3dec0318f090996113c05e80bb0f261f8c1e8851f0aca15ac345897f1f050dbe11680f7014e02ec0338059004a0dbc7c78ef302e61a1c0ce8edb00865a1c12a89231eda09a4172937f1ec10dbe27480a701ee0dbc1164ea980c63c2c1ee8f1093635a6477b497f8c4618421b7c0bb00c60164012836f1e163b8c0b996870d0e094c0ce89231e0209541348ec905ca0124783937f1e090dbe12984cb038a14bc2278523003225fc12a9531085e3aa40ce81a900b23b9c1b78eed1dea035c03e89b126913aa605d8025033a3b9c776826904e63baa4bfc9ad04aa02ec0128f3d1daa22ac134897e935b3be4455422d81ee13a4033806500c63d4c7a68f031dd2132c129819d04aa22ac77c8f4a81ef019c032806301ee08b41f189ad242a422c881922d02e61dac29691a702be05cc032806704a6067412a887723c2401c13c920c935b08b401e80f709d226b475485230a5a3ae40d48ec300c6019c8928efb81a2259a761c0d10a46019c0318ec312ce415a761c687017600940b99687033a09540c9892304d20b9483a4eb98176019c02c802520de47040b986872d0e067412a89231fde)) (q (ReplayFast.packedGroup 6 0x21d275cc4db110d3abe0a180a700c63c24076871d1efe005c1ee8f7913621bcc9ac802700320ecc1da84ad0ac23cfc022811e91ef26c437993590286005c38e8f7f07ba3de405380631e1203b4000969b083623da751c0631e1201947a6828701b659c24e9c1431f0126c60a18017014e018c78480ed12823e023cfc04504a23cfa38ec0bd01561c74296848b002e019c3cf81430e3a14b4afb961308a202f405584910c523d9c0328f4d12c6029c7bc804700b2106c0cd8ed700ee0334b3293868f3f029c03181431e1203b40328f4d002e01643a38ed7007e1e7c20d842d1efa11241b5887b1e5626c437989d30356063c78d49b180ca3d3405d8059004a1e844d883fb2b1e3d724e9c143014e018c784801701da1b640a0487b807e01dc07681a51206032c36a86d10dea1aac3f68229027d1e7e05e80ab091614b438ec06302863c2400b80a7022205dc44386d989963e020a1c14301a6032400b83e107be1b6492692470e8e406a36cc14301a2032400b83df017a02ac38e8629091a12443cf84330db11e7e2968fea8e3b050c06880c9002e0f84033902d0336452215fc0ab0032024a0bec71d0439050e053803900da1b1c0be8143057e029c00b83e100c644a407693590da600e4013801910f6106c218808b20590afe053801707c2018c89480ed00ca486436393590d8a00e4942807d06d656748f9887523fd050e0be82bf0d8a1e7c00b80bd017602ac0328063004a050c87f852d09161244afb842d0c2a18a48969127222a11442b5828b0bce16cc2d8826b2219050e36393590d8a1bc40538039002e02f405580ed0a5a122c21689d30282050c04e80a303563a8c0c7917a9d47106c36287810f121b1c032805906d60fe41e886a709d608acb5a915893a7029c076801707c200e426589d32d3921a694692870b6648fa15fc869014e0444031817710ca1b1437886c7002e0f8401c806500b2470c8949219106606940768141077e0f0c15f86a690d3029c03186c70da600e405e80ab1d46122c20d843310d243844818fca9d471b2c38980630a4621a4870912b1d3706a40e94869814e0444031817710ca1b14378801701da21a48e289418366132c0a04869814e03b436286f10d8e00e400b806500b220ac41981a5077e132c1e186a724360afe11487ec82fb1b14378801707c20f7c053806324ee448c076817d0a5a49e48df84cb105505f600b83df00ca484c1f092770d8a1e7c9b380bd017602ac0338025092257dc30a86292c26491c228856b05164e2c2f3958f2471005e05380bd0156019c0328063002e00e40be82bf242a44940ae88692d2a49fc296848b0922106c314924901a650b436386d30116066c8144869814e018c03382bf224a005c0ae817d0072250493f80d50dde0afc00b80a700c6019c892815d01da00e40be894124fe035494081b3088a21a419681c50de204fc172958300ce019490a8059004a0a1c3f6807b25ca48ea434c06300ce4494032921500b20c34934829305d221a49b849e5a77e1a0a4a0c06300ce449405e80ab00b214b43a3848b092257dc814842d0c524a0c03b80c924fa01b4924828b089a1b143f681b3250123de013801910f721d41d947478032500215fc8f7014e005c0be82550072019c031868704a60afc0ae806b223243dc3a3912f12823f4443d818d01de43524a0c06300ce01940ae910302ea00e443fc1eb050e118c36a93a513ca08ba43dc06300ce0194881828711a644fc05580590032063443d90d526d601e40d686e3088244f4218809290f7018c03380bb004a063486a948904d244423a3c06300ce0194881825321ee07ac14384cd05ca08bc39086d308c6066c7e8446384f2022215fc017014e05f412a806711ee1a1c0ba803900c6250406a806d0d8a1bc423182bf223203b4a5a9253099a0b9493186cd836604fa231c06704a6095401c806500c6440c90680ed00c6019c032910301aa05d4432805900da1b1437886cd243e0a240d887ed08c6110444296bf086248aa366c06300ce019488184cd05ca04fc0d9922e857f035444c8865038a00e40338063050e50b436286c70d9a1bc49b387190e8e094c43d82e50cbe19f441f884310061dfc266887f03d608c474d912f01da567429d856f06ba0afa74dd367050e07ac118886500ce018c02c82e91d3615bc29d85332b3a0874077827921aa06347e84e9b857e111c19c87ec90ff019c03190f723ee03b4a5a487b80ce018ca50822f21ee004443f887b296a4aba4a0c01702fa019c47b88d30d0e05d444c838504aa0194916926107ca0a1c069879b107e094c33e91fd0cbe528247bc017014e05f4469868702ea23dc0ae88990c9e5394443493b856a0d8a47bc06700c65a7c89f48d382ea0e26296967e82fb019c0be91c1071209548db486d836241c21c4c0a700ce05f48e0801700ce018c87380ed0222250403291a7285a1b14363871926b21b4c0698039023e12b446991d511ee472c1c8838901163fbc129919b2b3a01f4436842f23a523de033802700320ecc20d843301163fba469c06500ce469c05d80270032009423083e3212247fc1db919b0aa607ac10e827304d246c243ac4ad023d1db62918ea2863b06949c042eb81a200e402c934682fb05f4175852e849f021c0cf417d85d63a6c1278017014e058406880390176) (q (ReplayFast.packedGroup 6 0x54c24c2c0ed00b226141b389ad014a028c04d844f107a3e347b9940f1e6d2616076806500b23d447978f6b1f0a0a1c0d280d706b220f40e848d9802e07bc173836f0712050c0ba8159014e03b4032805911b22614224836b135a3d447978f6b1f0a0a1c0d280d72d5126b6076806500b2011c4d68f271e5a52d437986a703d6274e1298f24935b011c076806500b226b47b48f4b296a1bcc35381eb04a63cf24d6c04701da01944d68f4f0512259c4d8c4cb1eb126b606b81a501da0164143938526e21aac17481eb04a63d024c2c06500b23ccc7aa8f6f1f12069406b828706b20ba441e81d726e2148c22895f71f3d236646c814292f3019402c87a10d4e0fec2d88979130a07cc0f68f38930b01947a481eb1e7525e605d802504d5259e0d280d70f19258e0d984cb01ae0a1c3c6436f80ee01ec05d802506de09a4769436f80f201f400c81952a6210bc78f42e783de005c173807700f225fc0ca8f2107ba3c72173c01703de0b9c1c4836f050e050c0ba8ee701ae06940ac80a701da016441e879f12ce050c0ba81ef1dce0e2400b836f01ae06940ac876d12c6075a4b3c0591f260d9c02386a703d63d123cfc6f30f3e1b7a4b1c1ef0712005c1b7814302ea3b9c1ac82e7050e035c0d28159014e258c1ee876d1f0a074c0d280ed00b21c4441e86f500f601e44198f5f1e3a0b94aa9496382ea3b9c1ac8f8b11b302ec05c8317069921d607688d8907b1c4438686f50fda1e7e1e1814085cf01944d68f5083df050c0ba8159002e029c1ef879f03de0b9c3a3883d04aa46d241ec0650e8e4694076942d0d8a1bc44a091ce85cf07bc3cf801707be029c01c814302ea056403282e7234a3f9c12989330192464c20d82552cfa4682173c14304aa07bc3cf814302ea005c05382e7107a03240698fe8907b24cc216841b02ea056441e8874926702f405580270032122c26d83b290eb00e407680591fd221d41299194907b00e4076942d0d8a13b47f8825300fa0dacace8fe489db50b436386d326ed0b9e0f7801707be029c01c814302ea056407680591fda032443a8253233107be068879f002e0f7c053803902b2050c05e80ab00b207bc47b84ed092220f431480bd0156122c2178747034a029c076801700b2495cafb807d08920dac92e829526e21b7c3f682e905ce1a9c0f59466907b034401c93ef017a02ac245841b0922016447b80ed106620aca5a82e5077e0f0c43d8629099a4072276c1a501a200e40ac80ed004e006429184db107a0bac1d9841b28fe13b44a0825520450bae0d280ed26c60baa41ec0d10e8e4fbc175c94124b507be068879f002e0f7c053803902b203b40a1806505d6136c26f81ef09da25043a3922689db03449f741ef8a46069405380ed002e01940f7922726c625020f7c523034a029c076801700ca016401380190766106c216897923fe51fc750900920163fdc224836b099625044d286f30df61a0c3d086a70f2620e41fc81f103de20f4276865b10510bae0d280d1007224cc4b180bd0156122c216841b09220694068803901da019434395f70c5226141758fff289e51d2175c06512f2034401c896705d526162288449246525e603b807d2011259e05d8065004e0064012828b050a40349039475095a09aca8683b692c702f4055848b083612440328059200a57dc3148077120648a490586d108a20a2c3f64933817a02ac24581a501a200e4076806500b210cc21792230d0e57dc12a807d089248a4905828b11b35b1c36f479f802e029c0a1817502b21e7c46c82be91ef069406880ed285a0a1c36286c90de24d9c41583c70786534246cc68701a200e407696c900d921d603b8874857f0f7c1f0803901da019c0328059212246a415f8ff300ee0324129919d10eb07ac43a93df077e557a15fc2bf04a6467215fc065235200e402c81eb057e10c412a91db237201f41b5955f285921d60f5807701924f7c36286f126ce56740a083c1014208c23cfc52307c205d43cf825510e923364bc83c71309222646683c711b121d601c838b23711e7e0ac817504a603b4069803900da1b1437893670a46019c032879f12ce59323cfc0d307c20a1ca5a879f099a0b9441094a123391e7e1f091c923f220ac0f583c704611c76255864c8db304440cf438984aa050a1b0c3630a561fac3be4143814e04440a1968902b2005c03183611e120f841c4968286c3029c0a1801702ba1c7436c83608e3b029c08881432d12056400b8f7907ba0e247bf43618e3a050c053815d02225a240ac801707123dfc22183611e7e3e040d9879f08365a6c0328f4d01760164012819b1dae09a4067808b11123d723cfc0bd0176009c00c8025076612e44b4819b031e3b5c27e88ab04d2107c20882771ec50d860a180a702ba1e7c76b80770e3a01947a681112d12071400b8059004e006422180cf0ac247fc1da841b2d4a13647c08933134a022c0d986830da2210c3f6877f050e0a4c1b0479f8286029c088819b2d111c760a180a702ba0444b44803f03363b5a0a1c017014e018c0a18f0901da1c747bf844313a606cc2658ea31ece1e7c75788f70286029c0318f0901da1c747bf801708860f747bc89d30366132c7518f6713621bcc9ac80651e9a02ec055805910ea47fc79f81eb0d4e0dac7be84311dae033c3c68963058921d60318f0901da) (ReplayFast.packedGroup 6 0x122c20d813483ef0194793828700ee0164291967b0366113c2658923273e1f8c17282e90a3e3cb43458e98828f224c4a741318136005c0538027003204c40ad8147076a2214b3484690b3622520f7c03f28fd051e0a186870136051c1d484e4828f029c098815b0136050c34388990c9e1db4445886501b2069400b844307c203b402c802700320edc75c83c7077e133c263867d106e210c3bf8253028e01140f781f72b3a1334386829306b6075a0fbc0650dd107be0ad80bb004a1b64134914e828f019479c825503ea3cf414381f68263026c0a1876b0262005c1f0809b0286029c0a382530d0e110c03282550336063c7688ecf1daa0c7c77c8ecb008a07ac06d828705ca219c1e4414787c202ac00c8ecd01260f840a3804513a5051e1f08ecd08623ccc1b5841b0d0e110c23080ed028e4c0c272414780fa019479382551e520a1c06d8523028e185423b87b504a625e20a3c0651e4e01642d7856504a608a47924131802e04c40138019028e0ed42d4859f12e211a44cf83c713c5051e0438461087104c605380170286026c067803f07c201940988147083659fc793825504a63ca4792828703de09e430f86150e8107be1f080651e4e033c02c9693026b04d44e941478262009c05380170286026c01f80ed00320ed42a9807707c20194b3f8f270ac209547928f2903d60a1c13c821d0e2e4d9cace813b878208c2098c0a7002e050c04d945b09b212e4067803f07c203b403280590276094c0a3841b026209542658f731eb2569c7a34147804e02f485e841082771184297413583d60a1c30f83c50daa04d418a41318836063c045831f0daa0b9437a9641028e06cc791409b802e029c0a181ef01360b9c098846102ea019409d836d1e4e1db41c446e984aa3d2a1c4c06502ea3c9c0d2815901da0e249b18140871301944d8413b814e005c0a181ef01360b9c098817502b203b402c813b09b61ba4799838900fa0dac8ff8255078e3c94794804503d60a1c9de46e98136009c00c813b09b60ecc0538017028607bc173813108c210e429181590dd21bb403e8079032a3c7a376c0d90db3069407680590db11ba600b80a701da05640a181ef01360b9c09884430276137c013801909b60ecc37484cf01b206942918385050e0a54376883d8e2a074a376c01701b2106c29184430f7a11dc376898b0c36549c40d46edaaf619f2374c0d9034a148c02c886f134a050437a88e90f1a1c4414381d708df1aec3414389888603b4799807d04aa3ca406d828712c61e3209dc017014e050c0f7809b05ce04c4221817502b203b41c48f3300fa1ba409d846f0366132c3c682871d851ba60a1817503de005c4c984cb1e6d0e260538017028607bc04d82e70262009c00c876d13260f1c26584cf098e27044a784e10712106c23483b50b36271a1c4c017014e050c0f7809b05ce04c43b6894f139619f4421877f0972270443880d9034a110c230838502b203b402c896b260626ec1c486e9099a5b0c95e46e9929e272c33e864f05260a1c14a93411eea273c2bf89c2899b03640d28443107a4dc40eb82e906b508a60f593bc826305d40ac80ed00ca01640138019026201dc01f86ed1f3a3d5c79a844906d6069406584cd08360ecc25684db09ba047c43a86e90de21a8c11488328ddb04c41c2817502b224cc20d82550dd91e7e999852a8ddb00fc03b80ed00ca01643cf8f271e963d540d280cb120611241b594750daa1b4436b86ed0dea1aaca1287810fda1c4c08e8941059a0fe414296b28f3f021c02c84cd1e525654143896300b200fc03b80ed0f3e1b4c04544cd807e01dc07681a5019621cc481413182ea0564076806502621d1c76e8ecd1da201f4224825512963b52098c1751e6a04c47ce844900fa01947ab815901da0a1c4b384cb1f410b9e04d81ef02b2029c00b80ab004e006417384cd07660ed425684db11b221ec0498ede91b3005c46c896b12d2132c09d48d988ce11a44c989c7078e166c4e0487b807e03b408f86e90de225047d044cd87121332439c6d50da61bd43cf8141014a0efc43d44cd813610c417381ef028605d400b80270032133403b8edf1d9a1db443884db076e21bc1e3859f10e5133604d843108360b9c0f7814302ea005c05384cd1e6a3ca4766844301b623644b1c1b31e6d236601f80651e4e0a1c02c936f04f2274a266c09b0862106c17381ef02b2029c076801700ca01640d284cd1dbe3b4476a80d90eda0a1c36cc83d03a513360d281ef02b2029c076801700ca016401f80cb12e651fc369876d0f3e3d5c1438f7085cf10b4499409b83de050c0ba8159014e03b400b80bd0156019402c838905ce0dbc46c8ea1034a026c245841b085e13347a88f6b1db20a1c06b89730da61e7a266c0bd0156122c217841b008e0d9c0328059099a132c1e18ee110f63d62266c1a501da01940a086f30da6240c7688ed51dc20a1c2278966813705640ba836f1d422614076852309b61b641b38047099a069420d842f12c6026c227947f1dc1258e032805912c63d2c43d8ed492c70694076806501ae51fc768894b92c63b82266c0192a62133236cc1a500ca3d447b58f95050e035c265844f0f19133605e8027082610444a586d90a86133427c82fd05ee1932750c0ed00ca00647938f29050e3cdc0d9844f09961e34aca89ad885e))))) (q (q (q (ReplayFast.packedGroup 6 0x13e41a840a78356057c9b1938881370d4ca55834c80b3153420385c4804f07ec12140258c12030c305401985924b1a00bc56b2ca5002600c809b0286005c05380bd01560194031905f004a0e141ef80471d523c0c77f848b04aa57dc20d8f071e2a035c1438451004e06542178efd1e1e03bc0d1800909de3c4a013c06304aa3c1c77f80d7028e3b2409886ff1e2500960a1801920be018c04d8017014e02f405d80ab00ca016401280271e063bfc0a38f0b01723c442458747083610b47648f0f007e11241b589030da21e041fc83fb09d616c4b5a8efd26f60a341358f048173026c03180651e06050c00b80a7088603641298f01008a07ac12a8f07050e02e40b18ec881731db413c88b0804f417c031811100720f84013825321f243a4b3780d127be1b1436386d302ca4d9c0318065220a07ac14382310782118c7e9819521ae01e4077959c804f00e403180bd01560194248848b11a6185420d80270e8e02e486e8fc104aa094c06490df21b609e414387410c3d02e63a380bd0156122c20d825504a657dc05c816101a200e4032806300da1b1436393670da6240c7e296d71fa902e60b0803900ca018c7e190ed064643c2013c06311a602ec03290e52202058412a95f7222e44ec143942d0ad61b149b3938b2caa443c96790f48033026c0a18017014e009c00c83df007214b405d80b900ca018c09a80a1012e04ec0b081a7035244cc8838253069a43ec17294a08277025c0508063017602e403290e521ba43ac3a3868704aa094c0da8fc121be436c871834d05ca52840ac887e826b0f7c01c852d00c6019402c813521ca4374875874704aa113c7e090df00ee032414386df0da6094c23190da826b058406880390a461e9a00cc0270a5a018c04d8017014e3c4c37f801906de04d47644019889e018c00c87472a620654785841b085e3bf41b38f0f01de13bc1fc936502fd04d6031809b004e005c0a1852d1e261bfc2278eff014e00fc065813180c60194781805904aa3c1c14386df0da6118c1298f00804f026c09a80170262018c78881430d0e029c01382551e0e019478182531e0207ac0a3804501b60a1c221805902c63b2413c88b910ee04ec4554163828e02ac0318059003206540498efd0862066c0778f0f1dfe0dac0d186a8828f02ec031802500f609a4782413b850e0f1c1df865d2cae08c433e8721106e210435387cb0d7e03cc0b181a909a5009e2918063004e00640ba84db1dfe0edc1d991ff0aa6106c780813b04aa3c1a09dc06300ca3c0c0f5804502b2110c14381d926ce04ec0a341d980c6019478181eb008a036438687170f66087423b82b503b1051e02c9367046215941e388cd10de1a8c08a8888826b005c04d813100c6050c0538111017601940138019004a00e41f091050d0e04d4874966f01a2051c26d83b7076647fc2a9841b21f207ac9ef86c50d8e1e043698719120608747e982552a5e44748a2827308920dac1fd958f2225051e04d801700c60f840a18899028e059612a911c828f219404d8063002e0f8403291051d56029c01c814300b20a1ca1686c504a64d9c87c81eb294208c432f83c10ad219f4351883901e603c441441358d0e018c12990f904aa4474069806300ca44140ba819b10fe3f4a098c0631d520f7c1f091368137005c098813507be0f8404d814703ee44e20a3c143002e04d41ef83e1026205940329225014e057402c88f70991026e00b8135014e057404d814682cb050c469809b014e04d40ae8017028e026c053813502ba219400b83df0262050c03280590a46059406881f7244e23dc17541f7814e04d40ae80170136224a0b2c06500b2473c8d281b3089e132c12a96df236904d6098809b014e03b40a18017022204d40ad876b0d0e139426084a102ca3b9c11483dd1f2a132c0fb898f07ba02f4013896908223e4420f84ef12fe063478e4229817a009c7d08f930996263c0fb896908223e7427784211e4206344bf41f7833610f20b2c0bd004e14b479b825509963ca44c796b51e2e13bc7998411085e3b34aca81f6828f051c27341358136050c09a8687113104d604d8131002e029c088806700ca19ec443966909ca132c26784c10cfa190c323883f106e166435e92b30b9e1a3c44d85f7112a18641ee8f948263026c0a180a7070a04c4343813502b6226484181430d0e026c273813501a2029c01c81430d0e026c0ad889910ca0e14076801700b2059475c9669077e133c33e88390fe601b42cf86c5111a1a8c29b855682cb050c343809b09c904d60138019062a41cc0a186870136029c00b813106da04d41c2822902ca0faa114c0a7002e050c098836d026a019415f874704aa08a475c90ad0996106c8d591bb1fea034c2764229814e005c0a1809b02620db409a868704510db618a81430d0e04c404d8017014e234c129836d02ba42941c482298452124c846438982ba219401c80ed00ca3ae41df84cb246a4804ace86c5285a0954932436d8286234c3438131070a005c1f5879b107e3e8426588b4862b0c541b68131070a029c0ae83eb0f3620fc032814311a63d5c34380171f42132c4cd89a50ada19f21b6c09b2cd2005a18ac1430262026c00b80a7026a59a2173c499096108a6295888a826b03b408880bd0156019402c815d1e4e3cd43a382551d9a3ca401f959503ee) (ReplayFast.packedGroup 6 0x14d4adf50ed880213fa875c01f005a04b2874c0310955439610b9450a1c70fd421250dd839a281286dc7cb109114a628285288faf126c28287d7279943563288ee2a1a736a42ae50c98232574a863c46908494316025812ca183194ca8050bf8d7a1dea85cc0c1091542d60848152a15b0ad484f92cd214b173c19686fc9f333e6495350a387da4d0a850d4d7103a186248dc3ed1235207e15a881ea13f0ad4add509daa124be2411c7eb1045426623584671ae54256196888aa123126c2829308a11f173c78f508d87223cba845c6611afd42262e88fd09e4f046479350858ffa2062841c1191f1d1a5635c885b0d2941fe1c892f8a0ef173c34c507582f2067a839c01f00620eca837c5412ab541b603f8085015202dcad9506b892e3cba441c0091105419e0a8830ca0cb117478f50638a7217442db505fa0be2ff42828bf0a0bf14342848be2a0bb094c0bb505b85923e3a82bc46d255941561fa87d4a09b10ec825c0e10921407e15a835aa03b0a64135500d870600ca804c8490fa64ada803c3a91fff0dcc20947d58a0a1f549534ffb905e14349ec468fa66e1a3a7fbc2510ac53fd6286866325fd3fceb3a8690871314541c44ff18ba6572a7f7c4692539267e4cf87389fcb173c30d4fd1856a186a7e7c46b2a653f16b53960d25591f5e3eb87cf26113f061b984169f3f212433085d50a1a55327cec4d11f331f3c3eb4f97856a085ca324f958c6e54aa7c9c50927253b7660f864f1db93e461638f8f8caa4c8277fc6511dfd3e3619d93b29c53130409484e68a9719e42a5864c95f714542848e2895f32bec57c92a715ed3e2e23393d29f134c343fa82e11f0a156a7c3c3c7027244927c2c385022213027bad5e305c5051e33c81469ee7128402a8f7180a2130277ec6551df93dbe19d92cc9edb4c347854f6b89362caa35dc6bb0cf93da619d94649ecb126c6f24f63872e58a4af587f89ec3126470fc4971c3d3d7e32986b89eb3085c9754f5787363cba7aac39709613d4e02a83b69ea3196caf34f4f89323cba7a5c39b2a513d2632a94509e8f1fd4aa54f458a1a1a3a7a0c8091e7320042b74f37859219a435a4f358cfa20e43a582dd0c764afa799d5e105c53cc633c8312939f125c4e795de9e5f194cad44f2d8ca620bc3e3965e9e4f574cb2f4f25890214ba791c2ad25993c8616194129deb3bd45d34f1f8cde1a6278ec2170a663c5eaf18f0a9e2b085c164960a9e2319547884f1388c2173c3154f11842e3b8a787c2171e170b2416e4f0586fe58f2781c21711293c0610b82e29dff14d4ae14efdaa5a1a2277cc21707364baa77bc45326913bd62ef8b9e9de7083c16e496b882611544b54ef188aa104a775c6770d393ba61cd92f89dcf0de422d84129dcb0cec9c94ee38a6a4e3a770c6630a2a4e4a76fc46d23853b76b5d8c209db703041aa4ed9875653f2768c64f0ca23042766c00912bd24b6004892c9d9700b4017826b018610624f1c0bf0182278a764c2a31d8706fc1a947d58faa541a760c02f004204b275cc02d06a13abe40288189d53199419d86909d47118430c4ea1a64651ba74cc6552b61382e19a93b1259651ba701c4b51b531f1c3fc4da78cea16624f7c5cf06d9278e13580310831274e9928690896718f425949cfaba212ca4e5c20f070a158a4e3c5330031270e29995c29383206c30c49bb8d0e3caa4d8c6610baa1a3a4d2ce0b0baa380a4cfd30d05c5266e92691b30a4a493a4c9c5d30bbe36a24c7c5d30bbe38124c5c4992c31261624c94d3262e12c24bfc5151c4925e606d93f492e30d8c9df867c92d711743154969a63a0d7a4b1c0bf03cd253ea7193232769252e2e88e0892670f1c2b74923901e20242dd4903866a33ca47bc39725f123a61e9859883b307646d747c38ca61f0a46cd2b31169234e02a843c919b18ec16f48b98c9e194c5ef48b58baa5632458c75f255522ae19a939a9137002446148998cb619fa44ad2e705c5224e3a89304911b11b43cf488b8cde1a72444d3c70d21221e32885352a31221606a94448dbb015436e487f819651f2357c1ad0d5d1cb60d6872c90f7017c9bf40a781a2029a231c0d708c507be06581ee90ef19844f7487581aa5972439d5dd1ff521c603b964490df0e4cb0e486780be565a432c1b325e52166147918490a3111c9b6484d81aa216210ec65d0439187e020861e908f06bcb214841819e51aa41ac0e72b0920ce14e958a902b00fc04447a7819e52623b6c161280d1dae06c88508e8f035c42647418892211a38bc037106904ee220813a82cf06e40b346ff81a65652376c33b26591ba602e88328db3032440a46bf85464b3a352c2a12551182e02682248c13168c1ed456d882a104c2508373098115a62b582348a6f01e403d94e28a3f02bc058826b0062104a276c2a50189134e2358526899b4ae4a9044c9842e09fa249c65d2a210f2695c827c878b1fd42ac43898cc61a3a1b7d4df11c10db619696468647192c1894315a6ba01ba175c161007252da15fc45d054a17043064235a9921a92114c1f30469087624b84d483f7199c32e86631d2107de0ec8dad0ba236ca0ecc5d50ba6369a05ec037017905960f58293045d058e25084fc828f19349f6854b0065050e924946d249904ee1b4841d07f104d62c0964e8263080c97a40bd8192559c03640b9821a)) (q (ReplayFast.packedGroup 6 0x51f60bf940700dd51d6224836b079551ae07781a302fd519e136826904161712a2cc1b328b141460b0815f20a151962a185c6993332643bb545b8be2171a900c2ad24011f063e08796a8a30cb434e544f81a601c28e6c65d2399510e198835aa34f198c98993b2a1930c5c1864ed187da1712650c5c1082532663af8c8185960c9a639c5cf0add318e24b84d098af4854626c4cb24353116324864106251ad616586b495b73d342b58f7a946b557c0384463807e118a42cc1ad10b121d60ad88748c3f033430f48158196205247ec6551da1059e07e81668033195400c43ef80fa0fba47dc29f297121d60d2936490570f8c01e806e88ff1c94365806d000a08c2001c15f10ea0f84978882b0026000ca5f43958ca654da0fad65f05964322035c06b18c614ba09bc66f0d320aac445406b80d6315c2408ca1026e3114445832d08c2440c56d413780d6315c2408461194632846398681107e1af462292ad15b501ae0358623026d01ae09b8c7300d6106c230848d015e07d43064387a0fe57243e241f59942173c0fa85a5194507d630c95790d0104de78f944282671dcc2f6406b88c228d463188fd11f610fc22c847f08aa115c34c8f1f2c5a31346508c730c86195c6518c990c9e0f1c33e883f106e1e6c35e87cb253e0fa430c84fb072a0e1c03585d91902126c26a81370266057c36f91c10d4e09340fa91a6a82719d4303869a946b28d426f9442a75f014c1d94c63a75e328ca09869d188a0cb40e284d918c6194c98f53afa8261a741968c45038a0d743bc883b275d511615a919b2d4d510e651864f29ca31ca1afc2b506bd50b63278898a827195c33795111945503e0278053033d183e05780b10c1d39b619a8ff29cb301fc042843a85fb0bf43264e3b9c7639b42828e58a817052c189474d85960cd43a64f0782c2056c78345478a8e088411b82d30419502632486410621501e38186c68cb307840cf955502ed07ee32c81fa8b27164c3264a27866a289a70fce1f1e5d500e0db8350a803014c0965339a67235629ffc1bb033d274e19a89d327694fd62fa938b0c5509ee12f827aa7df5a14795968b1ddd4f66b1985b6a7a70f1c72053cd84e60d6a83ac1c520e94f1e1d393c3894613029dec5ef0b8d4e9e139946ea3c748dcb0191e29d733ae41344771810a1dc256ac33b066a2b529c9c335064d48be0c3922ea71f0a64136538b85320a7c2e35389853209a29bfc25f064942e605690b8a6f706f40a84841808621029bbc1fd04dd4dc60de8105029d4db60df83508ee30dcc01945e98bd21dcc3b8536581da05029b1d2e315a10dfe1bf8410a6bf0c4ca57830ea4cb48e47ae83df24751d363a682dca4171a4c99692649173195445c41fb83f6482a309c2ab0c254b2e9658b74a6871994a8d53399a020cbc6555337866a0d728a4d1491e55387e7b28e1ea6673d9470f8deea643061427e531784be490a954c679256e193292dd25b25514c26676850d19b54c0e01c806ea5ff0b2cad052fd86264bd6084864ca5e702bc0568352a5c72e5412f8c1ea5973a5412f8d00a57f172c2fa8268a56f0b4c95b52bd809e500295bc2d500654abe02f96dea49f486c7c0924f225620848e252a999720d0c623529d866a1a4c9e383289deb3bd45d0528f8936145499c52878c960c3a444c33511120ca2616c335067630b2932c6611939498e50b85151429497e19a8324a26b0cbc5284a91a26a2a4428a8a86a4bb2a6c2828a8e987332b41a18c38a4b70cec19a8c36a4b319cc92941018202040c32651db8cb2476a92bc0b10182079a086c10d0c99494e16a830ea48b06ec1a95243a76a0cd4750472d83e61cb2919c335116948c62349532a45f12a427e522d894e104a7bac2171ee948ae230909ea4530b2410b9225ad8a0b72911c2790179487e30b86b2a417198471a4355815e02b41aa520796d2085c60c5201841e095a8ffc237062547f620e8884a3f70dc41eb51f98a6a16d28fbc1e10a5d472e1cd91caa3db14d49ff49338ba224ca8f3cb71042e308a4e0c7f3138144be8978280a3c30ad47f951db8cc6199463b51d5ace61a428e9c5a51bd5474619d93371169473e2d28c7ea33319448cc51cb872e35927b5c4991ed547263288217271d3d9624c8f649dc71744771447b890611ec06250e58ca243927cacf950ab146ee1d184c0878b18ec1e2496faa5625ba8dcc651042e4c9c89ec7f5261a0b8c16e81110c7644f42605199842e0b248cc47378e6e1dda8dbd3572a9546c69e18472a26744cc95051ab8f021b42771c6510d722124771881b100a186c139899ea35319444ed51a5aba212d2413c66b0592209a40cd5f11031468637187df0a35467608c9534a3371fec3f9877f10360d6c852861aa33319aca218f0aa32b0b2408c82de9edb085c7b65189859219ac40751858f3a1fe26e0c3971b811e7e235879ea2a714941b144b382324c9c7c793190965453e196957ca28b1ae489fc777127544f61c2855aa27714242868e1ca273216c89bc6510d7144d6284850d1509267e29a85b684ff085c4cf827ea26756dc897c73d0ff5449e32a90faa22f085cb0551118caa085c887d327261a1fd4883c2dd0c7615621b0c1cd06c14416a048620a2070ad49569101a17e0d6a87dc2b52afa43e635c832d10363f9437e50f788da588c4e050f5905a) (q (ReplayFast.packedGroup 6 0x304056835908fe075c29184912a523eac149805f0342185431187471f7e528c39f447f8b221be47d181b91f4e03440de8fa500f23ef4a948fab0526017c0d0870d0e261fb423f844f0aca5b147db45918df23e8c0dc8fa701a206f47d280791f7a54a47d5829308c2017c0d080c11d3e05642c88fb10d0e5b247db844f0fda1cfc12a8faf2b961d1a37cc0c1015a1be42c8815f1f7e50ac7d346f9aa523eac17482930df24f0c7d380d11d4a5284b6a56d784a23ea237cc6f926a654a47d582e9034241c40b280d32dab3ea41288faeada3189c24856cf837607047d3815f1f455b36acf826aad8b112ca9e8fb88b2b1654a9656bf81a63b1ab2ed45d1f6d4f0e0dc81b71f464d2c7d245ebacba3eca2c8d6c700b617ac7d381b9036e06ec7d18fa51f7a3ecca948fb11f565b1412a96bf0b2117ae7d885eb049a3eaa2f5c0c102b25b1c0af8fa31f621a1c06881a100b607047d98297037a3e9403c86e30fbe1b943f08fbd0d1a17aca6885b11f7a3e940d080c109ce139429181630a3a13bc7dc841906e64f0ab64d45d07a613941bd84c08bd715942b583d91f6d164614b868d00f2068406086e7108a1dcc26585eb0b223edab63c451089a3edc38f8fb8879f132c1e756c5818202b430a82551f5e185ca148fbaad7f034c7d756bd81a65a7ab5dc28b2d3d09261248fb0ad7351747da56b581aa4fc2b59c1c102ad5a1e01d9686ad53038ca0d56a586d20feab4fc24b1f5d5a767d7969b84aa3ec2b4cc2ab026a117c01580c492f3185c4bc5693860e055c97ac10725e95a2e7dc953d1f6d5a260ac815f029e3e8ab38c4cb2ce14b7622292dcad0f3ec41228fa8ad0b069c14487ec8c4b0afc312862301d15a0e03d828f270905ae0b58fb0acff3ee47df967d8b0254f2aaed3ed2ab959ee0828150aceb0bd47639669007659aab38c1571f4559be008822eacd70354038566987c23b1ab33c2730579599617f8fb0acbb0be47d8565b8e3e3eda00ac05f0dce4d3c3d4801507fd596603d96ceacaf554c7d2565583523ef2377c23326e64d9c00086eeaca7592c763564d802a005ab25c0db052a0f842b454e3885a538ab22c287269e5b0c0f98fa90d7e3eb29adc001001a4d6ab21d3391f6159061228fb0ab9b3eaca94c24d1f6152960e0946982aa4e860b78fb0a673068499c94691f4d4ce60d195551f4944d600b8fb6996b54546404cb386b2069ca944c338afe5732618d4a50189240e4818d4a960732d467c832f193d2bc664b8d4d065e33d2570cae118820d0c6594ae186760cd46184adf996a0cec19a8c3295ab2b5456b8ae106862c0a56acad515be0cbc57850f1944e44d452f4a27944e28ea658d25b267130fe61f834319613f2606893a09f873f0c13b82731f913f0e7e1827521e158f6b698f78ac6729ccb14c1191789540e14694a0a947114c3f6414183564bc49b587130282528c0bf4d2f80260f2a513ca27145113ce24c950309e5349e19a833b185d334e6348cd3065e349a66eccdd18f20cbc697508b8cc6422ab11c15b0969587600f8031076d576629c95d8a62f085c98b56198efe4f22b06c2cf065e5682b02c46b0a55580e15a932e9cb30ea472c55fb8a0a215a83dc27704ea41ea9a8c65126a1503601b940d2a9957de12f932eabe346f40af91209eb705748534f3d8caa4b3276ac6552af93b4e7698ecf9e7a3b3c1398ed49e7b09d413b8f3c9e7712fc1db4ed39da63cec13c8f5aa87b54f4a1e8438abd700c401782d6845b0ea41169516abcf1a1c87055e381060214a3b51d5866a475499b55dd866a326499b55d388ba5152ae4d3d10db156fe5f6846d175956ee31d82dcab6b10bc070845509194d5e9ab8556ab67085cb4855b1850e08c2ad4c1a903dd569e21983b090570354415559d883e2212acdca23042e2aaa92ec33b26252a46548925d1545565e165832b84be0caaacac5490b8d56362a485fd0b8d562e19792ccab0b0c04326513384be44caac1c34b02a14bf6187831303824bf40a8557b8ca24ba2abcc5cf2c093cd610b8f34aaef034c9ef55678bfa3c7a0a3d2b7028d3c3602d805d00c23c320eac52503a9557e02d80d3050a1b8a988d2f9092e4c42aadc343059e0c92aacc6530caa284a9dec5492779189631282be820703fc08184fc8bdf17bca6252878c864a1a65acd53196a0d0c621456988a215a2aa6c0c900e154d60d380d90dcd54be34e8024aa5b115c1ec532fa5560cbc99749dd8c7a1352465c9dd1176085c47648a9919622a410b8982aa5700ec037552983aa1d163898744aa4300dc044551b81ea05faa8cc15902a15426acf8268aa0f567c97254fd85261fb2a76c03700dd539605680c10919538e22a8ffea0a30074a714f07859e0c9a567cacf260a2bb2776d0511e0e3bb27ecc07b00f23f62a71c02f0769535e018802f05ae4fb215dc07b050a09cc15d47878082022a36dc7870db54dee082937aa9a7003c00a934ea9a3114c2f654c98c3204ec8fc449d8dea1aac24e93649f2b10242804f359e6a18cc7ca53e381a64f8c03840278552009aa5fc055044952f6234839329731864b0685568fdf1fbc2b754af8a2e1b8aa4cc80310bd3ce679c885ca92308549da548980aa1dc2247c42f091d43d632890f4a65b13bc8ac53138cca4c4c99653f180b64fc2a40c58925a951fe01c80ef01a2) (ReplayFast.packedGroup 6 0x15942c58fb726ea1c24118423d802a08f47d7829905363eb47d585830e420f542b296c087ab160c3908015047a3ebc14d8fab05323eb40f99135002a030c1ea4583820a3e9400a823d1f5e0a747d982991f5a0c8414d8fab03e60d5c061824901d600bc9c6870304ce060c2d885b3054313ac20c8fb8847b0a847db85831f560054061802f047a0f6a150c5831f563b1c02d81051f4a00541538fb305423eb4b5f80eb08a21aba2c1c02f0b1e5afc1ab81051f4a01e41248015018600bc18a83d31f6e15ac9b982e528d10d5e082828d8b063e9200ac109020e00bc2c6801525de3eda11acfb90aca54f200ac2351f7e00a401183150b1a031406380151f660a347d581051f4a09242b5845106ae3e9c0d1881086af031c17a96690ad23b1a11ac02900460c542c680c5018e00547d9828d1f56017c0828fa500f204240838249005e1cb430985b1108e3ee411a85930f4a19342df83571f5a0b940f993690e424e949c687a1270a099c0bd86e28b270c5400a85931f6508d618a8107021200547d98613108e3ee42b2858b046a3eda423c5bd0b261932309c72d0b1a00547d98109020e30cc30942358052008c18a858d018a031c00a8fb3051a3eac0828fa50492112440881a31f4e0bd4b3482351d8d204603c937305ca5292396c02900460c542c680c5018e00547d9828d1f56017c0828fa500f204240838249005e00b434b864d1f7a06bc2f58fb9089613bc37286e726a61ea4371826b1f5a512c9b446e38b62152440845eb8b7a1f822c9c69706120d5a2c6c28d1f56164c2c68fad087e00547d981051f4a0c547de81af2925164e76380d32d39163600a8fb30b1a3ec417d93388b1b10fc1468fab00be04147d2807904921b949c286e726a64e0c3d4858d1f7e164c22d84551f6e3eec2b5964d102e3b1a2c9c1051f4a01e4124843f051a3eac02f86e70f521634016826b1f7210fc03c824900be1b9c3d485b12a1a164c2778fbc8b2710fc017801d07fe0ff41b4841b076a3ed22c6c43f005a117c22e8fb71f7a3ee4277836b0b1900561468fab00be04147d28079049203ac01681ad0b26165c371936b002a10fc22f845d0dce3edc7de8fb90f5213bc423836b064217ac1ff40158dc64dac2c98597020a3e940d6828d1f5601e40848107049200b439685650b163edc9ba8fad04d616c42e08fbd1f72113c2778014a6eb06b412480eb005e07cc19096592d82060c224872109d63ee49c684190b62099a396c5930b2e04147d28079049206b41468fab00be00bc08487a50dce1ea4371936b01d600b47de872d1f7213bc42383211f5a09ac2d8881187fe0dac3a0472d9f4a1cb43f0c4fd08311cb602f85b10b821cb47d647a59f7a113c3a0d64f1f6d1b8e01781070212164c0828fa5035a01e4124828d1f56017c2cb86e31f7a113c7db858b2c9d165e0118029062a031c95780c508b23eea2c9c1051f4a06b41468fab049203ac0118029005a0c547df8593018e4abc0628fbb08ae11547db8fbd1f7215ac34684ef0b2e20443d294d10e8217ae2d8826b1f59165e9578fbb1f7a11547dc84ef26d605fa2c9cfbf0b2e04147d28079049206b41468fab00be17ac37287e1005e3ef42c9856b07ae3eda2c9c68d049253442d885928bd71144226968a8b2f3efc1468fab00be041401785650b26163c2d885651f7e3e940d6807904921b943f085ed0d1a3ef22c9c1051f4a06b41468fab049200b41358fad2cb200bc2c7c44708a23eec9618fb6851b59940848107005a090c1468fb70b1e165c326428d8212041c0168243020a3e941248ec72d7a160c146458dab1e0ffa146c58d1d8e3efc228806100f20a34b4393468b0706bc7de428d862a05640aa42498506164c7df802d051a09242c1824284930a341248faf051217aa2c9d6bb051916362c68592851b3eac1498fb3051a3eb401692e4a5bb1a6432085c482d706cc0d781a91f463e947d38105062a05ac0a84ea583524b7274fc447052e4e1237cc29f275511fe0b69396862b3b1c18a847f1f761be47db80c107c65ae218ac47f1f760c542208fb90df2596a18acec727863e9c23f8fbb255e54a47d58e9f00f200040058fa5037a06fc7d18fb302be0c54a5a4e9fa7863e9c23f8fbb255e3a94a948fab03423a7c9ba8fbd05260a1c2928fb32d9e01cc3658713259a075a9e1c47f1f764abc75295291f5606840db81bb1d8e3e947d9807905264dd2957c0d51d8d3a962b286f91f6e211606083d88df354a47d586f91f4607047d9829308fe3eec0dc8fa701b23b1c1f08443046a15ac7df847f1f761be47d181b91f4e036422181bd1f4a01e40d095291f56017c0e08fb305261fb43d98fbd0a4a3b1c1f0847308364b7430a86e30fbe030405f85650c221a2c28e84eb09de3ee49f89649007a3ed237cc6f90e7f132c7de46f988fe3eec37c8fa7088603640018ec68df311fc7dd84432a523eac0db81bb1d8e3e947de8fb301aa132c4224591889e1be47db447f9d8e54a47d5805f034211fc7d981bb037e5b3c7d38fa51f7a034403c85911f6e1be47d8825528da3ebc7da8287007a4d1a37cc453089659fa2c8c47f1f6606fc7d2807903763e9c0688fbd03823e8cab196cf2a523eac0d0844f0996250495792f11f5e1b2c9ef96d688ff5a742c886f91f4606e47d380d1037a3e9403c8fbd0342)))) (q (q (ReplayFast.packedGroup 6 0x57c114969f001700140638ec700b6028c7d18fb3036200349c293a50fda1c34362800b016205947da80151f560ba483893730536053c2b280690c264b547db40159d8e5a1c00580a31f463ecc0d88ec700b60014063800d0fda1b140b28fb5002a0c549a396891f4e3ec412280231f510596763803d046900360058fb301463e8c00280ab002a01ec03e8001001a3eb47dc81651f5207f4a448fb5046a1b149b381832c823eaa11ac005018e3b1c00a831500ce01b417a859282cb01f47dc80a31f463ecc00282351f4e54a47d582e902ca4d9c36296752cb508d6763800101463e8c0af94b68017002cae64023800a02c401141f3827e4d749ef414f81463e8c0d880051d8e3eec17a80e71f4e3ebc1ac8fc8804759d4a408fb68017028c7d18fb3036200140638ec720e20b940518fa31f6606c400280c701623b1c0af8fa705ea038c7d7800b1f6a51747db83e10b2e0004006949f289d002e01e806707c64fc4362800d26ce08ba002c3bd00163eec2c180231f6e5a74a948fab050e3b1cb5f80051f6a00f41f193f126b601f411a400580463edc1b880231f6e0f4c2c180231f6e5a74a948fab2d7e116c7dc807d07ae159400296451f65019e01e83e32cd5002e00580231f6e053c2c58fb91f7e008c7db8457062a019c1ea86e12aca3eb42d995291f5607cc2c1969d050e0054b6087210e524e343d0877304ce179c30a848d08360ff4275817b05410f562c58fb900fa008c7db84570b06019cb4e95291f560a1cb5f83150dc6596400283d48dc7008c7db814f8aca54b2002c5832d3a54a47d582871d8e5afc02d8015062a4d3c9b9800505ca0ba49a3814f1f451b867d981b51f79162e011965a8b075b1c7df80231f6e0a362c095868147005418a85828047005418a802301460a342c1d3a102a1008e01183bd802a0c54b2a8fa706ae160c7d14023aa523eac0118fbb077a5a741438ec72d7e005418a828d02ae054417281590ddd0ef62b583bc851b008c7dd828d077b002c7df428dad3a54a47d58fa3050e5afc228873f0b15008e1de969d2a523eac1438ec72d7e0c54b25802307c2110c7df828d1f5a020c15280c500c63e8c2c1886b0b2f016c3f6938527e21b8436293a5000a01cc09c822e851b54a47d58ec72d3a592c7df83bd00461b8c7d982ab0b2e160c7d1949b01020a322cbd5291f5607cc03d84431d8e0f84b4e82872d7e016c00a83150fda4e1437086c5274a01cc11781590272165a371d5291f5607cc03d84431d8e0f84b4e82872d7e016c00a83150dc61fb49c286c5274a01cc117815905d2165a371cec707c25a74a948fab050e5afc00a831503623e8c371822f26ce1b14a8c80728dc706c47d182e52c851abe14296668c4b10b4246461387c259aa2c9d6891f4d053e0ac814e8b1f0a2c9c2416b88860f74a1f40239f6e3eac1438061255e10fc00a83152ca63efc22e8fb91f7a01f41b5966902d61b943f6938526a61b149c183cb2ce20b940114205840a0c14121437d8a86158a005d69b1f5e3ec42c9824d1f56094c7638fa900760a1c057858d1f4e5afc3118459002a0c54343859106fa3edc309800b0aca01c430686c50b621cac2c795571f463eb442a862500fa3ee21bec58125aa04d42d7837d0ac5002e14396bf002a0c5430983c70b1e3e8c0af885527be002c84b461383d60a1cb5f8015062a08c49b386c527be05640af859782a23e8a2c8c5911f79164e7d882531d8e3ea401d858d1f4e188c22c84910a463ef40d485931df63e8a2c9c015062a163e0b781508b1b03943118459285116261b8813486af05b40a842a186a23e92124c1a92b3108f607386f8845341c47d5401585423edc2c480151f79008e11e8ec6802b57342c78faf05423edc1248fbf0ad608a400a8fa3062a16341ab802284530a847db80151f4603ac14c829d1f5a3ecc174822928b109262c78faf002a3e8c0d982a11f6e132c12480eb062a0a7c2cb8593273e0d5e17283568b2700b403d807d1f5a27647dc458b8ad6162a2c7d6bf0b1b00547d181b305423edc2658249005a162c2b58fbf0b1a01ec03e8fad1f720a944ec458d802a3e8c12481b31f620a847db84cb01d61e349cf815905ca1a1c18f458b8f22534c1e84589889e3ef21abc2e9069a3eca011c2a11f6e00547d180eb004600a418a80c7255e03147dd84551f7a21947dc42a186ae0a842c48faa854300547d182a10b0706cc7de42a1805200547d182a105d23ecc12483570aca160c2c582e5062a16347d788311f764abcb2c8fad2aa63e9403c934f03d61afc7d4458d84925afc2c183570aca59647d680151f460a841748fb305ca591403c96568b170a741518faf1f5a5afcb2c4583805e10fc1e943d59f6655947d64357805e0f5a150c02f07ae520c7de80151f4610fc0d984571f764abc124845b1f7201f402e86e526a615942c482331f5508f611e80708537513c11ec005045d08a637b822883070ba41174015805e08f47df829b0e823ec40b78015047a3efc1548fab03060a947d6936905ca0c540aa4183802a08f47df82a91f56017c0828fa505563ecc1528fad064207cc14f8faf2d7e0d5c0618079049203ac0178721274a4e34381938504ce060c22485b105410a6e00a823d1f7e0aa47d582a51f5a07cc14f8faf2d7e0aac7d980c3020a3e9408481070492) (q (ReplayFast.packedGroup 6 0x1549fe5083acda575a783c32f1e0d3c661659082904345848a69155219a208478c53d585260a3c9024af1ac6e13ea570cae115e14f0e19a8c80a77f191432596cca757041cb5953a98936145426853a186864eca9cfd1db0cd632aa0a3c14b028d42860d190a0868b06d41a2512f8cc244ba7d2c1a31f49060e1498182879f113c1e74f458cc63d129bac07b2abd1e1e065878680e7034c039535b88925ada8c9c0e723250596073816488ff06e423f435783720d5a9a3c0c929d94ce601b954ca6630a74922448f88aa123a0fdc68b03f53f6603b8fd8831306f40c44f8b8ca63e2a98ac6532bd925a632a8968a4174c5490551898ca64b9a474c67111d1361e32a91888a970b4c2a54d799af236442868d86a64b1c7ca36843889db17142e5845f09d94bbe327865517f54a8e0289330a143032c0e94edd8dea4e94b3794b4984309d4a904c1f809e0dcc21883b48c4b11543124345852e0d1260ec0ad015e3ae260ac1bf2ac9303615285c104e10c8e321832292bb257493f4c038c8219243c848e38a66238a5f5d337277e4ec250fc2b10bb2186a0fccbeb03f2287a5dbd18525452e862869676959b1944a9941f9976e07e42d58c0d0ca2300c5d086b9103616b460e846d255a2b325edc32f11c12f26196931a972311b483b95ca96fb1754ae54a1f8926307a471d33925f114060bc850091c30b3c98d48df8ca656aa46ec663066a4f24b3986929087137c0a8483fa67223da10ec23b047e18320fcc1f9043a3b7241bc3351dc1087626c8bdb043a3d7c40d421da5de307410e81f9184218642ea85a518291d662ea866110310e1e2ea8818843b08745ed81f926b5087656692ef183a11842978ba1056a07e461081c50ca64c945c841f9a5de307446e88df11c6087460f84df09b2222c09b8f1f176e287c5ed832d0b9e2fac3298497107e20dc1c38bc908f606841a58b7d17422e443358139059e0bc43aa87590eae1d7c41487d10ef24aac0fc84d503960d6c14283c3056a41c241bc83f043a307c5f584d917b62edc29788431df620dc60a8bc920fe0e443e2879b253d210e10e8c1f026e237c4719634907f087460f8bb7026e4bbc60e88df11c61184234852f179258d441bd06507d3066c21c421d97d60874230852f0cba07149778c1d0cfa210c3bf8ba112762b3210ec21d16fa19dc34c85cf17d619741f4421d843a173c32f83e9a5de428460e421d8cbe4bbc60e88dd11c21a7cb168beb182a4cf441f88370f361af43a987cb26ea287c26d8bb717b60f1c94f849707d2134410e839903661864310828b0bae034c9a3537597d60cb498d82cf17214d76328853325d258929adc4d91db94ce66d48556a64b0cd44b452ef8b5a307c2498beaa5730d24b2352af8a6615ba3a3c0d70e8d496e2ac95e105c14896920903104ea4942744ce891d1a177c7494e898ba6175474451e59d223a5c2e88e94a33f57c47bb512da38e44b40af8f82a0b301dc02d80c920b1464e22c96d0a26b1c843699420a25f14e42ef8570a21f4ae414051018cee0c3cac18312a1e319443298d6ca1df14cc4d8949910ed27062e989c12c4d42fe2e585c5212f0a943084819903218622c1c5d50b053b1e25f8ec6a0e301ec9d44fc38a5a4f5279dc0531e75397672e8fc31f8d403607181e69fcf014c25f92f702590b8616582e09fcb2afc0888e9915c53f268d190ff02be3d327dfc2571f7b0a9c12148d991b21fc27ddc6bd1fc93ee6329909512d13ede35e874e88eb110c23a4fb5968a16b45a146db80860e7436d808a9f67195488746f7842e1bda7d8c2170fe61d2c8834faf8a6218ccaf485c6862b0c543238f94896719542594fad866a4eca659c16f26f51d1e65987469f5704ac25f900c8007110c0014fa9834a074a7d3c2ab06a50c760af831c9f4b0584a3f463f8a66199c31f4fa38596489277dc6750c0a1a62763c0531d820eda72ec0871f8643bc13c910a9c7f021c13a91e2987752a41e94c3397520e6c5d54a3d80a651ea513c27904ea47924ecc04f28f521ae33a869c90cb510434e4855a3263f9c13b919e908f11542084831889655ca408d4c728e91ea612f90628f4b16dcae283248f2352a41eb4741985a30ea39fd25b19551cb6adf8be48e5300c4134826f054a0162385c409292905fe02180cb2ade05fa384d12f0ab11be623586188def1fcc3a5962b0ab11bbe2f8869a8beb3c2c9928ea88be717d42f946e387561302370d1010c350d7e15a835f217e186a36bd129215e05747bf45978a0a38fa2c9ce1b0a1a39122c8ce47227639722c7c6430c960c422c5d37b09ce19cc18845838a6652e21fed42f05b90f562e8861885b718ec29883a92a2e0b6c26043bd8b9e519218ac4090b950bd601984a523750a863248641061d0a6e1559588848b035c2c74235944e43c419d83431479001e22280cf083e13bc0bf870b26d61ea436b83f9000e022a114c1bf27fd059614f86270589053e217953100423bc2051c0d92939008e0278770802b0094308845d0b95003620194c4801710c4ad24005ab9a3ec4002828704aa3eba002c5912b9a0c540068fa903d60014057800b002a1b149b3944c802b00347d48ec70076028c7d18005018e02c4036815f1f4e0bd403386132cba3ed2006c2531f61002e0518fa3000a031c7638fb30362002c7d780e31f4e) (ReplayFast.packedGroup 6 0x173caed86b92b963cbc40d8461070a3a8c200852e86bf0024337869d065a137c78f85cf026e576c6d08d0d1afa299c587835f1fa2071440e852f0eae11ec470834b18910c9e2d28d94857743c44ed82bb1ae6358c99393191dd2360215dc9db062a0b6434090f11e3e173c19386b910360aec6ad86f91ad50aee878868105b20c544ed832710924e6499393190fea1ae440d87e711160cb45d48d031256342c1cd944d09a6581479784b72772035c0d4863d095e112c15d832497531a0416c831513b643c4445832d17523574424939911160cb41cd8cbb1e5d2ea6abe932726323ba4582432789be2ea46b4884927320c9c1658baa864f222c1968cbb064e05e427e84ff094e4194209956728b235ba5d4c88b065a21249cc8cbb1e5e0e6c5d48d5c9977125431e963109f92ea69939319092e3ba4a808a6102322ea24edc31521e235b46af8da10d72206c78f85cf13b61be46c949db89be35f45338f2d17650c5616c868121e2363c4ed95891a2a21249cc8cbb062a313a5c2c5cf103d0c5633b86990d3a173c1968bbb28de320412c8179062a13fc5c28db0997721249cc82cf1e0e4aac0bc825909fa0c546c1849523da36c2625d5110cba3602200d3010c1a1004876818d086d2e161f6935093b743c45c289db1ae92e166c790f113b643c46b2932726323ba46c142d99982312c65d90f1264e1fd498c8b850b4a32f466184972676552c33382d92bf934267a594fe8d031a842d686808d431a845d7cd8f23522eec585d4a3162d1a8666391a919811a0634086a1197635b45d582cb160e085cb48956e8d431a0487886a12a9a36246c68d09175e2c2c10b881f105a3c442e790d51b155536aa695739b422c548888bb8aa9b5534ab9957b95e644445cb5573a1f6126455f82cb0b4a2c44afe86671611553668690fb161d4ac6aa695b68d43330441687f7170a2b8c2d282172a96330a340c6810d41435639d87f72542156412c85310b8d1a866ba95110cba35a2340d0f10d421a04ac48db12872435248dc91b23f11a066d186b910721a046be4dab84be4a826c7c9e91b45312e878957a8d431a8444cc9e91b1d1a8687895732af6312c33b86890eca2264ac48dab0a9217f42e382590d420cb49588324ab1343c44ed5583892635fa44cd57b0932226495895fd0cce360aa1ccbbb042e2c5a958c2cb1775312ea1c86b90d1220e43b28c4b2b064ac468a5583a5560964abf958d1b55312e7918c4aa87312642999583059e50e2ac1d42d189d55ee4ed8cc6aae755cc7918d9caae750b46d1554daa9a1feaab7c5a51add426684c8d6aaa730e6c1fa908f2a713a8e00486752c5a3bec34e85cf05563a8cb1a50e9805a43a26d3d58d0a9217f43528da6a4b7085c08c925aa9e3180478f54d1875e58e42605433a716037c16251cb9aea472c6d153cd8c8e190427d85bd0d314bd634393eea40319348e6c00928653d467e8913710350e7e1cf893a877b09641de4f238bfa58b2411c8230df13b36aaa816292e30ad41ad839f8ef61af47e841f381a607ca10dc39f073a552c99d81150435257e97a8150926714e4499495b852a53424acc367073924b6abd954a91373cac7c085251efd20fe1cb8533107d018e3068698801324b4004895b1136018c0048f5112bd254e32a932680c71a1c031492d801227a42d2895e92170b2479348f5865e4f3495548c38ba207e2441c5cf1fa102ae2998018812f025c03740658a665702031c89b00c602ac7668883022200244a991cd1215018e031806511860c3419681c5125a02ac4ac8ecc918707140558ecd001224b446188f492b30024a7889529107018c0bb93ef1105230e44d865f0cfa20e43a5806505920b749008970815724b4055867300c6019418982c700120c3419685ab0b4a2564461895b0ca25a441078f2304ad02ee29983c70aae552443b40ab8b4a16ac2d680bb0156019400488f512b62564ab782c504ad55be107954b0ff61d44785889aaacb23fc323950aaac719444e1555f8b8a172c1529508a77f0a8c9df50a5a14a0d6aa5ad4491115417e20f86d897e7417ca5a8bf2aa9b1cf413d553184e63fe27efc37101620f4a6dec07700fa3f7a42cc5251b791da625284c08e0706b442c83210ed21c0c0c05115a2420d6488a55298c9a12a625484a7006554866538d57065e33f2a8cc4470c2e11e2a76c0e30589534e05680af01361a7aa1ace631c5e14347425407a8d6501ca4f4f5b9eb63dda650c45d19414fa603c93e89b7b110406c8249286935866b08dbd072e3732a68c0c90ad152e605680c1092152d6604851517c9529628485051b09528e10b91ea8247048c0cf4fef9412283450389ff1fde27eaa50c4fd0c8e171a4bcc44712f141ee83d800485fb4adc17e549f807203440b0806ca93b01ec1429384a3cb039c2484e899d124792809c07b00ee404aa4dc6510d11526697c87c107c91f963f28526a9271174b2454838a665892a40c4092989504e1a49412a8ff30ec2cc546989361414b314f13878e199c3f887f90ffa1e749578f13253d516633395fca8330b54a0c54518b9e23fa449c8930ff5513eae895d6a89b11ac310544b87da51062fe94c4a87f1ae4a17c77728a24caa64ccc9906b950ae22e8410a63b4c7499b5429837621929ffc65525cd4ff612c9594a2ab163c1538322a19b))) (q (ReplayFast.packedGroup 6 0x512434e54f584be56f2a79c5ab02fd264e4c98db6a9df097c59b513b88ce37622c8ce271ce214542c84597a276165c2c854edad2a0f747bc50f7853e1832869c39721a623da83bd07721ed53361cb8db38ca620b479787f70c72155a0ecc1d91b6552661e39498a6570d6437490fc9bab36b47478b6b2656375248dc7f3100e246cb13426184c25ac2a64c2a90d3552261a188b4a8ff0e941d68032a8cf126c79b413d867204f41785459975218aa116c20f022208b2a26d37127dd50fe0958125106550e62368b20a8532cac1e38b329aef05fc6bb540b8b9e0cb434f53ababb64aa235ac6550d694ea606d9518a73f19749cf53798cc64ea2610c0c918410e06323838083ab03640ea400381a2000a8ddc29d29d936960bf8da49b7b01e46de4b1586064eaa251c4a32375127625d8b1481f303e424e53518ca24c9a51ac05b1469050607a8140a67b0704b494979851625e27c5c3911f1518fe328863e9c7f0ab471f45eb81ae5a12051c1a90145001e0d7800687030e042f54569852a15a279bc6551e6d07560d481d49267199c499532b88d24ab2994c39120fe0b9c70c47698c861da2537c397072629ba991c459091912f632693ed097a4eba989c09100ad135e34684d6a56f124421b52b1856a4f224eec13913ba4c6a195d4290d390b3e167832aa5533becb16860716254a8e2e98e7aa4d72ab4518833b14ad496e0e0869ca2eb45d49358f7724de46f48538b0389de501a56fcadf160525fea88865f8cb6197a2c9c5930a1225fa638c1b308a641620f2c1e50189197e32e865f18e148b60ef84e495e3190457851ed961a061443251b782ee13928d3c3911ba52bc63238af10d31469605882c4a28b593c34c510da8ca51dc3008410a1e702fc4af50f1869217ecb234541874e15027d5c223044200ca2a0c541075e3eaa7d3c1bf1f4d43b61d78832a1ab121423e80c4a15b19dc1a5869ca13310440188268a0c7519c2e44fb9894219327d5c4a511453d2ea93885a9e8f0d240624f21a252057c7bf49d9886a276421c4f0788ae30ea0f7c1ef05013ba62498bec9d5f0b54a054ea3a76a55449e44009824a00226d7c7850c99356e84c8d5a9b4712648d2930498a331446278da3177650e477e4d7b9af2142428a8d7a9b3f04e48d34d95827214549894c51aa2605fcabf8c50862b0c54a624d93ab3e09ba6c6c6512b8535c644581bf02c505fe0bf85ad1ae114061f685009b17097c4914d719ae2368c5dd8b0b9616331a6c4d1eb198d35c60bf864f0d7220e499e85a32b0535be12f899e9adb0e14ab14d6baa5e1a6a4f7c9ef103d35a612f94d49ac7043c37180329abf53944324d5d998e34541978c4e9a231a7c0dd809a9a170c0412b4d039f9643cc13b910c99770b2c88b4c4b989632ec20f841d204d32ee93a84232055312e8169285084249da586d36d0d391df66258db48d431414afa43279e8e4c9a0bfc17f0d4213741934529842e3e8a193c5292af61df429486a1064e29a46cb86510cde50fa193c6a10a521df465d8d03059619bc193865123d650fc10b89f8864f2c3410b9691064d341612f85d120c63abc7e84d038efa14a43288bb1141e07348a28abe997719443378a3f287e32fa3beccbb0d4114a63508a671a1a2ecc65d8d93198235f40e6817f11160cb49958c990efa05e43f581630a52362265dc4d902fd238619781cd26522382624c409288130c643282290d391da6323864b28fd00260048768982b0024a9444a9801212a25d7c00925450bf600482fc828f00240a344ed801213b25d5c00918292ea60048f20962b00247d54b13801258d22f9c0090be52c260049698960f00249bc40238012008a4edc0092ab925c60049488847b002411e429b80120a6a17ac00905e924ae0048c30914700249544833801253ea3b8c0090ee111ee004847a8f0b002495b471b801220ca385c00929991be600494ee8ddf0024a7940c580120312019c0090065129600484a48d5709443154681873629822ccd57d162d0b6627e922d09fd05fe0bf85ad05b1100624b86670a664c521c7d3231e1d0b665d782d886bf17c4204870b11fe519c32082a30ddd0c5638f8598857753d434c421b8be21a649e687310c8619dca2d955309f905fe0bf8d6d05760b6434090f11ae6341458382b5043635c45d582172561086e5838409288235a46b78bab0a660b2c10b82630ab212543f996ad10361184956417faae60c5415d82d90d0243c4200957b21e21a0416c831505760d7c20084eb043635ec58482b51f72072458482b508362124344882d27321cf43a887f7103e173c37e832d175a085c64096a705020b84077817e84c714cc33391b684370c5487882d905761a0420084972a023cbc023838f211e0e14878882f0f8e20b43fb8849100a1ae440d841b09d6572c40f8461114622849808b130b4a43d4a648b1104c61e8c38d878504361aaa200cd0d161e0ad48568689105e118439e87c71afa2c3c97c8385260210f46cf808704be09f21afc2bb05b20c54340835f08020c54340866f05761a7419682d9162a2ee41658217222e4e6c6d78179095f102427f44018d020b6418a82bb06be19bc34e832d09be3c7c2e790f1095e10044b88b08895f294c57984af172e14cc92d44af95e62e5c68782cb2ace344429a825f0f49100609b8f1f092e) (q (ReplayFast.packedGroup 6 0x378633086631bc10016002907b04f2424a7d0c95f261605423b6c48920a23f9c0a893ef14ca2a448ee918d21961db47d0568ba8125622833d25920cd4abe1cb92aea267085c89956898ce64bf6323864b25f95a1e9bd8162abe354942508ed9024a57c40195685872e2efa701c4971c065a82af6c6632bd9236646c96a0acff19447cf4bb787262edca414263842e098aaf4c85b2bd13d8e24b8f629e973d2c7a252af878e199c97c87c510064abc34c54198a1a43ba992c4970cce4c52869c21721a544ee38f932508753b762368ff49b833b746e04db599ba30b2550caa11cde44ec6da53d3a7a63a429c8c677191d2d9677f92eb138607e410b8b64a6270eac989535f8ca24e42976c0510449163e0b8816d09460c342c7823b046e1b8ca0c92ed01893e1620190628def1fcc37b8f852d4d3cc679880fd26bd4abe2e792aeacef037ca1994ad0541591685686772c8959d61a590d4ace70d4c2c75671805a0b4c11b935ea397190c32391ca995f07740f1819b087202142018cae91a70244469555daaba10d2087c54f0c92191c0488195033a043c394557f880e00ca9e8d3d126715056250950a9a4f174caa294151a4e216a895c0c30806418c20184590869433e895957f219d44ae0d581af225559be06d80d31efd59a6204818509fd472e8e5945aa39319448e4566789361fba652c5331e6d246e2e7891a80d701ac65256658b9e5312684c65d1a11598e85686772c861a622fec6770bfa08fc18a4d6782fe359a789cf132905597627592d6acab096492f54678a66519a8e4c217257529be29991c894cf29cc53e839114cd1a0653786809dbb154cb2a454d85d23b72205c54d08150e0622e8380aaf71534abd49dd8cd627726b1c4a31ac54d5e3289356893b049424e40f980ba03e2131c65104c53a9606c8ea49743198c5d04edd85263b72b2dd6272d423a2ab2cc8070b6d595e3af946eacab0e6c1c98d76abff3cfc1ef91f0a43f0a2c90f55ebabd63c12a5dc699297614baadbc3af074e1e14adb50e782ba439a768d5ff218e173c768543f892e1ad26eacdd51aa51d6e061875a9997191ca1f84c0948b332c08c8a44abaf2f74aeb8bf8a45b48b429755c9ab9252324bfc59f12fd594e7028de3078e35cab27c3ed2c9d2c1658e83c71609593e2e7950cac9b5194a86826901865922b25d5e32c853d1e1a58f46ac8b11ec1a4869cac87180c30080c4ac835684abc95bca82319aca0890909c6b38d463b8667193938d6334866b1c6958e615a8eb6a92b17c4a4a85c50c82472ab02c0e70915208e4119604a80b50145ed563582223d82b18c0af092158ae32985d5103d58962e895bcabe312a420284faa7a74f4c6dc54598be256e486a9458a397323c9b64e07826e18326f2cde51c0e0f1c6ba4c399872472aa0fc651283d57b628a868e9207240c7435589846e08ecac455e188ba1a62ae8c6470a9a0ed426055cd8b96171430192ceab8744341b99476a99352b437e4fbd84863ef4a6455c1865e2bba458c8b10ea956fe5b68eff16c14db6962934d0d35437e1a68d6aa0d306ec34e4f29a6da1a7a776c5c70b921534208440b881618042e24a719dda41a4794815d21bd29965388a648c2700ec3095079a0f641e238ed3ed0e39563eac78410ab6f12e432655b1847656c2394d1cd0e5200caad8cec309f956ae3fe8848ab3f17547e84d2788c2246a647c5f10d3127d624089f4987f323c6938c3ea34f469c6d255738ca6207a7afcf5f0eed552632891d0aa5356b484454ef81ce383a9c5cc032a514afe06182429db739740ae8ed2862b152418a4e3b903e2b72657c5f328b10f6ea9e83db006232ba531d4f715211a06531868114cd383e9c582c49c1b576c25484fc9b8f3cacacf91be934b1e84387459381863b6a2c8c5910b26174445a8e3a8ab314cc2b795490ab1263e70694ef19a1252e4a5898f1349345e2a687298e5255ea647ccef1a860cbc6474cdd815e02c43084caf8a9a4afa616c29f05890d0e1a18cdc8e83188c24443438e820d0c6168cae9297384c4a58e0e8b27164cab94cd38ca20e5c4e14c399a2e371c6ff4c2b99a630e419a833b185537462e594ed0b89371e1c883971ba1345e1c983971b7d2a866e58aa098a7371c629833b1a2d32c64f48cb0ab3f0f7c8e055998b5a139a8d2c0c323490f6e1ed964f2a7a030c83152bfa57e1712860c0bf015a0b12566c2b515993d867b090c0ab1f180434f558984d20052ac1c5d5268955fe0d9917eaaf7101c2e552a38ba24a8a2c9c5931caa141471b55738b2639a27adcf5b2241559e1c9839716354ade03f8085015202dc95b51139dce4ef4a9e4fd395520e5c5404d999fa6444c13a911c9acb00bc1db4aa19b6a35942358d9894cb29a4530846b14c929c6ab38aa108d229c2a94c71f2a5155be38f95872a19549ea938f4c83ef057489241d983ee0762ab3c46708da29da9f8d6b527e20324816555d8e3e2572aa8c7710b9555368fa8277247d54a6ac385ccaa4f48541f09218802b00542e355198e3e1604a8654ed854a09a2923c053076d366e06480d11fd535ee924924707be3d9a6bccd7b1af252946cd4993807200dc00241f783ee264aa0ac5d3103125764ae94ed282a3dfaa80d28b250a16cc91e5135875212222cbc1eb226a56c22c8c5970b2153feac38f1ea9f7) (ReplayFast.packedGroup 6 0x173c2e985d51946520464e46f78caa225225dc217059625ba170cafd09b60b8451c8523087a2b745c0838507522be4b658c9485c32bf451c82e10a5a12fc0cf831f28990b8656e8a390a5a2bfc5c08c37022212046538461120a12ec64a8ccb2a2e083c170874f0d7a2c7225dc481194e28e4230852d15fe12ec5c086f710362c769568c4695ff130418f90b527dd2bf657e84db1472056418f819d15fd2be60ac831f191a044457c8afd15ff056421984c1216a14b49f74afd833614ba57ccb81191a044456e8af9033e30dc296843d070a0ea42948c9495f3056418f811126e2063c9f74aeb88464b7c0b54a91815e02b41a64833a8fe20ca532c0cd2939214e220841d10a511d61ee847492c71e0409d488d8de21e24265844f1a5e2502434d0e90401208e6e98c55067634623b7c1bb11151db692b8cdd12c61842394d4a922891bf6783852e8b9b3c147784591803a35922c5c5d5073d13a67828410894b495ca1343a3815e522a1c1c29d0df90d4e8148ed707be409a17ac05b00c23dea0f6c45308a24a020ecd0ab1dde0f7c854412b803a0b54a3d412594da2ac41e38a8e8047008c2d284e6804707640f684e70cee59c401185ad2d1253fc44584e31d8e0d2c0958125272a00cc622838320ca05fc4ae91e525da095a0f9d1931e3d07b60ec802309ce5a2427184c111160d241a594ff0cee59c40bf81ed20a205442d684892a4e3dc424482e504ae40349f792e514ca0b147bf91f3247a031ca8141ed91165a242d686772ce2128c37182f51ee21e142c58257062659dc8dd937b033d076601184e709c616b47b8825721824f2c8334023ab32008a087d5870d31029e0b091c48047138c11f823b046e092c12385af004605fca7f80a70912257482884b91d8e4a5c0ec810f24ae09a40f68d710e1607cc36b8edb06a6119c2348b5686a750e459341f3891229947bf924d205a38fc05e41ed838a076433994031e3e222c70385cf05360c040cd80c7240200d45db882313f62c7458f8b210a0a59e2087c489252e0b948a493ef14ca3dfc92691f3225203b40d281f2814f53fc0bf8673014e129408784c112ba049439481ec863b5b4c0af83df22490c2eaff91ee83db018c0cbc4591e3d043e13480a7094a106c33984ad05ca0e8c76380330f0a065c075864d0b6207640878d63062206fc0c793ef1e3e590c06381ed061606a418e84e91ff23f2c80d81f31dad0c761728eef20fa426c0f99052861746cc8cb91ad1fd60b7e14293c083db42c481784e923890766183888a832f35ac2a89584804708fc2d78673048e08dc011864b094a1e4405384a10912191c11f84b912ba5624af940a782564c4a034c4590c21008e11f8247049608ec11b826900d212240118025014e4eec0cb8ec712ba3f940ec819d2449065e9dd802502c6063c0ca8196814f08fc2d786730046162c0128489047608dc1348247049657cc0538111025600cc763895d2a7a52a47c88868814f57cc2d78673004a122417284c1070a47ec7e0929710d219540f69149032e56940ca80ad25e645d43b6830b16aa0d6488a8f67014e45aa0cbc19f032e4dec9f741ed804a0714849819b032e3b6c0f64023847e008c6ce958883db1ae444687771036270c6ea8aeb266e2bfa011c23f004604ac09291cd2b11008e11d823704d208fc260905103da0b7cad28023009e3374ae885cc85bf08fc11d819f26f63b0cb4541eda4ae49141ab86112c9250242e64197891229947f7924d1c7e40b2034c23b046e09a411f85af0ce6091c1258ed903da162c01982f5074657c408883a30ce657cc1a9864d058e0c041828197033a57cc1d180250ede52e4a9683510706584c6bd90d107da371c57e82df0e924acc3e9806906b21644937406995f250d47698d03152201a418e4afd9dea2fcc1ac926e8edf009421b953d2a99065e0129257032e509c1ec954c86a7300c4ae94b9272a0d4ca04458b85aa4c3a0f6c23f046e3b6411d8269048e092c2d894152b121ca4298864901d604942c58d63060e2bf46bc923f22fe49bc8fa81ed0edd2bf675e812509820e149c58f9f011e002c95e819b0b9245d494b91490b9e2d546c68afd1a7a207c7314b5591360bac4cd4afd95fa43745aa4f9f9d7a04942608385033e07146c6888c8b173b0c2c54ebd8caa3e7c75e488d911a1ae469e8e63227e2d52434c1f917e621a22b4cf81238a486c946928101a215a297ed59b1415454632192fc976f0b9476991e31a063b6c9f291509047208c5a18b5716ce2edc5af482388d2208c36b8a02ad2300b400e8224ace74854227921a86170c2c7d055f3804a07646bc928ca86b3e0493c91c52d0250d2aa6c4c112ba3f940ec8d792a9a40c25b2c65116c94bfe32a92fe9c0f381c78f48339066158a8aad1552ce556de33b855f2b6d3fbe7f789f8a77754f41eb837b09f526c69dd89b0ab6354f4a9691fb0869551eb22852e89530e14107837c848309042545435807a4e02985c54311fd149e29395471361116e22d84eca1db43b466551dd8abe332a7cfd22f17e536763239687281256c4622488dabe650d44468da51b3a3e7c6be4f718ce659c4b448225297e3dc2419c0571065435686a843c875b0e941d687849d03175474050cb8ca619545eb509383723e8283dc48121b13cc633c8f3086db4e642e7836d28dd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b3c3de8cbc98a3118c0568d63268d01ce0e89219088a118c0568d090f6e1ed436486d300e6482406f80e32002468c7a6841f12e631449a34d6382b24e547e4407383a24864144921100e640044208fdf242501ce23180dd1e9a468c039949f02b23f24a3990869aa3019c9094d0988c6074490c80c708e6107c20e90012426037c904828b1a1134be0e892192436118c662900101be03747a692091a5e4ea467b921d242e162442992129a5f3d3402d91a303a248642228463018e1ecc000c00127d205647e48d13a6f64562000c05b0f6e1ecc36480a3000201ba67bc46303a248649d4967d243933160e892192436111423180c7016201dc67b90ff00ba06cc3f68cc499ef074490c921b088a118c06380b1015e02a467b91a32d523d34904803700e2221436784230f7a484c9d48d098b124872683cf4d006e074490c844508c6567267bc07703a2486490d844519ee028c681c05b1e9933de23181d12432031c0588cc58f6632f623984231989118e23180b1197a3316a2e9212997b074490c8c9d87c63d32231c1d12a4d11461b98ca108260ed490285b10ac2555c8ef41d181c240047a68c9d291a3274228921d1e9a03948d180e12002039c9048461018e02c405786c50d8e1b243c086d308c62fac0e89087243632f4a3692130c46160409a953d0c1a0d9490b85b10842112c1fd4cbd9e9a016cb08967300a62994902835f2842477a1afc56106bd20561af920488c73274228921d1e9a03948d180e12002039c9048461018e2fac0e89087051a32f20e8c6cb0e261b1c36986c500b63ac4231881503a6074461091df055e481460688570492485a65ed215193a02b4362921b111a51c487f4c9d9e9a03948d180ad1859114690d845101ce48241458f4d00b60384800803700ee03948d180c7015a114c0d488710d923234b0893db01ca02c40568159290a3f22646cf4d234631569a38c2d82b23f2460cc16118591146a36921508a2039c904828b1e9a016c0709001006e01dc07291a3018e02b460c88710d924f6ca4f8c5182b23f24616d395210d306607291a317d706a490d4bb9881223fc85f84ff08b25aaa5dbc1d326c208ca1f9c27b07e61ce25d9cc2d29912eb63b781e696d30ad47b44b578a7258925aac40328465432593c9e911052c86308964b0c1929a64f48d5519460cbc67d4883910633da4e1c3ed2771220e60c88831cf2481c8f548838b52270c7488b69183219546a88e8d2afa1ae4196832f1036327444196469387306453489c3276929a66a8833514d251bc9cc954294d329a41398b6894d3354419a8f3c93874ffc60c495b83f64d1200ac02505521c0400a49558ac20ec2418c037019220c24a8c369084220c641891ab0115234e25f9400912b194486547eb973e28740e68c008efb12e41db40059db6001483c47478bc20fea39fc0330f0a47fa2f4c29708a64fcc34685e88d9b197433e46bb8d761df2361cea126091aee33e94f31b6e1b0c35d8d972766216c2d591371b411aee35d8cc48d873314a798db7066a344a35dc67d0d7613646b946bb9772137c0fa8a688cfb19f45d646ab84be4f64982467d8cfa35fc355942d1b051aae35585ab1af91aae33e8d7f0aa605fc6c2908b197a341c35d86ab1b011aee19a86552b051aae4a889550cfa35fc2a9817f1b0a422c65e8d070d5616b46c146ab866a2fac7058f350d864d0435d80d703520a442ea8ef68cfb16946c1859f02fe36149d888392b462eb2242c3e1090918263288655176517ce77d90ad282603122c7c2f7063d157633e93b10ab915a66dc8d15066a331a2aec65b1b59153607686cc890b264c0374201932601b2085c64d0402042c4b8447f8cc21a3a23ec06100fa11249c243db850e42ea152cf7d00a33e042778f1a809b54fc128862b009a0a941d192ce809b0a949bb85ad03fa16a41af801d00420154028804d11a611f43118629048e094c30486bf090a587c0418269017e0a0c1a8819f03ce056423f84e10b1e43446288f0d2c22584c1a98d7b03da41644388f770a9a3c22152c2a50902234c2ae42a58b5216b40fe835f003a0154028804d0d7e17cc0cf93890b46091c129826926ee0f6c05f8283054a0d447b9821b0a46185427281590d5615a439f87eb0d1a49443a391c68fd736146d28d771b7234246b3473fa4223ddc934902512b649c2355c2f51b8e584c1a98d7b03da01dc065874728ae06a493745f38106078c0ee86ab054a17cc13846ab8a5a1aaa2aec5a906bf07f411242e185c2329c1af8b81186e0b2c20482e1194e17bc64e85a9192a32ac33095fd092a542a170c73f16420b841c28c950ca21024a2089c319390b865908c9508122b7457e8c3717020b2c1709441282a327471a8c7718ce125c9af42e185c2323465588950fd6542a170cb21192a102456e8afd260211841708c7718ce313c1cb855d0ff21fcc3ce881b253e1864b328c9c8e7f1cfc6234b21988e2e0432a930b0b9e38ea3f5c4a118ce31dc2868f451e9621841c287eb29f24c0231dc63b2caa3eba39fcc3719561cfc5c086550d72212442d9399278651bc0bc825909fa476c32386912a8a173c2e38ca2963f125c8464b1d810e10a257fd61910492bf610b8b809237120448d862a95f3085ca474a398c32428c2da4905841e47aa3d8c6b9105e206c3d88ed0912b) (ReplayFast.packedGroup 6 0x48149ea832100e63354277921706f24854b3996110d6d01ce19080790a260c8403c81810e064daca574001800201cc8004001a43600048d181d1243214942228463018e023423987b50da6022c01b8f4c811b074490c84232426028c0e892190162106c20f9649242d000600080b1015a02bc38580e3200248240eb81b50daa02b405780b10e1640047a680370146074490c80c72966417c0469213242e106cb2441b5836a421c05680af01621c2c8008f4d0002118c364934702ba075487f41b5a436062c8ac81af000206d40ff80ad015e02c4385900100ee3d3401b80e32412074490c921b088a118c9f8828504d248120dac0ad015e02c4385900100ee3d3401b80e32412074490c921b088a118c06391df26724fc413c86c705160a14369921d240a417c04683cf242d028e27580a18002118c03990010142468c7a681b503aa43fc1af951b014645621afccbd0e09028e07192091e9a118c051818b0e2e057484341d5820e0d5a0dad21b000206bc0d981b522b243fc90883032aa90286039900103a2486490d84450002118c06381c50a4a06a40509211162a43fc0ea921306be146c3f187151f92074a1afd21b0162132ca2e921483ab108c8d888408143486c0d481d1243214940e280732002000406380ad0142074c06ec1591f92041c0a840a1a43606a40e892190a4a01dc2228463018e1c3438a87d90f7a14743b584730d161a3430a841f243a183c90b85c127aa33143f68061242901ce0e8921924361114000846301be03747a692092346016c0508b1524220d640ea80730e1902860e89219243603748d18525018e43fc7e48fa90e221b24050427186e6485a132cfa522b1075e13c827523be48140ff826881470004322864b015e09d4a84920481433d3423193e080e70d6449785ea800302c40008073242a0a341ec87690af501ce05680af0162074490c921b0a4a468c38590011e9a00dc071920908c601cc90b80a108d6075c90e828b27c648642119213241209e413a91df240a01541af40a180e6485c05680af0162074490c852523461c2c80080771e9a016c0719209088a118c050827904ea477c9028c0d04e248742d8828b0c2e25e4428851128a61eea050c0ad015e02c40e892190a4a468c38590011e9a118c9e886d880e7074490c85252346038c90480ad015e02c438590011e9a1114231836b083e01cc82f86d50da24e0c3c094750a0a0fe2039c1d12432107c23180af04f209d48ef920504e216c41fd8cbd0f45000690d8073242a000480080a323460284683921681433d3401b80a103a248642228463110a075e07192091e9a01dc03081d12432111423180c7016202b420d8423079e484c9028373050a104c2d881d70e5e4e3439986c90dbe58fc9a381af21fe0564b3d915883af09d4142806104ca555c0f491df12e232f453281af0366456408290fe814701dc03081d12432111406381a903ae4e140518f4c83af075c7a643cf8836108c65083732425075e0d480a10b9e074490c844508c6031c0588eb101461edc3ee84730836107c211921724260dccb248ca109d64f54a0b851c8147071423180ad08a1028603081d12432111423180c7243a028490480e323463d34051921706d6107c23988590f6e1ed40eb87a10e8d028e90e80a124123d3407191a300c2118c0e89219015a028c1e7876b0f6e11463648c54879f028490480e3234606a47a681d12432111423180c7016217642ee8aeb2426075c3db87dd08e6147420d837f89d659220ebc463015a4e0c36483cf268e43fc0ac8c188147468c03b81d12432118c05680a30d8a3232050c07700c2074490c844508c6031c14593a90f6e1ecc36487ed27d206cc8ac8f4d21fe4d1c007c15926f50006039921500c2486c23181d12432037c06e92092346000490b807d001e487414586171d49003e90b8f4d03a2486490d84630142003c90940a1888a00f48fe400fa42e01f406e91a30352037c9048f4d00c2074490c8463016202bc0079205050a213475285650c2a3374306947702fd003e027921701ba468c06f92091e9a074490c800f06be3d3430991de801f0dac03e81a900c2074490c844508c6031c05880ad015e1b1436586cf0f1209242f587130f7a4fdc1e5921108f2159426586150562337430690ff03ae1a5c2df815912bd000606e91a30352037c904806103a248642228463018e000436286cf0d921e243de949d014211cc9d4920506ca106c650921c800303748d181a901be482403081d12432111423180c7000211cc23c93a90836185490e837f240a0a14a4e800f270602821bfcca1057e15fc782400f81be482403080c70162003c1b386df24264e3402784508143118c0e8921901be48249d4921d088a031c239841b2c6e11e430a80dd234606a47a680b1015a0f2c40b84cb0aca43fc15f8cdd240a1a2c9ba87df0a3a13ac1bf84110c9a00bc33b8156800303748d18f4d00c2074490c844508c6031c3d9800101be48241458285243a48142e0851f1e9a0744628921880e7074490c921b1a5e01cc90b83790142400406f8f4d24120a2c1428cf7243a48143db8ca10d9231462188d508143486c6978f4d00e6485c0508463018e342490480e323463144843816127464d1a684c46319ee1edc65ec6c9267131460e89219088a118c06380b118a2)) (q (ReplayFast.packedGroup 6 0x324472400f801e48247a681dd036a01540019087033203bc8ac80ed21fe001c2b081470e2e09d440a414780aa0204a938371219a0f5c9bd95550972051a0dac1b5001f3d340019087033203b487f80eb03ba4864067803f000e01b436386d32aea485c0e0921b001e0d5c8d14199a432033c0019087007e001c7a68199242e55a4aba41999e9a077490c80cf0006421c01f8087000e1c7c90a9527090a037436286c708361bc49ac811f095a07c48d1921b128243fc0b6835726f600b41dc810909fa06647e041f1a432003c90d41dda432001c90987a71e99075e29680fb23450706000871f2a4e18a431241b59e9a477c0039223241106ae21680f51f86468a0ccd4932c99003e292800e83033d3400392130f4e486422a8fc282cf00040f341418002518c62b40f59e9a034407a86cb0e261154000848b01f7001c2918beb03a503d6001949f210d01362cf91fa809720ac9f588528007000c025400f8192001c9a386cb24361c4c74d400381f601348d18f4d006e032400792130006148c00390a10e221c3c37a86d30116106c00384bf1fce4ebc90d816906e243fc90a80f512810136001818b03ba4564026852d1e9a032402d80772432059c0a08443088207fc90a4167a4323d3406480070da21b14aba9347242e1c7ca9341418356001c37894250fda4d2cab68283068203f6172834d242103ee0c99158808748741459208801f003c0648f4c801f000c07d90ff00860e14291800700023d343d392190a5a468c0d28fa910fe1c4438786c90da64d1c04596110836115c2468835001e482207dc0030a46001c0b4921b1e9a1e9c90c852d234606a40e987110d92075c9a340dda68e0324a4b404d82ce43fa025c19d2001000e0258003234605c427140039e9a000c9098007009a48640ce87a7200101367a680d1033a000c9098f4d007a03740038001200203ec04586d50d924d1cb08804d0b42518ca9e843a81f7000420d842121720e8c583921681bb012c270404d8006484c0008c9d2c224b4c90c4003809a485406e8003085a485c1b584332002106c7a6921b032620c48ac40038096138c0b891a302d243fc7a6804d242a4864626800281bb3d3402584e302e2468c068816921fe1384026921500c2014c1c28111000e4ebc1d8836506e6485c03e844901ba4864a9380030996133c26385a71ab612dc3df87d312aa1a148ef94a7007654ac16386c50d8e4c543c4878103e2205c353853901ea13d41ff40dd8b4e1222039c6850abe0402026c04d0096014c9fc855f06e204042c283d6809b012c029812d009601348ac800702d205c490d8f4d21fe468c0688141219a1b2c068800727be477a026c04b00a64fe41b883b30322167ca1e404b809a106c025404d809a486425f9213193a12b40038f4d007a20ac363878312b20e7490a836903fd012e25f9213009a486425680070096485438f8f4d242e0f8c01e882b083a0da4039404b897e484c026921907ba04a40254073ad1e1b1a025c0070002298421190010096024a026c001009a12fc03994630916485422c921b29ee584433e8d7909963c7c87f816909cd01ce026800108aa122a026c41b095a12fc039819924263d3400091a3009a584422b849109ce1684a964073897e484c7a684ad000205c48d1804d2c22115c827952c809b034401e800700de1b1c3c18959073a48541b292c2801f09d413c9205009a477a003c0072432003c8d181590a5a019e273852d0b5a1292003c007001e066c8d14007800e43fc00791a31e9a05740cc9086800f019c80080cf08c2003c8d18159000206e40aa815126f60b94016802901d6456407d921500c2549c33e921b000e06bc90b80dd01fa0c24908938900e503f69298699266103ee00791a3200205649bd915903720544075871f2436001c90b40dd853e1174a0d40a388360ec2046c0fd11a5019e033921304ae158402a8f4d011a4004051841b083e09c41da40a3806e59ac36386d3019e022a046c461001e468c7a6952704ae0dc486684b9097e421c0ae90ff03aa0232033d0011e9a019c36386d3108102362bd83d680e30d5c87f400f9e9a07140ac81611f92421c07e808d001e054c0a88f311089003e04681c502c2421c7e48159001e06040e080fd11a6484cb08815322020b94943830f2642195c33984e5242a0d9c01e81c12422030405f91592ce6486c0d480d100b612b403890010146254436d8073242e106c84c4071895a070490880bf242a06a4068805b01ba130c039826906ce00f40e09211018201e40d480d100b606d41e680fb0d8e01c207dc1fd23be07a40188367242201e475887830d4e25641d080fb0836155420895932996485c9f39208836b1e2c9c18783270a2564144841b2b26482206ed215007a034406e4181838a30b206ed4c7290d003e0e2800f1f9102360e2921b02c2421c7e480fd01a205643228649011a400401b818105ca0c0c16988d32426075c0da92152ce643cc689921b03520344908921b00b603741348073a40a4f5403941ff8e3e485a0ebc0fd11a6484c01b9611036b1c7c9bd921712a245620c0c1c502c2421ca1b8fc881bb028c469921281470d9ca0683ca811b07140b090871f92034402d815901ba50c40de915900f2070490880bf009601fc90d81a901fa0b941698785025a0d9470684bf04d2) (q (ReplayFast.packedGroup 6 0x7fe32190bc83fb3eac2b141c19186308a07dc0fb15b903767cc9090813344e47d64097a9da5932041c0831436025c0384083838216ac5114071810601c45128a0f0132288406e8a1908da3fd450a40dd8106136406e41d7a10a186206eca0f144a284c0eb8a1103fa286c1cd8099144211a42c180dc83fb16ac51295131445075eaac8a25142a198c0eb867f1445075e50781fd03ae286a0feca0f0b3a28740ff868703f907fe50a80991442289450b926313624a3a0feca0f142a02649dd81fd0a862ee20feca1d078e289404c8a210baa009494141f191ee36a4a4141dd8d0e470204bc1c1012e288a0ebd4cd1425037650e81c10b4a288a04bca0f00e20374328866f012e2e4450c4097942a025c26c8a1283ab16cc0fc41c18cf6020a0dec66f09c906d681e903f0ad640120d7d227253215ac94941aba05249f417a91c1250248ec9249273089606a4a61419982c2439a0c0c69d162a19320b3c173062e30c20a0c2c9264904ee8ec8359252104d60fc85df184d04ce33086671c8104162a2856281fb2bbc5ba8335160102360b4808c81f72bf464a40f7917256f207ac2e1190903ae241933e81bb16b451040c9a1e218acb3a9646813316b451191a90b52286a04bc66f255d020e50a8493144501c62d28a1c80df00c40108224809b2b6c7c1404b965e3474666804d12f625f40378df5056a012c6fb864f2a222794a89846f103e54cc32d893b0662111c099953480972f548f58217009501be2d68df717aa3cd42d48df2809b377402684931bed01365ea8f11009716ac6f9401d866a174c3318ff2801f1be4003c69905561a72000c0072432013403883d306f60f64037800f2346000c000852d092213040414007803a485c037921306d23d3400380d507c620ac025841d2d461b142a9878102fe04eca52921a80e301bc9098f4d009a007490b800708ae486490d83e31056012c33e86c50a0a258a037c04d06e20f4c09a91fb001e468c03781d502da4f3c8a8857a80df0134a369219243643fc0d98f4d01aa487406080c300b6007490b807d0006421c003806f0d8a1b243788e9f01fa1532037cf4d01aa000c8438039000e01b2026c00f2346010c0dc801d242e000c84380071e9a00e40b68071020a4564026852d24364864a9381af09de0354a3e404d801e059c8d14043a1fe485400e92170006421c0038f4d007201bc021804d28e9010e0378003210e3d3401c804321fe03b400e9217242a0dac2248061001e468c03e80072a4e163490e921b0366250435686f30df607a43d0879307f60f442d8960f0bc21e34069901d241101be62b90fe8087000c84390ff01da007490b92150892001c02192132c22070490d404d8f1e1e4c97886cf012e4d92021d0ff009a486420d921500de40047a680c90006421c076801d242e112400791a300fa001c29684890282486c0d980430f1901be075804d8836007490b8001083e107480095a52425003e003921b035201bc90c80d90a4a074c38880fb00de003c80080dd2426026420d804f06e201341da40999a06486c03792190a4a036400e9217089606a403e800728ae01bc06e92132436486429280d9003a485c22581a9000e03dc07d8589243a0a2c90480f50c2a026207dc06f2a4e1b24037921901b2000c843800726063d3207bc06f2436486429280d90352001c07b40f5850600041624099813211da06ec06f24364864292801d242e001c06e4099a16e1ee2041c5a109c101be0378003210e03d49098047003a485c90d844b035201f40038f4d01a24f6a037cf4d01ea0074037961108ae0f642c08585243a531461d8297052248449df920480df03d404c82830006421c909804724360714003800100de1b2c3898083242a115c961802b018a03ec0bb81d70916128c2714083800e000c8438047013201bc3628283003a485c2258001298222342b290ff0106482407d818108b2189c0348b2102fd060690e85d900861aea07dc01d242e06f499681b481070004144828505164844902921d0106127a021c6290c46010a07ad21b0006421c07a90ff01f621d497886cb293e3d3207dc4cb033103d607a915901f613ac0c440fba8da48547a680f522b206f404080d10006421c01c801d242e486c22581a900fa001c000949f27b61b1436582830f021c4c062935b01f6116420d921d09120a2c314920881eb3d340019087003a485c581921a81d74af490c40dd80963d3200ec71f01d6400400e91a30006421c00781ab2426011c00380f508363d34b0880dc82d7170496240eb81d610bc90c801d02d6468a075c01d234603ac90c816b81b2001c90d81a90a4a074c00381ab24261c44364882b1e9903ae00e80f5234500760c09001003a11542178fc2803b48640ee80070356484c7a6882b0d9e1ef436287890d92035402d8181200205ac07590ff06ae04140dc801d22b201e40f881af243507c622181ab2426021400093850506031422e921d0bb20a2c23a920908365642075c071000e06ac9098f4d10561b143788941243501c6001908701d603b403841818356060438f96108303000c0d590871e9a484c023800701ba106c0c041dd8e3e48520e0c94109961bec3c994868357070480081ab001d04160828356835711540d541c18002002a0dac003210e06e40de826523450666a369214828f) (ReplayFast.packedGroup 6 0x5c609385ad180d059e95083bd1fa1049e093951082871284a92961f03223e52093c65d17c9040e2d58bfe81c716ac056c3190045011e10b85350596097c9da894f12de1d3c3a480470e76202c9cc84c904f616dc2dd946f019a108414b844d035a4e1a050c25f260a1aac1b6874880c735bcabc937e80af14b4252404395063d3c54c4027804e33b4af28b8a804f16ac6748027235233b2013c5a5197e33a40138319122e010c26e8022808733ac025883f19ad009e2d28ceb004e334c025402780861a1c01340438b5633a465f8ceb171630bc021839709ba012a021d6a10ff61d447878ae8804f291c013888b19ae30bc09c815919de335c0218cdf0a2a30fc9374043ad0e30fc8904027948e30bc66b813928920d3c66b8f1f197e0a3489283c70b4a33aa007ce97066a355a003c043004e001c791886b1df619d4aed922f2756003c02b864b09f613f4a7191ed2a4a0bdc18191b680af010c00386752bb64eac02b80632c8a10bc618406380ae001c9d58f230cea173202bc043000e19d4aed8efb001e4eac91780272c5a181c791886b29ee13fc0df91ed018a08f423d82e501c2139437e934d00ae0ec40bf823f02ce00046bd835303b20a1c01f81ab10f648e41ef8f5c80af167c0034043800e167c02b8043004e018c25084e480af010c003886b0cea028402b84fe8143001c0b8852f02fe05ccaed81591e46010cb1686070cea58bc2b285230e3e56d4a7180630c9613e42e6847b0342049c0b28e0d03d208e46e38d7b00061bfc14381d326c208c2031c00710d619d427e8057837e2192021c0072c5a181c7918efb2c5e1594aed852305ca42b42f980c70086015c296847b02fe018c1d880a102b205cc0b48127015a13ec38f8dc71af608740e8924f050e06a45db40ad84820c8a050c02709c9018e0038f232c5a181c85695db00ae11ec0bf8af10be603842968043018e0b94013886b0cea159427584a109b653dc25f8fb903025b3438f858f0602371c0508d7b06a6493c1438077035208cc9b98721089e1b4c7bd8c212475015e9d580068087038c073852e804f1694003d5db036e14bc03180270cde222c09b8007090e24ac0df8264800f009c34381b7004e14bc08184d92bb6018c7038007111602b409b847b018a16ac1d880e109be19bc4af88652ce2010c1898c15048e015a021c103036e14bcaed8063004e04dc4458e07015a031426c8007035e08f423d81430b5605fca7f83b10cde21940ec80e106a600fc6e380771af6137cb3882e512be4fbc04181791e1a031c196852306024b9412b8043249e083c143887b03524e6ca2b923b0786290a0a1c027036e14bc0318e070206576c09b888b015a0314070819e815b06fc25794e4804f06bc0db852f00c6009c05f80ad29ca59a430640ad804e06dc2978063030a0992003c1b70a5e018c0034027835e06dc29780632bb61bbc01380078c824f340034027835e576c3778103036e48bc297823d004e136c29180ad1dd61a740ab86430c8a13ec15f85af02ee56d40ac8253049a08342b187711066189401a897f018e050c0dd81b51da506ee5948b45166e2c7c58b41b59cba21cc1c591ae8287042c72e8ed310da0e2c42a410b95ba570458040ad835e576c3778103036e14bc11e802700c61a5c15580c501c248bc2d7816702ee060499e84a71f56095a013c1af036e14bc08195db004e42b433b8eeb2a8e08f457884e50942058ca7b95251f72042c2c78d0a804f02b40d782a9004e0c7c0db852f00c6040c2308623049616bc30684e513d20df4766888327de29745468ab714d6282c1e382b5028502b618f81af020606dc29795db0c4616bc27280ad278e53dca92823d085a1b7412b40ad815a13940b194f72a4a06fca7187310c4906be0da81af0d32190c27d8f1f036e14bc03181030b5e139410d8f250ad906d678f94ab035e1a7c34c864309fa554c27d81b70a5e018c081946505a613920d7c6990c8613ec32081b70a5e018caed922f29a606bc2d4954f0c4a10140fe41af8d3e1a6432184fd037e06dc04d82a7050652acab584db2aa6555427d953d0c823c7c297852309d605fc13885c713d2220c0dd94e307da11847788c3900de06bc15d8e5d05b206d402e80cb144e089492a42d9a36a289c7f642bb965221bc5b042718d32190c0ca84fc83773c942d7406388aa116415d4007800e018a081c1030c8606ea081c1030377064c27e41038326192c39484a70942191c0db852f0d321164003869d0206576c29184ff04ca52ec15f8409033a05940dd80ad152212f41388173024e05a439f42718b62257c096957109ca00d41be817f0632433c6e38d7b06a60c2c71f942110fe1b4418e872b2aae3d72132c21b1e4a0b620ddc007036e14bc27f8b07094e1a640b281bb04363c944b541bb8d3206dc2978459000e52ecb34848c836f576c0db818b09fa13fc32195e1001d06deaed81b70cee003c0db81bb295507fe5058ad102322cda0ddc45d031e13fa0dbc1b703fe1a620dbc1b7037609920dbc1b72bb61a7c2fc85fb0df108960d9844f0996269c8d041b7844a222c0db422583760894132c2ab0699089678f81b78b5e089427f84fb036e190c432422583c2089434f86990c8613f4aa9946504e20994169d0072a4909c60618d1084cb089478f84e4844b576c22e86f9000e)))) (q (q (ReplayFast.packedGroup 6 0x3fa220bc34d05350be603b9021206e1a342268949056a22f2105c1950129027604e8094829f02bc47f8eb8813b01dc0b581950d0e40c204ac09d02d60274352807500f201dc17c826d26ee09bc05780c30062082c47488db2a7a105c04a8419084615ac0a78fd6812b09bc105934d00f201dc7f19187012a002c20f85630a1a118a211d34d271e1a9403c84190ad645748ab915b0c2e1a3431589f2883309bc105934d00f201f403b807b1fba4604005868d0ac6114220bd19122be15ac8c542f9813a01d403c807700f6170c17c8fe123220bec8c685ad286645c430b89f31286247c94e866313410be617c82fb00f201dc3438fda85f7115421780e109150be617c80790d0e45f217cc09d0b8601d417c829b0b4e26f432882fa85f30be42d6834d93e614344d042f98a4a11ac1a682f9129224c428488ff126d0d3645288bd11fe142445742f980ee01ec211429b80f201dc03d8416813b01e403d8fd922ce0a6c17c834d013a459220bc93d13a2009c45989c92a4653a4a75409d80f601e47568075013a0bea1a6c42f08aa5284776409d9fb201e403d809c85f701e403d893d13a2550401342f980f601e48b4807505f227444e285df082d0be603c807b1fb2053c04e9164853701e403d91670b9e3f6403a807900f6066c8a6809f0a4a4594311848e813f01e403b807b127a274401388b31112548c330876311b61cec2d094eb13910276292819b2299025603c807d00f624f44e88027138a548cae285b880eb025404f809d00ea01e403d868b0cde11bc832834d11163c7c09b838105f63f648b382f9152257ac14d914d090a1f840a7841922ca13ac25085250a3a012c08188f9132a1f8c485883c890b3f6403c807b0be2123ca19916522c2149449e88b3056a272217cc34b05f10bee2e0936c85f301d406282e500f201ec7ec91630e16037c17d82f910410d36237866f069a4db42e08f1e869b065403b807b111604dc0df834d08f30c64807446f88de065403e80790d0e45ea237c88b00ee01f403d90151b7a11bcaa9447780ee40e48198fcd099626544d48509132111d6346841f13a214144da447380ee01ec18d900e88df0c64815444d889a250a231c07d00f611464ef888713d511364f98335123d1106329945e883f24d44d4833512250f4649494e711dd0dbe80590470ad64102184c9e31d960d4213fc4df09b209fc1e888c884ff01e403e807b04fe230446288cf113a22fc24b830911ce16a446b8397130a234400388ef0cc6548c44487631eae173c40588c72aca0dba184c653099909fe03e807700f6110408c9505083e245444f8913121a2424003827f092e24a42d4891f29d6423439a890f100a0c24a87891c888301dc03d888110f221f429b87630e761324a75888f0b52225a1e8c07900f6229c488894f042e0f4213fc07700f6046413f841f1231108ea7587371275107ea8a8536882f169446d441391d6249403c807b29cd0f462d58980879b030c7c24091886a10f404883cc879f492413a9028834306845dd43cd810a55fa1e5c5c72856172a1ded1eb01050ee68ed939f1c810ece7d182be874702bc9eb439d80be53f21cdccdd26450e0e1eb83d900624afa1bad6cb1ced02ee1cb80ba85d338cc66c83351a55060e14981b105d21c8c0c143718e361a7218ac67906290db612a895c86d3094c1be40dd8fae0374278941086bf41a429743579d6e4b3214fc29f07050c763b79396861f44a425295e683fb07f444542e180aa511a16cc7512b7509160d4845304890afe15485a50552292c17082bf004e0b64528830f05b2294415f8027049a11b4293430f8a1a290a184c5430b3a2ee215fc309057e2922184c083049a0aa4184821725d60e5c26c8a408613099415442d986120b62170c5ad14990b6612682d914824c9c98c82a9148623dc17042d985b2009c26c82a88613195404142d985520b64170c5ab14910b6616c8a4d0ca20aa43378b9104990b662d682a885a73c4404142bf8b560aa65278493148505c60b888b484cb27fc12684d913fa09943fc87c711ed09961cb96a10b4a281a126c24d04ca1aea126c2a904990aee2d581848553294c4fc82b5010653cc51f8a6d13f2294c7518217034109c6284869484cb16b4126ca6b0d9a54420c0c6b910b61ddc993875706763dbc1ae82b9030109067998af8847b1f1c4134239a89e577a119c3750ef908960038b0c8267196c099421d8cbe38d2106cee9184507f60df9560801b17fc00641e98b2255420e8c03b27b506eeac78416827b19ac09e41b7a8ca096495041b5866a18ea0d0c1a1030906be68a82b5162d06862d586550342167c425855c834316a435d86551a2a15a42cc41859b1e16b468686091b4a1aec66083352afa2c3a0c0c2c91d521bb477e92fb08a606a4b6141718a66175442d885d10be1fcc40086bd2d4221dc1ee8618824f19a42ea818482072ec40b8818118022f940938c0709ba06840814171824e301c27181af0b5605c20d7c127180e23540718127180e0604337810f18022f941e3808316f252d40d5c1390d0e44920b9d4b5224905c65d8818118022f941e38bff0a6605c460281731812175405d90ef297a0e145f981431785068641f804a830b0cec8f0417382e2060460281f9180205cc5ff8ee3158d060609385a5180d05ce09385ab180d) (ReplayFast.packedGroup 6 0x4c60d480cb293e1b2c38981d30a4a04c4074820b0d8e1b4c4b993590f061b143b380bd007e4e04364805b0caa4c9c416930d0f5e0aa41368299053609241268277051e5a0c8f58f0b0a1e0d1a126c65523924aec108824e849314942128249052609fc884816f049909fe8b9911f04fe483a127c24f002604541d0424f80ea093c08f42a980ea195441687af264e4c34065803f04f20abc15382dd049204541668425049f0e3435140e980ea06a4065949f0d961c4c0e985250d8e1b4c4b9841b26b21b1437880bd007e4e0402d8087038a093c156827905d60abc9ed8249087e142c2838875280e0a9c03e953b1f161d443d78131084a0e34074811d146a0b3416e40e98a4604543a080e9055244c46cc8bab21ad0aa60b78082854f047c09080f11e91093e0d480cb293e1b2c38981d30a4a148c36386d312e6106c12787410405093e01f81a92702527c363935904da0954127429b8352032ca4f86cb0e26074c36286f1007e4e0443a86e90a160cdc82c424f853206a4065949f0d961c4c0e985250a461b1c369897308361b14378803f27021b2404381c50222093c14d844f0a16112c43a819f1966447488d91192226122214dc0750de2016c82c839d2d060cdc90191610a9a09fc885429980ea06a4065949f0d961c4c0e986c5284a00fc9c0930728d60cc428393da849f01d4a4f86c70da625cc20d81a901961b1402d8087038a04441278293073a21b4124844f053232cc0cf4299a23644641bc8ca0849f06a4065949f0d961c4c0e985250d8a1bc401f9381049e113c285887505320a9c17292b522ae555487e424f8352032ca4f86cb0e26074c29285230d8e1b4c4b986c50de200fc9c081c50222416419b854d049e0a6c20d827f0e824472153c2a722ae16548b742a78d4a0a6e659932a8533483488c916d04ff0bfc122c16f26e1082e03a81a9293e1b1c9ac803f27021b2402d8453048a416414b826c8263080c0d480cb293e1b2c38981d3017a00fc9c0820b055e04c414a82970002092c1ab426d86b61dfc79e807d024104c6a4f82af014a1b143c080cb007e09b475b9251259a0a4c1478001246e04c42d885c10b2a492c924881106d614141ff426d8506039c31482c4841701d40d480cb293e1b2c38981d3007e4f6c285867c840706a4065949f0d961c4c0e980bd007e4e041058ebb038a0abc4cd92cd05260a3c000923d04064e22105c075293e1b1402d80cb007e06a49ed8249089e4a1438f927e8413112c22791472a7a450a023c075008d053e3d4809e81730b2c32a9327261a3bcc04ec46b06fa0e149dc964f2b95010e52e80b9156e02740218ab305a6282a05cc0431566020c05c8a0b25fa0ad41f982a88173282c0218ab3010619542cf95291105010e1548083029e150c0218a79010619541de820f06fa0e1412687b10411010e15f8083029e0afc05c8083041647ac107837d070a010a105c54301062414a8b42098b522ada05cc0b91576001c273416b8caa507205cc2a9010602e455b85a9029f4bf48f540b99416020c15a93c91d461dd497e92b32466027e2cf8882813b16a4555407d8ca61a2203ac07500f9025618982a7062101d641d884f00e901f6341807480f71d749e440798a0a4a9c24d8667078e3e7203bc5d508fd01d6209827f00ea025418c807900fa01dc815819522f501d604a807500f201f403b834f013a01ec49488f10676027a03dc075012a02741a7807900fa01dc03d8907065e027e8c18195206901ee03a8095013a0d3c03e83351d7e01e403d9540813b01e44848949127a23cc9d6876510c64e8449a409580ee01ec04a809d013e065480b409f813a01d405c88db013e05ac0a788b30a1a22b20a7c075013a02e446d809f02d6053c013850d1225053e04f80b911b6027403a807900f60ca43b1880b029e0a6c9de89c529be166c4de414f80ea027405c88db013e05ac286850900f201ec194876310161ebc39d87650412053c105826d126e250c20494d9126109b603c807b06521d8c39d807729d62682105c07700f6279ca75893e84134ef44ce814f80fa01ec0a7416b80f201f403b807b129222f449483290ec61d9439d880b29d627cc9de89eb029f16ec3178688813f027404a8075083e027c0ca816b0412053a04fc50d0d1a027a104c07700f611e20b5c929129201dc03d90191f4e40441978479120d02e62b2809d012a01d4a9e80b9013e05ac4d4819520260f1c4b2416b80f201ec28686611226222449a40b98aca54f404e809500ea065403b807b202615ac7fe80b9278a404205cc07700f6107c0a784cb08e64dec7e3409d812a01d403b86a502d63b2404e826d061202fc0c384f91b2619cc33881572a7a236c0ca836f0172053c801856b2065053e346894912520cbc48340b9a076410c7ea84cb0685027604a819500ea05ac04e814f0b5a0a6c04a8ec900ee40e48239045089a11b4235861720460a6486080b91d72542c4a6414f813a170c0b586a5012a01dc22a82fb029e168446d953d06dd053ea5c8489029e124204ec09500ea027410582090b5a52e422a80b905f219c4b18950885f3170c764816b091223fc0c484752a7a11da104c5ad041602742e1809500ea01e403d829b05f24e24860820901721934338834d11b617541e842f980ea0a6c764807705f2149420b8617031e)) (q (ReplayFast.packedGroup 6 0x14e473f427f8cde06dc696427d8cde1382136c1f91ec62eea0ddd1eb13963cba07ac0f51945048e6798217172900fe8f1803f2a62406a086c1232ac204320b3cf0b276a30a204fc37d056a185404f8167103e1ae4a9985cf0eee54342cf88830baa0dcc6dc829915420cb400381ba82cf19545dd409f86fa0e140208413013e18c432a8bcd08d24ab440d875f0f56431c1f6947704b2497c5ca409f8082104c40f85d5013d01061be8385056a150c13f841b2a2e22e440f86b9105a54cc2e7881b0e76111ca3288ff02ce096413e8041117220b439d82b50b9e519412c827d2a1a0fb499393192666105c97c826d17dd105e45c88490fa61ae43bb89891bde55f449d84f7052e420213fc37d070a0ad420b88b9264e48c498c8bcd1b7e4be413f4417856a0dbc20b881f2a66173c6e5950d000e55f419681ba882f0df41c285430c5a18bc32a8bcd08d24ab440d881d0f56200486383ed2882171444185cf0ade0f1c5f74413856a104c6ed92310caa309a209c37d070a150ca8b8e150ca6207c2e788ff1e9e397a1ffc20f02cd070e7cd914102be475a0a4c149038603fc0bb43fd8cce50fa064c6290c4603221edc31909b2008a188cea90dda114c19d82c90efe1d44360835b06ba3c2c97d80d703520c421decbe916820ef48888e2c877b16ac5f495e511050ca671289991c36001c71b86ed06765854754845306b6035c0d4828b06510e861d0837986f21694690437987420de45cc8cad05960ef21e8c6610baa14cc3fb88032a960f6c2b843bdab662bd21d0c9e91a49028602380a0873b1d4c84a931a871b0b24aef87490ea62f2434e43798b56347a1b7c3a702090d86a668ae2830357e4025407580ea06021abc075243d074603a81d0869b01d4a2b434380ea4f6a194c07523410c9e03a953481f301d407c431380ea1aa2188c0752d850c3e03a8966861301d435942ff80ea219a17dc0750dcd0be603a86de85e701d49c242eb80ea1b92169c0750d610aa603a934e854f01d49b9429b80ea4d2214cc35b1a2906de5a28e3d036e38c4136c075056a3cf432a86890efe24ec0d3882d0d7a1cec4d1826d0cf909fe03a82b51e7a1954344877f1276069c41686bd0e76268c136c621103e48c406c84650b9e0a5c36f94650da609649508787079106de5a2821723d6336a04ec46b213e20b404e85cf0e76083c0db4267ab2a220a127cc3307265a12126c2171e2d06fe0df888a84931a1c4ae42458c463c7a118c68b0b5a02f210fc7cb0ea642544ee420b8b562a4a101c0bd023b16ac72740bd823a02f41018dec823b03c405e811c84075334071411d814a04741018ac5056a0294071839723365a84090420381c6029408e83970406082c3fc87c725f22cea105c0e3072e5a842d28b4c8407038c1cb9445014904765e98131165903c605e8d3701e22f4c59685a514de37aa078c0e301e2080c08e85a517ee20fc5f1411d81c604748ce42038406038a08ec0e3042e16945a6883f167503c607180a50cde41dc07884df023a434c5a442038b4a2a1441f8a94823b029433780e320ee137c70b40f1814a19bc0718bd320ee137c08140bd81e202f426e811d140104c615a8fb11ea21ddc852411d842e19442d28327152903c607884d9023904862d28bf6823b029408180e30ca2048205ec0a502b2038c078868709b204c410194b50b4a53fc08e80bd1a5230f47c38d34823b385c63d8f871c8902f607880e3014a1a1c26c813104060564a5a85a529fe11b40e680bd061e0ad4105811d1675082e93f8209894a4702101c1590aa6008a098c0a502b2038c05480b7127226ac5d68491039a3b7a090c66f1721047609c83c718fd03c62a989af09b2137405684dd152e387426c8c831c8e338c4708d3681d30ff495040e3814a53cc44c40a5814a364205ec46d06c102964f48e5f01c627a472f85a51caa27a472f80a509ba388441f8df0814b02944f48e5e814b02f46f880a501c716ac72940bd936e136407184d91c9634ec54d8e21190e238467340a597fa36441cb92eb042e2d4a01fd1e31c7e09dc8f4401182c2032c01f81a9017a527c36386cb0da64d64389897303a603c4052844b1f160a9c13b8010814b01d4074820b0352032ca4f86cb0e26074c29285230d8e1b4c4b9841b26b202f401f93810d8a4164157826d05320a6c1ce80a5040649443148488814b095413f4011a93e1b1c36981a901961b2c38981d312e602f401f938101e203a410585250a46106c9ac86c526ce1bc43b3805b087e0294285850f0896141c43a8f8b280e047c09094e700220aa4136834705ca04c408e82310aca082410f9605196645ca10fc245231d04c602d80bd035200fc9c0949f0d8a1b1c9ac86d312e6032c365871303a61494078844b1f160484154843f01d2082c291841b04065814928411d84fe58148c78245229503c603a820b0352032ca4f86cb0e26074c36386d312e61c649ac86c526ce02f401f93810d9204c408e81210026004407680f301e2194c03e953b1e5e3d5c36088031016108410f824904da09d4157951d27b6113c285850f049a0bc41768669046109369b3822f049909260d4938126ce1d9c395805b296e4aecb41844f0a16143c124832f04be4da4126c24d0aee18cc2b9424d8a7e27a433692c684930a3c13383472c0e16d4118863305e5) (q (ReplayFast.packedGroup 6 0x5fc04f8185042e3a8c2d682b50d7505fe04f812b0b5616940bf8dac830b04ac0988bb482e70cd4284868925923e4c138876507da18dc2e78325298a07520adc33b0eaa1ddc42d92fb263604f41ad86ed1d520a5406b85170699053e35c868910b60c42095c12b030a05cc0d5814f14de2c620a7c185035e22840d581a10ca2027c35c882d1036216c07985ad0d76053c2ea861b116a287c15c83d1067e4d4c17540f38ca21a243a886b910b61d54330853300323aa4aef833b26861bb498f8f6f01e617942f1815b098a0c3a0d7c18514de06ae0d08173177a2afc89b881b013e16b4acf86ba83432bcc095818514de2e5a0bed0f9259905cea79809e829f14cc2ea8661029e43bc2b7844503ad053e221844f2d19052615a8e6c828317547a841318b4a027a097c4971b0d04ae2d5809e81571c7c27685491805027e4f4809f177501d632a91d100e9027e04f8b0b0309027e58b80ab0d763624107812b1a2a027c6d8810d198d04ae663812b1b7205fc2cf8883026236c48f5820f025d0026a8b83a9044608840048faa82632c5c32a80ab0d76097c5ab412f825636e40978d5d0cee05fc4b0854306fa545c1d68d750c9a12540dd412f81561aec58b8ed51a2904ae0558d150d761a2c58b81af1d46085c0d0410d8caa20b4405814e81572c5c5dd85a9030a085c6c440118b5a05fc04880410b4a043c05580111152043410b812b0762559c939412b812216945998533000e08c47b58b2b0082043c26f8265025e2b6485696450262210c7d0812b267e598a098c667112a44940a482c7258d04be172813902e504362d28bdd15862f6415a8533233649242ab8bb301ce0e141b640ab81562f441e38bd8802301042d2810f02fe137c00391f100de5a447a9957110d207647bd895d0c160c741a98dc700224a02055d653026250a2048c09113d237fc05585ad1bf902464f48dff09be16942d68dfd1bf227a46ff8895008205fc086810f025e02446dd8469211e572a048c9e91bfe05fc6ef83c7063229f489280412ce2260c1bc80070c2a59140a0814903fa333c59882b51a0a49246fd8bb301be02440f18ec7033d05260bf80411ef625740ae8a3d215505060bf804102562572097c0071bd237e40bf8ddf09360f1c3338895025e436c26a410d98be05fc53e8df913d237fc0208ddf021e53ec1e381aa8157012c0bf889500822e4204bd0ad000e01042a195e32cc6078c04780eb075a1394086871c812711ec589852f08ba0fa2035c53d0a7605f41694041812601ac20f866f117210643378675110601046088bef107e2eea020c66f0b522e94ad6820d15a22eec41680410e760ffa049c419028201ac055827d000e024c1be95c320e6025a049c27d015605043378223000e107c33b825302924b3c05780931ec2044408c86590085052603580ab0c8209f4337841f0282001c33b82532b9a088caf1910d28ca102c3018b13135a1394b1a8658828306f413e806b0156578c0a086010c0605240f2852e829301ac0a086030d2e02acaf1827d000e190423d81df03e255eca3b92d10ac6094c0a48faa83e301ac0a085c10cea09f405584610cde220c20f80070c821a2cae6837d070a09b4a4c81f084db16a413f41f19e9e038a0a0c27d015601ac00386410b8e54340a092d10ac61afc34f414180d619042e3814105461a7a0a0c06b0156543420195e304fa05040f2c1df03c90506297827c815719bc035827d0c824b6c2f885c50156120420193f5245a5162055c66f04fa001c33a806b25b619042f885c52a7a19dca2d870101564ccc441841f02fe30e41d883c724424be494a85670f7e3cdc0a081f118b102ae337827d000e4ccc33a88830cee195c63b80ab1c61050664a81411c6101ae33b89e9082609f4003866f266619d444188b90cae09b430a806b174a070440f8ad080d727a4441829900d6006464a406b93d2220c14c80ab000e27a4345806b190a1744210956329c244dc62c8385100a206c51c426d8cde19d433b827d083e001c4f493330826109413688830532195c3458423090205fc225839726ae0b240358f6318ed112e64a8e3105923c9c8fb804284db27a413644258cde27a4209841f084a09b65f7826d182110be3a48f0a884b19bc33b89e904fa104c20f868b084a01ac63b8c951ec6313a212c66f13d209f400386751106104c14c9333083e3cdc3df8c390961108e7418ca71c7a46645b844138b5219bc33a888308263a4c29c866f04fa16a40038e3d041a107c33a8883266619dc6538f370f7e597c02188b9104e1f4416486570c821aec1e39325267613541c28111025e158c0f0905c882719bc209842315a209f43378007266619d4441867715ba14e445c8657059220a43ff8b4512662c5a211c66f16d9104e3378675110616a445c84130382207c5d2441384fa19bc33a8883117219dc345841300d6174440f8c468843174499a95d888270b2413e80070cde4ccc33a88831172104c3378675110622e433b84210ba23554534957c884309f433a82c9000e19bc99988831172195c21083c7103e1fbc29c8d5488430b24b038db0883f107c2d4866f0832384459b867718ce22e41d082b52b16334220fc27d000e19bc45c86770cea195ca6e888326662f7c63389c71bfd106633788b929b5105e06b83128827581c71c42998a66) (ReplayFast.packedGroup 6 0x1ebc87181f88473004410f81191e3e173c04f800700ee0e5c17387c5101608e42f881f91ade54e45c342398cde3c7c0b284590a5a001c0cb848d033e30740c482252d22001210fc6870461004678f81650a5a027c26c800700ee00442d3962f1e4a225446f80911e062f641278bbf1e262f42008c4d91e3e059411c8011056a06ac3e183a08023136478f81650472004410f42398d0e426a10fc00700ee2e8c6919083196d004626c800700ee0acc157821f063216ac46f8010843f19bc34e832d0a5a027c26c84df000e52d411c8bed2bae2dfc3df8139073a1d4c10f904905da0b441e183c7038e0aa211cc66f09b2001c03b823d0472420c61a423d9bc60e34632423189b200441d04223849208862d294fe832f03840cb848c84172814503935d13f5080e1328a0483fb295c87d8aa883e3085c12041ab973606ac695911115ed06ae2d58d2d0d0620e4ad18b9a8343001c03b4181984e0b2c680417fa372040a0b8cd01184e3a1c5ba8cbb1d29053e89d845720950486a8c956e823b370404f40f3a79203c6139925e81771b4c0bf409792ba027a03bc097013e01dc1338d350b5a34dc69480f106f216ac05d8d3281e301dc69480970b5a34dc1338d35013e13646988edd01e1029624b8653047a597a03bc077014a088c5fa40a580ee025c0908077012e16b45fc8231014a03cc0b8809e81e701dc19a8b8881c7174c0fc407780ee025c0718231014a19540794077812e16b408e807701c6027c04b84dd299a37b203bc11d0caa038c0a78077056a025c11880a509be4c9c98c809f030206846c686391eaa474c04b41a1872e2cb20c0d3270fea1754b5083970301053e26e809680ef025c08e80e30462029403b9137063605643bb881b06c60d6c310861b01b20cf419f868d0bb63ecc10c83431f0101de071811d0caa025c03b85ad190501de04b91cf029e31ec04b8231014a01dc2868c6a829f137c04b40e38446038c0a780970b5a01d472740e3812e038c2d6820281c704740718097014a19bc32a85ab09be2e44721414f812e16ac136411d812e1694105911103fa07c40e681ab012e0474164833b2c2a367c3ba92b3077a22d40d0411d83fa04740f881cd041606ac04b814f0b1631fa0f8c09703e20474110827d09b231ea13ec22103e2082c0d5809704ce136404b8e431c8a169c0938e46844307f40f8811d012e088430a85a7029e37a408c89cf1c3108860f8811d044209f462e42218442025c0fe81f1041606ac19d827f023246543a58777139e0d6c15a81a084ff025c2ce8de8844307c408e820b035608846f68deb024e3172110c1fd03e204741108f2d18d509f625981fc8443025c0fe811903e206ac8ca87490e964acc3bb89cf1d520ca42ea81a083e307c41058217044209f432a92e7220d09f63fd8751276a291417141f18416085c0d581f11c8e2da463d80971356154c056426d823a31f2105c223169606ac1338b4d03e22d3c04f8171066a2b9a0d5c097014a08c408e81ab0446082c0fe8097014a08c470c82211c862384670422189b2025a105c097014a08c40fe866f1bd204641c68e1883fb025c1059111140104761118b4b0caa07f40528221023a0ad41118e4304ce393433085d50d12427c347877f22a5099e2d28096844716ac04b411d83e2047404b422183e2025c08e80970b560ad40f881fd014a088404f8e19012e0c642d28e4d0baa0f1c92895872491088604b84df1526029418c85a509b238647268db5013e37a41e385d5023242cc9418ec107ad07f604b81f10d16449c10141f18b5a025a0ebc6d305f1025e4f48096837b507c16c949a812f2fec04b81bd1ca107561c9809e812f16a472d80971b9207945a885a91cb634e415a81d5014a339457f92ac83ab2d442d48e5b1a720ad404b8dc90d16038c23492ef2a65025e0eb81d51ca207f40f880970752395c5a88ce51bde194c2e98d39066a568431b91e083e3025c0fe8e570ba607547288b51136607c42988ccb1bde339432994f483e333940ea81f11ca107f667281d51ca2150c0fe81f18ac6083c5a8809703e22fea0fec1d51ca20ea46f783851c3d07c669c82b51d4507662e785d504cd025e04b81d783ae396a04bcb51012e0764728409783e23924672809717f6038c4d983a919962d442b18d39041e415c7db93b483e3339404b80a517f626cc5a881fd1cb608841d48ccb0ac603ac69c820f03e20ad464283f32cc6395a110cce5014a2d445fd82cb1ca256cc88b88831e46395a0fec0a516a22fec2d48e51042e4ed43a787f72a9658bc441409797f6025c02184b31bdd025e04b80e31c92075c72d846d014a01049778b511a7255f4abc909e812f078404b8f251cb5025e0528ce516a237bc5fd80e303fa321469c82211ca2025c72b859f1a0a220a110c3970a5107f66728b5117f634e40f8c2b5065e57dc9978f9706b6395c12c8e510ef63eeca3241e588d2027a0efc397013d053e63e85a7190502f698c9350817702ec05e40f381e6053a0ecd11117f503c607885ab1a65075e67281d70b5239420ebcb5129462fea0eacbfb037b44445a841bba6ba027a0d7d4cd013d06ae2d58c7c834338642d38e1c830b340467e85d319f505fe20d8972825704ac2ef85d11d0904c673a92a31ced04ae7408e7c813f04c40958d0f0256330c588809f0576))))) (q (q (q (ReplayFast.packedGroup 6 0xffc9c884130936106410b8c8f000619d45938ca5085d007e0038077000616a4078801f0b9e17dc2f88b2704720fd48fc88090fea520c04f401f8006119c00f823888cf001c03b83f5000616a407886990cee19d4593809f10de1184315869f2b0214ba00fc01f076b0104647401f991e106c00393910be216a407886410cea171459383ed09b64b5c18f809f10de11849fa895d06e6007c1da43f38cd650121c9c5a9125a03c21c8c467013d0e362d480f0863703c42478efe830f061c03b42bb86762e8211cc23907e60c6c1c984bd07220ad404f84cf2461090619d91028473027c18d8393097a0e4411c8241098e0e3423682bb09d30cd488144c786360e4c11c824105760cd426344bd863612f40fc44cf8caa07e2266c5a3164d131e11c83930482131c1c885a901e207e410b874d038a3c92263c23904820e4c15a835b0eea4acc45a8b2703f23a8c262c2170987167c07844bd8b52444407844b78b3e2c9a078c9e901e105c64f48170830327a40c041d993d207620c2c9e9030903d64f480f4824727a4091410d93d20432259c9e9261106de4f481b6808727a402143b993d20ee2007c9e9001d03ee4f480fa821727a408541c193d207020ffc9e903fd04d64f4813481fb27a407e44b193d24f4a257c9e926c512964f48de4894727a48f3449f93d256fa249c9e91541123e4f48c38891b27a44c7448b93d25482243c9e91f6912164f48e88890727a4465447f93d24b8a23dc9e9259511e64f48f6488ef27a457d447593d223b2239c9e9120111be4f488b688d327a44c6446393d227c222bc9e913d911564f4894488a327a44a3444d93d238f2225c9e919b5110e4f48bee884b27a465c442393d23502210c9e91aad107e4f48dbe883327a462c441393d22ca2205c9e917990ffe4f48dc487e727a46eb43e993d2346a1e8c9e91bb10f2e4f48976875b27a45d243a593d22e521cec9e917010e5e4f48bde872727a46aa439193d23a4a1c6c9e91cd50de64f48c4686db27a4633435393d22cda19ec9e916e10ca64f48b58864b27a4580431b93d22db218cc9e916e90c3e4f488ba861727a473742f793d23562176c9e91d2d0b7e4f48dda85b327a468042d793d23902169c9e91ce50b464f48caa858f27a470a42bb93d233ea159c9e919910aa64f48aee854727a467e429993d230da13fc9e919a109f64f4892684db27a4490426793d2309a132c9e915b9093e4f48ca6849327a45a2424593d22b42120c9e91d2908f64f48e10847327a46aa89e9047a16a47498b6d03f233ec32a82b50472562c651423d93d233ec0fc8b6d01e2085c9da930d12a607e211cc9e919f608e41968eea847307e411c89e903f247ac5b685a9042e03c211cc9e90caa3a4cabe8b6c846327a45b88b6d0ba62dd2071c9e9184e038c1064229875a3fda082c3a5020904c69178076825704ac0984225894201da111c3352af9087ea92807684170f5c38f85ee83fb0fb40cbc4fb00ed058e0b1807683130ac4a21408f9df6504c85680070be611ec04740ff8942573ca9284a30dc60e143c280ff0aad008625095252642067486a401f803e008413483ca826f0e4404f408f811e4362096c481195e14ba078c13701e23a1c6798d4b025a0cbc7758c94826f0cb4096cc1119e6352c47e82cb259a47acaa19399064a09cc5b040f181e233ca080c6b90d1247ac3bb876511e903c63458b6111fa304434482cb23d61d946a5890301e24b3207fc5311f7101ee03d93c2802315f42c3864c800b49e493a84ef22ed000e001852f0cde0cac18c8f1f000a15e4324866f051a000c04f84d909be16acb38824906ee0ec42a885bd13b10016337869d0006136426f8007000a0c642d685ab2ce21644a5f871d0a5e0c048dd8256800b000c111809e8007027c26c84df000e19bc34e8f1f02ca001476092c325c2541c00882e501fe04043269401218a04b417b8301006a0d4c6bd926510f6000a07fc5a5000a137c26c8ec11e3e116400392e1048a004407f92470cde1a74a8392c302ca027c70385b10a9e16f4976819d08761234063831906a60c2c6bd82df24c903fe324906f0a86381a008c245000e001426c84df1d824b8478f84590cde1a74a8380110c9203fc51e92d10b3a51dc70340ff88b21a7409b80ff07020674548843b091904de11290c5070210ec6af401182021934096801f05ad00162d680051e3e116409b866f0d3a14b426f81890906004403f92bd2b6a127c10f92f504050626002866f1e3e1164296809f09b2137c0038229032e53940cf8189044a558497b84e9043e0c642d293ef0415001678f84590cde1a74196852d013e136426f8007000a020c0fe8229215a0afc2d68197033e05e4112956119024e6c2748761042e4c6411892f7043d08c6048932914e508a63378c310b5a065a0fec4df09b20014aac866f1e3e11642e7869d026e14b4230809f1e4a004495e95b50d0e087c11881fd072e3f4c84f8a56843f1674703962106f907f626f84d92ab2020c003807704620b9c3e287f72d4e07f2002c66f1e3e04dc34e852d000a120c008807f093e4bd2008c19f0452020423d40059e3e11640b2852d000e00442d38197091a067c60e8189000a094c9f7401180223c7c2e78461013e13640038077112a087c08c8239173a2f9c5e2909f072241fc60787c50be2) (ReplayFast.packedGroup 6 0x9de13b80f122220cf213bc421067a0e44151808723d6568c74c827904ee1ddc08894e720ea0d8a254d4a301e10e46151830b07a219541c891eb0952586a27dc6670a72248a238c1a10596106c2cf8b270cce0f8411c83f50a72362a1f0c1a12cc6150c1be80af01620dfc83185cb29da56dc839421d843a11c411c421d883606842e782cb0caa5434a3281b72cba1a94a55849b1b4e08741f08b2709b60c7c9fd800087c3010434c42ab83423c8caea823883830eb40e082aa86bf19d459342ab8ca20834111c24504ce088c1d641c1848a194410680ff87c2207a049c24501fe083423a81c11172010434c869d0b9e0aac04983ad24560d7a0e0c24508ea110c27c820d0472167c5938667014207043d485391e8113e668b8543001113a6112867909f2102c2d184e889f31524160955e89d308942a5847509d2040c27c80f10a8238a227cc20d0ca219e42a484f907da07549dc44f9844a557a274c20d0342091413381e509d20eb20ecc25903b113d61cb81371e5d13c633b8dae89db3a64640811102f213bc58e819e84e709cc96644eb888606ac2268ed50491133e09b8f4e8993021416144c7823207c225ecf5100f212ae2ea8b26836f06dc0d544a7994a2c9a250cee1049109c6284898b04e2482c1f696648437086c12982c2836f06dc2214483892654ca23bc2c7074208f403a836c85e31174178440988124a12238c5d1096d116e06080b1016e116a236c2ed05ee32c4abe44658b3e03ea22ac0cd048910f67c1842fa4f60e3c94141438286299a1c5c38f23820e2c89244159dde0e3c855441186ae3bba200c1df0801103e0f29532881b08340f2840a88134a24277917c880b0c2c953844c88070ef473d8e6118162a946a2850d059204e492e43eb86aa164c24840c980e20b245568a8914ae577c3a580c887cf11dc169850505ad0f8e20591110825038e20585a907c5033607180cc87cb08940cb43e383aa03c21f0c5cf229e1a7a1efc2c1059d0f76ab18b2684fb180413e92dc813f0f9c04f43c787ca027a1e2c3eb013d0f061e0809e877f0efc04f43c38786027a1dac3dd013d0e66232809e872711c404f438f87be027a1c6c3e1013d0d5e1f1809e86a30e6404f434188da027a18ac4eb09550bc6275841485df13ac1a8407789fa01da167c4ff00ed0b0e28180768583102403b427d881a01da13dc4f900ed094e20780768457101403b421b894e01da0edc0db03b5081e0058e068123024470041fbaaba027a0edc44706ad05ce32995ec8287154c34040d381a60742085c3351f2618d40b981fa81ff03fc10681db105e050c3e380770216110c1cb92f9070a4c04a8584610c8e5144ae541db841a23f445c83a90a86545c7fb83ad04a658e20a1c20d0206027c23695fb0885042e6248143164e0e141d4956301e103fe07f820d047217445938103041a0eb415a809f08da042ca9940ff895e08e41068103013e11b4ae586190c5e596440d40078cee12bc11c820d0816001c081846b01fe01dc2508d9309123ad484f83ac81ff083496088071036187415a83ac800f19dc0038077258220343bf869d065a407c1d640cd84720e9406680fe82b712dc07840cd847212bc2cf80cc8217167c47e40ff8b62038c133820d164e19840a483ac81f308fc18a40c986761ddc0ad835c80f3085c7a885cf2b2a096495080e9078a1ce2032c80f10ba5512010d4c5164d002e2d685a3164e16a4078800b003f077cab1400b8b462c9c2d480f100ca0e5c6b6810b013e002c23a80c9003e040c87885a3164e10d401083ed00f201da032c10b001616a407885a3164e076c241821701920aa41a980f902220674982843d0e9e0e1403240f9801616a407881db042e0aa4165809f003e0ca408585a3164e14cc47e8677040e03fc07c8076840f16a447e92e883b7168c1c98b26821716a407885a3164e042c0bdc40b14de104a085c5a901e2168c0dd8b2680f301e422140f9a8d20922066d0f501e1018e11c80f1061e09f4031847480b3535c1db4019840e3ef2005c5ad003208e410d8019047217c40058c8f0c82516c2e280590062211c208862b0e620304ab54059a5ca1cc2005c019047217c402c95b90b52007ca4a840301f218ac16182c11752323c320945b04d200b40668f2900163cec0cf81db09cd03e600c8239292a4b44066c0190472472c00f8e290769018e10b93b50e9e1d2440593990596018a00cc38d0b5203c421782cb003243941324019871a10bc2d488fd01e2168c5938539003e1854066810b064a0ca433482cb05de0f1c00c91eb0d721a24ac595af045608643aa8765039e07340e482f125561abc07c8742819b0b2c47e80f10a72097c1c78455019a0104b2040cd81e214e425e80771eda0e3c10b825f05961ce43b08809099209ec167937f133e35a4066817b06824e7225ec217059612847c4876110120b3c2808d68871f0e3c830442f8b5223f4217438d874a0aa41c68f150531119e16582c905310bbe15482cb04ca042c177442f873a0e94122960d07590f1e122905b04c9007e003801f085e0f1c83d80c30bf2344479243c7803e059e0cd8f2481430f1c04f401f800616a4078842f047214d400f800700ee0f2c205841307fe0acc05082b30936085c29a84190cd61ad43a48166885f007c0038077000616a4078812d0816)) (q (ReplayFast.packedGroup 6 0xe947d6844281e7073c0db815b117221249cc95a30eee0b2c00591eb03fa0b1c079835283fb47ac45c882f0f8e21249cc95a30eee0b2c00592f905ae03cc12441e183c20d4c0f083970b5203c40ad8f5883c3056c0f0906b088507868c485a901e2002c0db81e1276a085c18c41e1839e06dc45c85a901e2148c30a9305276a046410b868905961dfc3b2933727924f0c92f80d703460a1415e874503a506de0ad82a90b5206da0e7c8b90d121d442d480f1084a0eb49da8217064906de7ac80f082b7056c13f839706a616a42544165a63a0e440e2852f0205056e2d481df01e102be97c87c10219022616090be808f044c1894007800e011c057846b0112148c005848902b611d42218165044a06dc1f6871f039e1f9c2698163026238a41c293b91d8a132c1b988fd1d560ebcaaa90ed09e1073e23587ab0d72204c762838f1d3906de0448007008e02bc0ad844307ca059623586a120aa141424d87d50c5a08e426983ed0fd251043e78b27014213420adc007008e02bc32a8fcf0a260b2c32a8007015e02240238f8f0222056c0d586a1044a087c0cb83851385056e0038513015e0b2c7c781110caa21249cc83bb0f5e011c235808902b6087c3cf95f5038a0d64276415b800e144c057865510924e6402380890caa0e149dc83ed09721e7cafa8359190213bc0cb40af8112001c291800b09260fa4205865507fe57ec1128e29008e02bc15a8412815f02bc00383ff0a46002c24983e90816011c28983850c42441440d881d104a07340e781c90e961e643bf9305078a0f1c0c4804507860d0a086c0a1078d02be28991eb0815022600388b9008e0224205839709ea133c09b849503fa4ee2044c0af04720c6c28988b9000e148c34580470016124c057823902b602240868352811321249cc9327263220b43d784cf026e1e7cafa8395277210ac97c8f2f0352032c08d83ed07e2148424a87db05861b4c0bc95970111056e45c841f02ca20b435e83d5096d02be28988b9264e4c34057841f276a083c0ad816581e2123c6d9415b8016031e45c9327263202e61be838525f206da057c007008e144c05c8007001622e4023848f2772512c2d7404780160f441068655264e4c64023823d089a04dc97c4047815e011c005820d0a260b2c7c78111043e089432a88492732058c0cb81791ffe320422e832d2c8e122a057c0070a46002c04dc2770419011e00385230016083432a88490fa60f4420283f504ee08e2003c00b000e113419e830b034208341e885130136044413c84210086044c08b80470472056c12c80af049e2f6c3aa874b1e1e3c2c078820f06fa5194a3b860106fd02be289800b000e0cf412e825b08420c2c0d0849b07a2083422b84632cc602bc05880c703c605943a487d3273207846408179033e038458941e186660c841f7415b800e002c210820d0caa144c0ad824f25ce0596003800b067a0c2c0d0849b041a19541e884630a264ed410784a308e203c20adc8b117b5011e226849b0596195422b83f504be011c27d815a8137002c003833d06160684289820d05960f44982874f0e92202c9cc809b04720fd412f937f281616e204dc09b000e002c22681e12ade2c9c0058007041a144c9828749061606843a9842107a202840ff823d09b6010c0b28bdb049d07fe09b8da282cb002c003830b08c6598c0f186770a26083419e82cb00863c9c11e869d0d3214bc19695b702ca03843618369079d0786a8c8da68137002c003844d067a0c2c0d0849b0a26083416583d101e23c043a78751101618fc1558b26800f087411c8513000e040c194840f021a03c2003c5130472002c0d080070caa026c187841307ea21241dd8e990fa64e6440287af2c2e2c9c33a81e104924a9434e92a909b60cb423094e5272e13b20f0c11103420fd432a847903fe40240f08179033e021c214409b800e068411c851304be19541dd95a329ce4bfc344873b10161ddc196875106be4b042dc83cb07d20fdc19894eb127652448404007875a068411c840b07ea144c25782450016580c1ce8677215a4db421188b91d66001c178835f2572026a211d51d2afa0cb41afc5cf0ba20d7c34d440f820632ec19443e18016070210ec21d0a26002c1d68245056a3c8c593840d255a54cc881881d0c5a18bc196832f10020e740db9647014231ca10ec21d08460ca415a86550016120a10ec51d0a26002c1f0821d07d10f8628e851f056a578c32a851323d6562c107840f07c2106228fc5130016104c10ec21d07761af40f286188a3b03c47918b27037605ea28dcf0f01e113de32a840e8853079421443ef87de13da289c3a50caa0acc154800b05461094207c2b5081d14462fe8b2683ef0e340fb90aa8a1f00141ab82a4829f1c7c0a784348a171024170c2a5071a0b16940917909de49f2073c5610ce6039c32582e081cf158402a867309ba51ea061d1e501ce030c162414f829e12221dac3b51ef20e3493943b5876a0d5c7bd4415882a42a2283cb7d164d140e933838f24d1140619e8341065113fe7bb84ff06ae0e34060926725aa49a227fd1bd1eee467c0b0943b214d13f65938025090a091c217804c88ff49dc7bf838f24fd04d611c824508fe04d487a4391839a4c7213cc27903420a8c007842109b6083419e823d00fa47ac79e8765274d09e626784db0479) (q (ReplayFast.packedGroup 6 0x1d7c3bf93b5260a51bc64093370426011408982850346105a066c24500c6099c007844301e20e941d683350ca2041477080d309b60284593812f09d2168c066412f881603c40ea804300c6099c1d283ad066a110c1a7839d063e499c09c905102a64482082c0f1001e034c26d804300c6099c1d283ad0ca20704240816481a7018c13383a5075a0cd4007844301a603c2065c5a30195040688883ac81b70a2406d847c81ef018c18c80f1042e099a069d13710b6194477093b3044a05fa047c267075a0cd41d24063801616bc00580f100c606ac221844b089a3c8c12491330471018e00580f10ca23c8c049823900c63c4419282a9067a0ca428095fb0596582c00782251c520e14b1387f10ff21fec3f993990f3a1dfc40d8261078e0f1431083c309ce0564069833303920d72031c0f1001e001c79182390a6a024c33a86510342136c24d804300c6023c2339117064a0aa41f982648127001c005809281eb42c49ca968081e70bb42268ffb061503a6112913c819703c40658b26819f0b041f240cb8142156205ec3290a1a0922049c093074900862e785d5004101f61a095ca80cb02f497c404183be3cba007c041000e019417b800f058e0b7c18c953b0d7a021a032c0cb00ca003c45c80e9047203cc1548353048a0b2c03e953b1f1e1ae48f5877f0eca1fdc08d885b036a57bc06740f380ca010420940e9801e22e403280410826174c0f295ca81970c94032c065074201041f48653001e0eb4063c42523d6085c07881e50b3e141a032c00f00ca010415a8f3d066a13dc15940b9830a207a043c1e52559019600783a5072e3d7c9584041801e010404388b90446021c07995a30eee02e403280cb23d6083c06340cf864a06249ee925e8197021c032804101e2032c10b835306320c94ad183bb2a86216c3fb9399036a077c2ab40cba3d6021a05cc0870082003c16383a125620d4a032c239010e010400780cf05ca03cc032825f019a0b2c05c80cb05ee131407440cb819614d426140cb810e003c2e9825f01ed02e6165823904be2c9c24285390f521e94ae38809100e4c34400881b276a084430d861921120adc1cc82f726aa44ba032c23911720104079831901fa08c44ad800f010e0d4c0208319048a0b2c07e88b90b3e092407884970cc614d4032408784fe0104079800f0552021c0c295730849021e15482d9084a021cb158b26810f02e4043842505520ad4329859f0246443a05cc2a9084a0e940fe82d9164e17547a880f10a862d5485f82c102e6112a020c00f019e0b94020842509ca056413f88b90d160aa415a826d074a106c35c957d0eee206c49d81a70172048c2cf8b27143e4ab406c834107320d3205cc1a7105a1cec37b92bb0502046c14780cb01160d1c3b386d0808303cc020809387c2024c0784041a3d61394020800f019e03cc10780b908d20e841a98217056a0c5c07881050b3e2c9cad884a52492341412582391d5e150ca1994ef045210e43268315058102e607988b9041e003c424882f100a1f1c07a8325042e03c42cf8b270f5202e411c40f59172003c06780f513de55f207ac8b9019e3a6408a811b01ea03c40ef95630a22127a07ac46f1092154c2cf8b2700d60782007c0f3001e0bb427280cf09c2001c231964523ed003e079820d01e61084345823d0546003c15182cb0882497c8f5833d0ca609ca067c15b01e6033c23b80cf196203cc0e7815b035a03d4080824e81eb03cc0ad8467039e033c65881ad0caa06dc1688265056a568411c93270d7221244168f1912d24c3442d87d327321cec9199393164e068c097841b01ea119413881ef05c504be0e780f302b6119c0678cb1036e0b4432a82652b4208e420c83b9025d06de65881ad0caa01d42368318835b1954210837905ee19940db84ab268904be32a807d268a1d942e7946f04b2519477c80f0819f073c0ad80f3019e093c2108101867a195408040cf839e056c06783a106da0cbc1a982b52c063e5c12c848d01e251942e786e0819f033c192815b019e0de432a86890ea2146c06781cf02b604bc11c8655105e1f1c0d6820f06fa0e1497c81aa835b056c8f581ce825f19544248805064a1ea45938f110985033e0ad8655039e20b439d8849100a4e649938467025e126406781ad20c2581c593859f01e214d46c38248835b099412f92a10f5212dc07d40cf8932056c32a882d0e7621249cc86b91036001c20d823903fe11cc10e825929ce51bc0d68331043e099415a821507924ab440f80cf0116111c0eb421fa542099210ed1eb0caa099407d8b8528c907fe11c86550d121d4442493990d721ddc1978efd2556577c0c4957d008a09649ee958d094d04be0ad8655039e1a243a888492732001c09780f5065e518477e92ab2bbe4b3498f946b0e0e555a097c1cf02b607fc59384c302b6073c32a93270a6a44cc132812f049107fe32a8849100a1ea429c81e187fa09220e7c15b01e610941518299039e195415481e104721ae477e881b0246167c8448b2683c30aa40f081fd80f2130a0f0c2a909ca056414c826d0caa2c9c35c8f3d103e54cc3bb83370672175c1a08393069a0d8a0e7c2b50551056e0ad83a4836f199442493452732173c2e9955b27fa08e20adc3ad073a03cc10688b9065e55f412240f3801622e40e781e101e6099c08186b910b6) (ReplayFast.packedGroup 6 0x1ec1be8385001e0084112854329a20dbc02380610b5202e40438335008604041224087800e0aa415982a30126112a021c021001e08940238061001a16a403d854300c60dbca68837d070a136c02180b9010e034c00740b9800e0b7c18c82d705da024e0f292ad220620746588799114604345934087801a0cd49e195dd196a1d843b281610f32218c2cf809f164e028445a844c80f700840238063001e003411280610b52001c22a807b02f2061c8768193031e0dbc2b194d10066021c26d804326f64fbc18f82550b3e0bf42a38a71164e47ec242802504b204cc09d80a10962222422540878caa001c24980870caa08e407994e71fe211ea043c007055202e4151407b8042058c0074063801e003403183a7278e044410780470b52001c03d8369010d01ee0078021001a018c023807b03264f1a043c6f708a901ee0078225001a16a400382c304363b9c006800f074e167c27e4063804204c4007800d004208947d5806181021322023c00f004200341d48e5919960024018c00d001e39641d48ccb044a547c018822b0b3e56c424e40458b520032010c021008a0c641548245008e001a022c00d0b520084022806104ce0bb41dd80470d7a021c16f4061800e024c0108045008f0b2c006800f1f1e08b48f54045801a003c16c844b074a002c003849b0caa0a8c34488492afa1d44196869d1dd621ac3218299164e0b6c79b4021801a1a2c022802108960e94331849b0a2a195434792c90b9e0fb4a8685a9030900860068335004216a42754021906e1954010404584920aa41228655106d008600684430a2a16a446e82b504190036006802100c601141f380cb01e219441f1884903aa06ec95992eb164e03dc37680fb0b4608fc2448493094648d4b0d85972a650116007822501e201141d291b9055101160078225004238a41c2800d0042032c078865110921ae4ab18d8d25d64acc40d8b270c6603dc2d183350d26124c25192ad01790086031804719620b9404780cb00f2033c30a800d008a03c407e821700f616c42d18b2700c200840bd8fb10ff607543e687511f460b742f4898680f7018c023808f01e203f400680cb047201ec19a82b303aa3d6203dc063008e023c00680f105be0b640ea84ba808f033c2d180cf008e003407183dd01e1011e031800d01e2011c16f81d501ee06f2023c00d01e2011c1ff81d501e23d641244047801e011c06784db019601ec021861501e2194477080e9042e11bc0b1817927861d7c06640e981d24e6a023c0cf001e136c021861501960034022806301e2194413682d908960acc1d2866303aa3b841548225042e44f43bc87ad101221741ae835b008e1a4434981c501ae071c157937b0a2e0bec29783e50ee611841f6871f084e09d4a6a82390bce094c0f881930332130436e8f42819f041406780f9001a018c07882df01ee07547d14105819600340318245011e04062069103041903e6065800d001e033c07c83ff08260f4415a807a81f3032c19a80f10ca2003c07c844d09463b8445580e981d205e442e804681f303c40ea80cb008a07944e08239078e1e5c3ca87f30ebe4acc0da8556819f032c00680f105520acc15181d503ca3f12066c663066a1ddc42d93370d221a4c06b81c70516145c14d40cb81e20404192407985ae0cd42254021808a018c0788b2702661562006c0f1001a008403c83a5025a070203cc063001a03c409a84cd08a900860068021008a018c13383ad08860e9408184af1f5a143442d885d0ebe1f3c4c3925e8043003c0678063001a03c43288267075a0e940858102801b003c01080791a2e033406780cb07ae053c006945c819b01e400780cf00f2345c10580210197011403183e72502003c25684e702b204a4861817502de3e6c8eb91410072034404cc0ed0dd501e603c8021013208e40788535008a194400780cb08960aa409184b3019a0894714838512de156c4ab8986819b4c9c3e793788197194419a80cb262e1282065c3350ca2003c1128e29070a12ec12480bd2d2d01e603180f10302439418c40218132018c07880cb00420c6407b93b50e9e1fdc03080cd0b4601e417640cd80c605c2010c0cb0132003c0788335019a0924331807b055a008411c80f91a4e0cf207cd3b7123657a2010c00f0132032c066824900f60ab43318335008a03c401085a3276e2c9c2e785331e721a42010c5b1001e026406580cd049201ec331846f066a0b2c07884db00860cf415c82b1020a084c01091d50d2220640e3885b073241c4b2b40218b9e17540108b27058203e46ca8464820b490c0ec89d2819b0cd400780f1042e3a8c45593b5056a05e43a787490fee4acc03080470b461132065c06305b2112c15481230cc6041424080cd086a1c7c04b89f50b9e032a082c06305b2026407882a31ea212f40c240cd82ce120400780f100c60b64154812308960264136804522763c940c781c50756148c20d8233227a058c3bc885d0a2a0d741b1838925360cfc0ed406180c203c204cc42501e2528c192404581e20334888804480c3552c59340478cc61a4c28a8162808b033403180f1001e03f419282a904920c6404c832909b6010c03d866300c20f0c1df80450d261a4428a85190516058c0bc88ab193232d4109821901ae011a03dc8dd00f61454069c17902c5011642d88630e96)))) (q (q (ReplayFast.packedGroup 6 0x1249f7800f00f2003404b846100f6000c0388033008e3c7404e4049801e011403c800d012e1184786803300f6000c29190eb008e0184b4092ed019601241c58f7b1e12132c0d583bd0192077c6f38de12ca6316c19d8386819306ac59f8e331c5e049c637406180f600cc87581110006148c038813125da032c10b80c900c1011e03d80032c7a448c9399279099604941de8a890b062a2a022c00f006601ec29680451d82011a022c0450a5a003c019807b000601e40cd811d0e3e0f6421b85931eb6050c933411d8a5a025a022c52d002a01140c680970e3e143c16740458a5a0054007800300f2025c38f828d07ae0e0c21b8c4b06f600046298823025e0a4c08e835701a6448c0ae804482e32b0408c8b1a823b00cc0018f791f02145408e416f8a063dda0b3cf091f023d9c7bd8359099606aa074c0e91bcd01d61d08c611c122f6403a8e0482cb06bc730415ba50602649394151877a160c544414f9a9e0d0469f413b82060d0460b413586aa52c2097c71f032d03d6097838d01e904ce282851501ed01668f2825680a7014c02c40e79856077c570400781ce001a098c203000d04be4dd80068007000c003412d8442001a094c29f000d048e1ed8006824305f4003410f837e001a085d4f1000d042618e8006820b081c00341018ede001a07ed4ff000d03ee421800681df496400340d1a0ca001a056cf1f000d02ae445800680f7137c00340778d0a001a02dc673000d00f6337800680771a1c003403389b2001a00cce330a12388a00bc1af1a890056003807b09ba005400b847f0b5600ea00bcf7f000e00cc926966f002e0004143801500f6137403b85a5219a0f6493b843f251200f41a1807b036606a400c403bac3a52fa019c25100290066894816d2385005e1238015800e16b4003807b09ba00cc2d285ab002a0a341ec91fb251602dc058805a802b001c00a82270b56169434291f31efe00ec12b801903d601ec26e8017012d016e060927701560262019c0070cde01ec2d2810f0b5600648f9801503d6089c26e8f7f04ae025c01d80178762005c07791c2802f106c7bf928524fe0dac224807701a201b436293670f02005c1fd928b0b6243dca9780b1295900660038015044e01ec26e8077010a1c7c00c866f0b5641947bf8257012e0dc460f8373238640b479d80bb215d00668f9801503d6089c0078257000e1c7c93f80770b563dfc04b8c1f205a52343628db526ce005c94540158002001c8f9807b09ba01dc7bf805b0d0a092c2d285ab249a59bcabb86c50d8e1e0436980ad24fe025c2c883b12c3a106c30f902d00fe013c60f8033046651ec942836506ee11241fd80fb00320054380950081f716c411d830104d654bca8040adab0e1c7c1c1879125164a1411d820506020a2ca679129036249b204cc12b03be252a03dc0070b56001c03b807b01f649dc0a180990b4a025ca9e80ad086d03ee04c807b01f642bc7bf803901df001c7bf80770b560ec420d819b028e40b2056c18d0159026629780988177001c06880390b5601b41d880bb0d8d0266271807b800e003c07e927f09b201dc04c80ef014201ec54f40ef80ee2a1c03dc1c500f502667bf91c301a203ec8578039095a01dc04c917d01de1baa04cc077238603ec2568f7f01a242bc01c937b013244a207ec0070e3e136403b94ff14c64a2207dc00700e649dc34280fb00ee16ac2d2953d25120f6422f869901fa136453140fd886a050a07dc073012d01de0ac80770dae03ec38f847f00e7234c7638073000d03ee07d91c300ee1b5c0c580ad88120b3a03bc00701f6470c0dc815926f605449e7802902120b54339864d00ee13648ee80ac80ef001c33982d50c9a01dc204871f08fe157c2c840fb9efe05640b08f21215e023404b871f26f651c420480c102c63b041e940f9800e1a1c0ee89bb071e46fa07bc0070b5a001c73880791cca03dc6a18103139a13745518b5b042e3d4415a8fb10eee206c0e5893b06b64ab40e382970732079419382f90ee61b4c07c8f7512e61c2207cc5330a6a17b207bc079009639940ef80070b4a558c73440f583ba001a079c00729fe02840ee40f189ba001a074c3a11bc6316c03a8bd081c7077c47140d3a3f654b48548357215d033e8f783851e7e032c1ab952d23e5033600282ce819747c48f7838f1e7d00c6160827d0061031e33485d10a7202843f740bd800e41947978f4f092a065a05cc6610cc60ef2053c263155902760ef89fc813703d40538f8081270d04282866701425984631408f86823fd2043ceef071a42aa03dd6010a5501e62d5800680c707cc0034031a09a1222002c031000901864fb82171461011e1eb8096808b3de493c9123204e31c493d4043ac3a025a018c2a5071e0b12010ce2318da38acaa48e26801f1694003400d8b5a001a004c0a10a2a070a003c00d001e008422881ab075a195400383e9075201142108ccb084a0b2c02182390b3e2c9c00486670142174429c96670061010e0108451001a003c00384f907d1001e00685a900420c9421083ad0836001c17b8655018d00860078047000e00342d4806300f60df40908021226a124c021865500c22c9c04d808701fa01e415a80a124fe09549304087800e00343ac82df0632027416940618b3e0032021c493000e023c22181031742099a010c00d00c6) (q (ReplayFast.packedGroup 6 0x8c0084009802200244f080228013005c008805b2ce2007c011801b005200ac05480b3016a02dc4cb965126fa079c004401f89c600440b180810045005e00889d5004500460068079007a01e400b8011001e007c016807b01e200bc12b815700de52e47a98096807b005c008800f003e01ec07890c1234a055c8f28591012d00b6007801700220e0c03d80f100f200b40ab80bf2972010c121402d80f200441c1807b01e200b42c882430746025a008c017216a05540a980bf005a041c01e8011048500f600b815502a64304017c0792d22095a010c50b0585007e1eb83d9005e03040ab401780f2011400780170082003401e868b077a00840d5801f1c5e31bc2ea8341067600541d183eb00d249c200fc01f0779008601081aa807b011400b800d0082003c05c803d112a0194029810302ca018416484970142100403082c91cc626e402385d5024e046c08a85f500d61fba029c0650a1a014c04780a12622318c0ef87d1192621847c6405380a639dc64883410575014e24b81df25f242743df87c9068204ec0298c9a80cb019c032814f1a8a077c84e40658a1a023c05080651a91019e69f80e31a7901960ef931080a74acc65283108083003400b868b007a01141d0804b001e02e444a80e900ea14340478ee518c900f600b868b001e0114078803d01060034029804108064444503404180a601045548a89011e2a72020c0b9008214cc1268a030a66093419d806515160d041c34065814250645044053946e28b45188a332cfe28ba020c1ab14b2296cb3f8a54807b03c400b868b001e011401e9257026a0f6402080531d8e025a029c01501e2495c1ec868b03ee00343b696791eb61a347c1404181e20114033403d81e2005c345800f27de3b1cb1e803d002a025c1ab83d92b0e3e047c185930d1a13fa01ec00d001e54b407893ef1d8e005c345804529720e8c1f5806902de44b4346809a802f011400b800b008200f40298015297201ca029c00b0e5a014c1a08e2318da14cc1268b3c80a7002c63a8e2f0a6609345a1403d802e0104007807701fa028404980450016122401e807101e205dc02981111ef6106c1d18065015a4a0422c860d092200c407085052052040c025804714de5722049c017001e03f403b807101e2005c01e817700a6025a03bc017020201ce01e886480e3005c01e8041001e01c419580f280e301142718065002e12b402080a1001e03f48928071215603b47bd8039293e1b1c9ac811e80e3011400b800b001e03f401e807300ee025a032c017001e03f402080a1008a0564271912500ca03cc0af8f7a80cb05640848f7b002a025c25f81f6802f010400b800f008a03dc0498159039a01c40508065001a03dc6548341002a54b410440719c660104038853318f209345a34093812638cc54780f1035e379a049c0710082024c0788aad147614cc1268a0c812701040498c9701c631a2049c04100e2024c0488533049a2ce2049c071008a010405080f7001e00340498341015e0054a9683eb01ce49a2049c4970cce3a14299816b19fd01c60208017001e01146098b8300e2020c0788be101c62fc2038c0f7039a2fc4032c159014204e489290e124ae0f62020c017001e01140388093013a0ef40328c91146603c40208c60813b302c04180f1035e2f62032c00b00ca03c454f8aaf154a0d045668a0680cb195400580651cee03fc5ae406580ca077c0258e0516660d045664065a4520194599409380e2003c73d8ab101e2382402083bc80e3005c007804500e2327c1de80f711c233e2038c017001e0ef404e80710016056400780451cc2324473b81cd02720d04049409d801605640228b7b0fd604ec09c8093a1c2042400a40718ca203f41de800b008a01c44df8e67191604e416491251f1e3ecca4d8121077e0f0c089811704261b0415882b9027a0c4a038c03d226e50ba00bc1ab001e01c404e80171a9a297c07880410741005e007809314b203c400b83a08127002c022809301e229540418a5b14ae0d0400a80c9070a031c05240c9821a4614b5040c7a8ce14143f240a5808a002c1d194b9007a003c01890de8127002c44a83a1092e038c69e8d49173a024c1a082c9002a02bc1c28031018e351a018c00b0062122204ecc431452310407880e3074101c6007807118862ddc6208a6f15ad01c60078045027201c4005803d01fa4494050814f002a01dea5c886480e304e47538d531a862e9c6a682c90a66037405283a1044a0284097912480c306bc64440479912273c7114041892e0102022c0330006003c02291fb00f258741d894bf008e14b40cd80152c1201c4030807704961c0401f8ad480ef000c03d80470a5a005403c800f008a47ec03980332c3a0ec4a5f960900e201840f1825711f608d456f81f7009901c62c9871b1f7d0186934838d1eed011e0078033008a01e403d8073001a01dc1c2800327de01c40988235057e535c1db940f02f232043b087650fea218cb538aa914622ab4a448aa4808b003c0228047009354b4297404780f6000c022804927de01e4006809708c2011c5548a5724d6440c502404780f6000c022804927de01c40078079001a025c2308033008e01844fb8a2b1452077c7e24047806601ec54081df008d018603d8003008a01249f7800f012e11840308a59156209045034061808a) (ReplayFast.packedGroup 6 0x2aa410b83b2803f148c08c84c713ae35247178497014212d43e287bf0f921e6c3e5877f078e027c63184d5088a035428c815f06120abc1b140198002002403c800f00f600647478ab91d0a2dcc2638c24803300040048079001e01ec00c8db5051a00a400f811915622a3c50682bf092e0b2c053401f801e00a403c801f16d62d1c7018b62803f01e400796cb1c6639ec00f8d4c80532e9c60d8ad317e2007e15a80a124910066000800900f2003c03d801f003249ec7c191fb1d8e4a0c8598125023205845d3839f15a5007e000800900f2003c03d801705ce1f143fb8029003e38cc60981f519e9007eb50801e80532ac4b508aac802f0f34004800f00f60b0404483df20c619249bd8016803f002403d8ab116d6306c08c96ca8033000403c800f0256596c3fd873d003217445b58d53183633e410b8daa8033002403d81f916de2ad42638e8a8027077c8d34001801201e40078033074200045eb8bdd17c22f645e885d50a66028443b8801103a3f445614001801200cc1d08079001e00046f38e1301222ce470480a10cce0ad42998fb12b661ddc3e687ff0c7a0b34165835b0aea060c26a4001801200cc1d08079001e01ec0008a7f150229f40a089fc800300240198079112a003c009800116662cc459a8b2b0a660284ad588768003002403c800f006600a4000819d01a6021c20a95a7002900060048029003e004403c800f0066006412591a5218236d400083d9005a51c49e5830c805b41f485990ab042e15ac6fc401f802201ec02d967100f2003c97694bf01a6105200cc2570d4a00fa009c009003200240078033003e004c0e2802916662cac02480a11ef500a6004801f00660e8403c800f056a3d9c128824b234a36d479f83d9009a085c6fc401f80f2003c01996531bfa2cd47bd821707ae01bc79f4019801e02e401983a100f205840ae80132ca638146fe8b351bc6085c7d887770f9a156426b835c802700cc1d08079001e004c2ea8df916663ec489f4013817200cc1d0839f23aa2b92004c00f00220b94004815901e200340148079003e006400a838d01aa00b48fd83b1224a106c0179283004a4a0401a85b1088a06cc03683430d8a0a0c37887810c2204fc22e801307f649f2017c009005201e400f8019005a47ec00a844700220e3489280d501e205641729281036600bc01a93e5068645e41488ec9247500d62c8961d002a0e3401a8039006e08cc3b8808720520644010402f802a111c06a838d02b200448649269048e0a5c0e891f0805b005406a83570022056404b912307b20a3421f927b24f21d6c0d990c924ce091c14b81d1019d006600f8009005201e400681592a5a0e8c0348019005e0104016402f8912106c01b8146805b409c1c79028803312240ac8385086610b40168fcb2052004481781b305ca006426596af0f4500b62448433083652e41d181590022030cae48007005a00fa00fc009005201e400680f102b205a40b6801f2a5a12241d1841b00d2010c1c28433085a366c4c982010d8a1b1c3c086d3008a022c00cc489083600bc817902b06d64d6c1fd81331dfe0062022d0ab238202ec8144043803e003400483a300d2122420d952d02da05a4014807901e203e420a949f0d8a1b1c3c086d312e600bc021815b24e640a42d895b52d4a49f2021c38f204e0106ada8195019900be21f81ed09220384818401f801205b40b480290022016c00a835701aa007c04b90a9237e0f643c8949f087e0c1458a92790d92000417f9266803f00a40048015071a05b40b480110296053403c80f102b247ec1d880f5010e02ec814804f086208cc00f40298022003400480f1005e337401295870b623e0403c804102d205b4777802900861244308909725b2025c11d82572c3a0a8402a81e880873e0479581a91ef6113c078815908b2117400a809711363df406c83b106d6106c1fd89a503a500a60b6958701e2004402d9455162a116404b83b128f6106c02780288083561c0088f7b089e01e400680250b6203c40ac82e51e1206cc2658145077a1bcc37a83c10f420104a2a95d308b23df404b80a307f50106008800d1eee432411d824b00d218447b3801508ba036c7be403d8eb65152017c03d00123e047c18079048e09447b3802f00220004143805f00b63abc7c18f8108a60b940a6816d1e56035c0d482f9054e1e84026871f23f60f5ca968f7d1ef20d9400a841d07f20bbc028403d80220034004815905ca00f479f8f811f06092c229800100be07ac14a822f0e4a4e94978804102da3cac0d482f301b2030c00a404180220b94784830d26960a747618f1a807b3e0c03c80090022016c1728f8104ae3d9c229828b005e05b418283071e561e447bb80d703520bd41ac82eb0e4e0d12017c00d001203c40ac8f09005e3de404c85b1007a0f64601845a807b00447bc81b300ba114c17280971ef612241b384cb0836051437986f50f4221c41fd8ed72b6a3df2017c1b300ba0a2c229801105ca47ec1d88f7b0996051437a887105e63b5c219966e805b004402d91552a1100a600a80f502b200a41c68f81113656a476b4029a50240a429295a8803f00841778196802f004402d80948013003400b80150012154c008805b2ce2008c00f8081003600a401580852ca20b8200bc0090aa60044244906d0045002603c80091122))) (q (ReplayFast.packedGroup 5 0x2eba004c011012e004c00080091e8d005e00880f102ee51e418a843b04f6067a009c0ab00010036009800d010200ac04280b707ca0f4c00240138002000c008807900450036000800309c5002622c80ac80030034004803300f6003c03c8001002e0ec400c80131d820f5c00e801f03be49cc0128b051649009603c80330762003cb6583b5178203245e3401f803a0024007803300f600640098ec107ae01e400b83b11ba637346e18d191b9e2c8c2ea80a1056a10f46da9248803b002403c80190066000444a81372a6d00660048079002e00cc000807b0032007408c8db31e5e125c5f3401d8002007400480790066005c03d8019001e009400f8db31559009603d8db31551007e03d81e520d6054200ec00900f600cc03c8001002e00640079633003a29d44fd8a7714f619842ea8028803b002403d803300f2000400b8019001e04640b88bcf178e2f2c05c802c8033050c0ef81372c51004e00480790066005c1d88001001e42a40ef81371ac2004c2088dcf0baa00541cd90b2802f002420d8001002201ec02d9671001e00641c281df06a2007489595b101d607ec02b801f002e10f40f6802525ca52b42e485c72b6a00bc9bd9473033d00be008838501f20bd4291838b188a3c247ae8f671dae091c0d282911d9e035c9b74025802200241c2807b00ae03e400081df003a0d4403c852302de0ba4012838b2812383c0b34025801201ec02b80010022016cb38807926f603341f695b5033e0444976947109e602fc860851504d200fc5b1401f80120044007803d0c2202fc11d830d01de03ea00ec38500f2003c012812b1f060d5c217952d002900660088001001201ec02d967100f2003c00c801f003a00bc7a78035006e17540208017007209bc08c9241057e097c55340418012004403d805b2ce2003c012803d05820f7c6e8937b281100e603d927b1d8e42ca01bc00900f600040078079005e00d41de84971a8a2a9408c84b50f921dfc9588cf0806b5b2c10b8119076500be05c807b0262046401783bd16ba125c25a966d06c100be2ea802f167e125c05084b50f8a1f244018751119a15ba017d6a111260d8200ec01f000201e4007801d15962b2455e88d9066a0d8200ec01f001e02e40008079005a0ef45cf8f4f056a2e3c00e814903f2173c00b402d8baa00a45ce8149171900a6b5085330fe21fcc3fe881b0ade3f4405081aa803f002400780b9000201e403d801f0106303c5f68ba3182e125c05096a117261fc43fc87fb066a1f2c3e3877f06ba588c26a401f80f6007c5af8131090e2d9c299811915da2b3c1fe8748803f02e420d807b0052046400f83748053) (q (ReplayFast.packedGroup 4 0x140468017002a00241b88129018a037c0cf4003802200641918001000a003c8fd8017002a0034001800b09c6004c161850b000e0162009c009002e0064000801100263d1c002800d0b22587402d89712c76095c1b8817680330004056801300020054002800d07620044007800b002e0d2430683df00b60c0451e93ed23f6164400184e3062a05dc3268381002e005400080030016509c01040178002034400a82cf000202b422c80ab018202c458480d10a150056002800d00020e143458015015a042c3028b65017a024200ac001000a00342c880152c3a005c0cb8647001e37440824017800a00341d880010b220054160800f0209005608782ee801b002400880f10245002600280010006002c040801b0056021405480b7092201e411983d30041001600080030016001403f8085015202dc95b8491002a312c4b6834112e90016000812d00220004009800d0006002c04b83b500c6003c00480b101ca03840028017020a0df402c8307046e05dc08880f10002006444a80ad0b9e53b401f8001001601f442b85051685006600080030206012c8418026802f025c00480b1001e000400180310209001600880970012038402d800d001e000400982471d5e03940588003001612241a580f1015a041401882ef000a101c1c08017062a) (ReplayFast.packedGroup 1 0x7601e40028003000200440038257060e02aa002c0010022016c0018005001a1644b0e800913b60c0c05540078002004402d800324b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37072 : (runProg 6 (evenMask 217) (s37072,get4 s37072 0) p37072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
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
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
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
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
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
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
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
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6617 := (m.poolC false [33, 46] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h68 h78 h84 h94 h100 h107 h108 h111 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u78 Z1536 78) 94) 126)
  have u96 := (R u126 (R u94 (R u78 Z1542 78) 94) 126)
  have u90 := (R u126 (R u94 (R u78 Z1545 78) 94) 126)
  have u86 := (R u126 (R u94 (R u78 Z1546 78) 94) 126)
  have good : Claims4 f s37072 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3787,(R Z6961 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R Z4776 u86 86),(R Z7558 u111 111),(R u65 Z847 65)⟩,⟨Z1899,(R Z5398 u90 90),Z1899,Z1899⟩,⟨Z2865,Z5778,Z2865,Z2865⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z3999 u96 96),Z7090,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4865,(R (R Z7751 u28 28) u111 111),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2070,Z5484,Z2070,Z2070⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z5859,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4361,Z7219,(R u65 Z421 65)⟩,⟨Z1378,(R (R Z5245 u86 86) u96 96),Z1378,Z1378⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5586 u93 93),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3441,(R Z6750 u68 68),Z3441,Z3441⟩⟩,⟨⟨(R Z623 u14 14),Z4567,Z7363,(R Z623 u14 14)⟩,⟨(R u65 Z1704 65),(R Z5325 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2645 116),(R (R Z5677 u100 100) u107 107),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3620,(R (R (R Z6845 u28 28) u68 68) u111 111),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3830,Z6987,(R u65 Z23 65)⟩,⟨(R u84 Z894 84),(R Z4796 u90 90),Z7605,(R u84 Z894 84)⟩,⟨Z1931,(R Z5414 u90 90),Z1931,Z1931⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5795 u107 107),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4205 u86 86) u100 100),Z7122,(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),Z4886,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2115 121),Z5503,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3263 u111 111) u125 125),Z6049,(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4413 u93 93),(R Z7248 u28 28),(R Z466 u14 14)⟩,⟨Z1461,(R Z5261 u86 86),Z1461,Z1461⟩,⟨Z2427,(R Z5612 u96 96),Z2427,Z2427⟩,⟨Z3500,(R Z6774 u68 68),Z3500,Z3500⟩⟩,⟨⟨Z705,(R Z4611 u107 107),Z7412,Z705⟩,⟨Z1736,(R (R Z5348 u90 90) u96 96),Z1736,Z1736⟩,⟨(R u116 Z2697 116),(R Z5695 u100 100),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3663,(R (R Z6875 u68 68) u111 111),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R Z7019 u111 111),(R u1 Z41 1)⟩,⟨Z958,(R Z4816 u93 93),(R Z7651 u28 28),Z958⟩,⟨(R u7 Z1981 7),(R Z5437 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),(R Z5816 u107 107),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4263 u90 90) u96 96),Z7153,(R u71 Z331 71)⟩,⟨(R u84 Z1215 84),(R (R Z5197 u86 86) u90 90),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z5526 u93 93) u100 100),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3339,Z6609,Z3339,Z3339⟩⟩,⟨⟨Z515,(R Z4458 u96 96),(R Z7275 u111 111),Z515⟩,⟨Z1564,(R (R Z5280 u86 86) u107 107),Z1564,Z1564⟩,⟨(R u121 Z2535 121),(R Z5636 u96 96),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3546,(R Z6797 u68 68),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z748 71),Z4654,(R Z7446 u28 28),(R u71 Z748 71)⟩,⟨Z1768,(R (R Z5364 u90 90) u107 107),Z1768,Z1768⟩,⟨Z2761,Z5716,Z2761,Z2761⟩,⟨Z3708,Z6902,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3885,Z7061,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1038,(R Z4838 u100 100),Z7713,Z1038⟩,⟨Z2030,Z5468,Z2030,Z2030⟩,⟨(R u57 Z3029 57),Z5838,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4299 u90 90),(R Z7192 u28 28),(R u71 Z364 71)⟩,⟨(R Z1312 u28 28),(R (R (R Z5222 u86 86) u93 93) u96 96),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u108 (R (R Z2289 u100 100) u107 107) 108),(R Z5560 u93 93),(R u108 (R (R Z2289 u100 100) u107 107) 108),(R u108 (R (R Z2289 u100 100) u107 107) 108)⟩,⟨Z3385,(R (R Z6728 u68 68) u111 111),Z3385,Z3385⟩⟩,⟨⟨Z557,(R Z4508 u100 100),Z7332,Z557⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5301 u86 86),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u116 Z2602 116),(R Z5658 u100 100),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3593,(R Z6822 u68 68),Z3593,Z3593⟩⟩,⟨⟨(R u78 Z797 78),Z4692,Z7494,(R u78 Z797 78)⟩,⟨Z1825,(R Z5381 u90 90),Z1825,Z1825⟩,⟨Z2838,(R Z5756 u107 107),Z2838,Z2838⟩,⟨Z3756,(R Z6929 u111 111),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3805,Z6965,(R u1 Z11 1)⟩,⟨(R u65 Z854 65),(R Z4781 u86 86),(R Z7578 u28 28),(R u65 Z854 65)⟩,⟨Z1905,(R Z5402 u90 90),Z1905,Z1905⟩,⟨Z2872,Z5782,Z2872,Z2872⟩⟩,⟨⟨(R Z268 u14 14),Z4018,Z7099,(R Z268 u14 14)⟩,⟨(R u7 Z1137 7),(R Z4870 u107 107),(R (R Z7760 u28 28) u111 111),(R u7 Z1137 7)⟩,⟨(R Z2077 u100 100),Z5488,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z5864,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4371 u93 93) u96 96),Z7226,(R u65 Z428 65)⟩,⟨Z1386,(R (R (R Z5249 u86 86) u100 100) u107 107),Z1386,Z1386⟩,⟨Z2404,(R (R Z5590 u96 96) u100 100),Z2404,Z2404⟩,⟨Z3447,(R (R Z6754 u28 28) u68 68),Z3447,Z3447⟩⟩,⟨⟨(R Z651 u93 93),Z4581,Z7378,(R Z651 u93 93)⟩,⟨Z1714,(R (R Z5332 u90 90) u93 93),Z1714,Z1714⟩,⟨(R u116 Z2649 116),(R Z5681 u100 100),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3642,(R Z6850 u68 68),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,(R Z6994 u28 28),(R u65 Z28 65)⟩,⟨Z928,(R Z4800 u96 96),Z7611,Z928⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5420 u93 93),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u116 Z2923 116),(R Z5800 u107 107),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4216 u86 86),(R Z7129 u28 28),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),Z4891,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2128 121),Z5507,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3320,Z6201,Z3320,Z3320⟩⟩,⟨⟨(R u78 Z479 78),(R Z4419 u93 93),(R Z7252 u28 28),(R u78 Z479 78)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5266 u86 86),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z5617 u96 96) u107 107),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3506,(R Z6782 u68 68),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z714 7),(R Z4619 u107 107),Z7418,(R u7 Z714 7)⟩,⟨Z1755,(R (R Z5352 u90 90) u100 100),Z1755,Z1755⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z5699 u100 100),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3670,Z6887,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3873,Z7038,(R u1 Z45 1)⟩,⟨(R u84 Z1001 84),(R Z4820 u93 93),(R Z7690 u28 28),(R u84 Z1001 84)⟩,⟨(R u7 Z1990 7),(R Z5448 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),Z5821,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4275 u90 90),Z7162,(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),(R (R Z5202 u86 86) u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2206,(R Z5540 u93 93),Z2206,Z2206⟩,⟨Z3353,(R Z6714 u68 68),Z3353,Z3353⟩⟩,⟨⟨Z520,(R Z4467 u96 96),(R Z7284 u111 111),Z520⟩,⟨Z1597,(R Z5285 u86 86),Z1597,Z1597⟩,⟨(R u121 Z2544 121),(R Z5640 u96 96),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3563,(R Z6806 u68 68),Z3563,Z3563⟩⟩,⟨⟨Z768,Z4663,Z7456,Z768⟩,⟨Z1779,(R Z5369 u90 90),Z1779,Z1779⟩,⟨(R (R Z2769 u118 118) u125 125),Z5730,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3715,Z6906,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z156,Z3915,Z7071,Z156⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z4846 u100 100),(R Z7734 u28 28),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2042,Z5472,Z2042,Z2042⟩,⟨(R u57 Z3033 57),Z5846,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4306 u90 90),Z7197,(R Z386 u68 68)⟩,⟨Z1358,(R (R Z5228 u86 86) u93 93),Z1358,Z1358⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z5566 u93 93),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,⟨Z3412,(R Z6735 u68 68),Z3412,Z3412⟩⟩,⟨⟨(R u108 Z576 108),(R Z4518 u107 107),Z7342,(R u108 Z576 108)⟩,⟨(R u1 Z1666 1),(R Z5305 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2629,(R (R Z5663 u100 100) u107 107),Z2629,Z2629⟩,⟨Z3608,(R Z6830 u68 68),Z3608,Z3608⟩⟩,⟨⟨Z811,Z4714,(R Z7512 u28 28),Z811⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5385 u90 90) u107 107),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2849,Z5762,Z2849,Z2849⟩,⟨Z3760,Z6935,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3822,Z6973,(R u1 Z15 1)⟩,⟨Z869,(R Z4788 u90 90),(R Z7588 u28 28),Z869⟩,⟨Z1919,(R Z5406 u90 90),Z1919,Z1919⟩,⟨Z2876,Z5786,Z2876,Z2876⟩⟩,⟨⟨(R u78 Z291 78),Z4028,Z7106,(R u78 Z291 78)⟩,⟨(R u7 Z1145 7),Z4876,Z7781,(R u7 Z1145 7)⟩,⟨(R Z2081 u100 100),Z5494,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R (R Z3233 u61 61) u64 64),Z5868,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z440,(R Z4383 u93 93),Z7231,Z440⟩,⟨Z1390,(R (R Z5253 u86 86) u100 100),Z1390,Z1390⟩,⟨Z2411,(R (R Z5594 u96 96) u100 100),Z2411,Z2411⟩,⟨Z3471,(R Z6759 u68 68),Z3471,Z3471⟩⟩,⟨⟨(R u78 Z683 78),(R Z4591 u107 107),(R Z7396 u111 111),(R u78 Z683 78)⟩,⟨Z1723,(R (R Z5336 u90 90) u93 93),Z1723,Z1723⟩,⟨Z2656,(R Z5686 u100 100),Z2656,Z2656⟩,⟨Z3649,(R Z6857 u68 68),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3841,(R Z7000 u28 28),(R u65 Z33 65)⟩,⟨(R Z940 u20 20),Z4807,Z7617,(R Z940 u20 20)⟩,⟨Z1957,(R Z5425 u93 93),Z1957,Z1957⟩,⟨(R u57 Z2937 57),(R Z5805 u107 107),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4226 u86 86),(R (R Z7134 u28 28) u111 111),(R u71 Z322 71)⟩,⟨Z1191,Z4897,Z1191,Z1191⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z5514 u93 93) u96 96),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3325,(R Z6409 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z496,(R Z4427 u96 96),Z7260,Z496⟩,⟨Z1555,(R Z5271 u86 86),Z1555,Z1555⟩,⟨Z2507,(R Z5625 u96 96),Z2507,Z2507⟩,⟨Z3522,(R Z6786 u68 68),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z722 7),Z4642,Z7427,(R u7 Z722 7)⟩,⟨(R Z1759 u100 100),(R (R Z5356 u90 90) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2719,(R Z5703 u100 100),Z2719,Z2719⟩,⟨Z3677,(R Z6891 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3877,Z7042,(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z4825 u93 93),(R Z7696 u28 28),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u7 Z1996 7),(R Z5453 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z5826,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4283 u90 90),Z7179,(R u7 Z339 7)⟩,⟨(R u57 Z1250 57),(R (R Z5206 u86 86) u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2210 u44 44),(R Z5549 u93 93),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3372,(R Z6718 u68 68),Z3372,Z3372⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4477 u100 100) u107 107),(R Z7310 u28 28),(R Z541 u107 107)⟩,⟨(R (R Z1602 u93 93) u96 96),(R Z5290 u86 86),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨Z2556,(R Z5645 u96 96),Z2556,Z2556⟩,⟨Z3570,(R Z6810 u68 68),Z3570,Z3570⟩⟩,⟨⟨(R Z779 u14 14),Z4671,Z7467,(R Z779 u14 14)⟩,⟨Z1791,(R (R Z5373 u90 90) u107 107),Z1791,Z1791⟩,⟨Z2826,Z5741,Z2826,Z2826⟩,⟨Z3722,Z6910,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3947,Z7076,(R Z164 u20 20)⟩,⟨(R Z1075 u93 93),Z4852,(R Z7740 u28 28),(R Z1075 u93 93)⟩,⟨Z2049,(R Z5476 u107 107),Z2049,Z2049⟩,⟨(R u121 Z3046 121),Z5851,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4315 u93 93),Z7204,(R u1 Z395 1)⟩,⟨(R Z1364 u28 28),(R (R Z5234 u86 86) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2313,(R Z5572 u93 93),Z2313,Z2313⟩,⟨Z3422,(R Z6740 u68 68),Z3422,Z3422⟩⟩,⟨⟨(R u108 Z585 108),Z4534,(R Z7350 u111 111),(R u108 Z585 108)⟩,⟨(R u65 Z1689 65),(R Z5310 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2635 u52 52),(R Z5668 u100 100),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3612,(R Z6834 u68 68),Z3612,Z3612⟩⟩,⟨⟨(R u1 Z821 1),Z4724,(R Z7524 u28 28),(R u1 Z821 1)⟩,⟨Z1874,(R (R Z5389 u90 90) u107 107),Z1874,Z1874⟩,⟨Z2853,Z5767,Z2853,Z2853⟩,⟨Z3775,Z6940,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3826,Z6981,(R u65 Z19 65)⟩,⟨Z884,(R Z4792 u90 90),(R Z7592 u28 28),Z884⟩,⟨Z1923,(R Z5410 u90 90),Z1923,Z1923⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5790 u107 107),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4042,Z7111,(R u7 Z305 7)⟩,⟨(R u71 Z1158 71),Z4881,(R Z7816 u111 111),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z5499,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z5973 u68 68),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨Z456,(R Z4399 u93 93),Z7241,Z456⟩,⟨(R u84 Z1429 84),(R (R Z5257 u86 86) u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2420,(R Z5602 u96 96),Z2420,Z2420⟩,⟨Z3489,(R Z6767 u68 68),Z3489,Z3489⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R Z4601 u107 107),Z7403,(R u94 (R u78 Z690 78) 94)⟩,⟨Z1727,(R (R Z5342 u90 90) u96 96),Z1727,Z1727⟩,⟨Z2665,(R Z5691 u100 100),Z2665,Z2665⟩,⟨Z3654,(R Z6864 u68 68),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3859,(R Z7006 u111 111),(R u1 Z37 1)⟩,⟨(R u84 Z947 84),Z4811,(R Z7644 u28 28),(R u84 Z947 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5433 u96 96),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u57 Z2945 57),(R Z5812 u107 107),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4246 u86 86),Z7147,(R u71 Z327 71)⟩,⟨Z1202,Z4902,Z1202,Z1202⟩,⟨(R u108 Z2164 108),(R (R Z5519 u93 93) u96 96),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3331,(R Z6537 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z503,(R Z4440 u96 96),(R Z7269 u111 111),Z503⟩,⟨Z1559,(R Z5276 u86 86),Z1559,Z1559⟩,⟨(R u57 Z2518 57),(R Z5630 u96 96),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3530,(R Z6793 u68 68),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z736 71),Z4649,Z7439,(R u71 Z736 71)⟩,⟨Z1763,(R (R Z5360 u90 90) u100 100),Z1763,Z1763⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z5707 u100 100),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3692,Z6895,Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z88,Z3881,Z7047,Z88⟩,⟨Z1023,(R Z4833 u96 96),Z7707,Z1023⟩,⟨(R u71 Z2013 71),Z5462,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3019 57),Z5834,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4294 u90 90),(R Z7185 u111 111),(R u7 Z343 7)⟩,⟨Z1296,(R Z5212 u86 86),Z1296,Z1296⟩,⟨(R u108 Z2280 108),(R (R Z5553 u93 93) u107 107),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3378,(R Z6723 u68 68),Z3378,Z3378⟩⟩,⟨⟨Z546,(R Z4490 u100 100),(R Z7322 u28 28),Z546⟩,⟨Z1614,(R Z5296 u86 86),Z1614,Z1614⟩,⟨(R (R Z2582 u52 52) u54 54),(R Z5652 u96 96),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3578,(R (R Z6815 u68 68) u111 111),Z3578,Z3578⟩⟩,⟨⟨(R Z784 u14 14),Z4682,Z7473,(R Z784 u14 14)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5377 u90 90),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2832,Z5750,Z2832,Z2832⟩,⟨Z3750,Z6920,Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3983 u86 86),Z7083,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,Z4857,(R (R Z7745 u28 28) u111 111),Z1088⟩,⟨Z2055,(R Z5480 u107 107),Z2055,Z2055⟩,⟨(R u121 Z3059 121),Z5855,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4343,Z7210,(R u1 Z402 1)⟩,⟨Z1372,(R (R Z5239 u86 86) u96 96),Z1372,Z1372⟩,⟨Z2339,(R Z5580 u93 93),Z2339,Z2339⟩,⟨Z3428,(R (R Z6745 u68 68) u111 111),Z3428,Z3428⟩⟩,⟨⟨Z599,(R Z4554 u107 107),(R Z7355 u28 28),Z599⟩,⟨(R u65 Z1698 65),(R Z5320 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2640 116),(R (R Z5672 u100 100) u107 107),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3616,(R (R Z6840 u28 28) u68 68),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z830 1),(R (R Z4772 u86 86) u100 100),Z7534,(R u1 Z830 1)⟩,⟨Z1893,(R Z5394 u90 90),Z1893,Z1893⟩,⟨Z2859,Z5774,Z2859,Z2859⟩,⟨Z3782,(R Z6949 u28 28),Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3789,Z6962,(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z4777 u86 86),Z7567,(R u65 Z849 65)⟩,⟨Z1900,(R Z5399 u90 90),Z1900,Z1900⟩,⟨Z2866,Z5779,Z2866,Z2866⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4002 u100 100),Z7095,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1129,Z4866,(R Z7753 u28 28),Z1129⟩,⟨Z2071,Z5485,Z2071,Z2071⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z5860,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4362,Z7220,(R u65 Z422 65)⟩,⟨Z1379,(R (R Z5246 u86 86) u96 96),Z1379,Z1379⟩,⟨(R (R Z2347 u111 111) u125 125),(R (R Z5587 u96 96) u100 100),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3443,(R Z6751 u68 68),Z3443,Z3443⟩⟩,⟨⟨Z625,Z4568,Z7364,Z625⟩,⟨Z1706,(R Z5326 u90 90),Z1706,Z1706⟩,⟨(R u116 Z2646 116),(R (R Z5678 u100 100) u107 107),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3633,(R (R Z6847 u28 28) u68 68),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3831,(R Z6989 u111 111),(R u65 Z25 65)⟩,⟨(R u84 Z906 84),(R Z4797 u90 90),Z7606,(R u84 Z906 84)⟩,⟨Z1937,(R Z5415 u90 90),Z1937,Z1937⟩,⟨(R u116 Z2910 116),(R Z5796 u107 107),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4207 u86 86) u100 100),Z7123,(R u7 Z315 7)⟩,⟨(R u71 Z1169 71),Z4888,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2117 121),Z5504,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,Z6141,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z467 78),(R Z4414 u93 93),(R Z7249 u28 28),(R u78 Z467 78)⟩,⟨Z1464,(R Z5262 u86 86),Z1464,Z1464⟩,⟨Z2454,(R Z5614 u96 96),Z2454,Z2454⟩,⟨Z3501,(R (R Z6776 u68 68) u111 111),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z707 7),(R Z4613 u107 107),(R Z7413 u28 28),(R u7 Z707 7)⟩,⟨Z1743,(R (R Z5349 u90 90) u96 96),Z1743,Z1743⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z5696 u100 100),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3665,Z6884,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,Z7021,(R u1 Z42 1)⟩,⟨Z969,(R (R Z4817 u93 93) u107 107),Z7653,Z969⟩,⟨(R u7 Z1984 7),(R Z5438 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z5817,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4266 u90 90) u100 100),(R Z7155 u111 111),(R u71 Z332 71)⟩,⟨(R u84 Z1227 84),(R (R Z5198 u86 86) u90 90),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2200,(R (R Z5527 u93 93) u100 100),Z2200,Z2200⟩,⟨Z3341,(R Z6617 u111 111),Z3341,Z3341⟩⟩,⟨⟨Z517,(R Z4459 u96 96),Z7277,Z517⟩,⟨Z1566,(R (R Z5282 u86 86) u107 107),Z1566,Z1566⟩,⟨(R u121 Z2538 121),(R Z5637 u96 96),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3547,(R Z6799 u68 68),Z3547,Z3547⟩⟩,⟨⟨(R Z754 u111 111),Z4658,(R Z7448 u28 28),(R Z754 u111 111)⟩,⟨Z1770,(R Z5366 u90 90),Z1770,Z1770⟩,⟨Z2764,(R Z5719 u107 107),Z2764,Z2764⟩,⟨Z3710,Z6903,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3886,Z7068,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1041,(R Z4839 u100 100),(R Z7715 u111 111),Z1041⟩,⟨Z2031,Z5469,Z2031,Z2031⟩,⟨(R u57 Z3030 57),Z5840,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4300 u90 90),Z7193,(R u71 Z368 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5223 u86 86) u93 93) u100 100),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u108 (R (R Z2290 u100 100) u107 107) 108),(R Z5563 u93 93),(R u108 (R (R Z2290 u100 100) u107 107) 108),(R u108 (R (R Z2290 u100 100) u107 107) 108)⟩,⟨Z3386,(R Z6731 u68 68),Z3386,Z3386⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z4510 u100 100),(R Z7333 u28 28),(R (R Z571 u28 28) u44 44)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5302 u86 86),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z5660 u100 100),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3594,(R Z6823 u68 68),Z3594,Z3594⟩⟩,⟨⟨(R u78 Z799 78),Z4698,(R Z7502 u28 28),(R u78 Z799 78)⟩,⟨Z1831,(R (R Z5382 u90 90) u107 107),Z1831,Z1831⟩,⟨Z2842,(R Z5758 u107 107),Z2842,Z2842⟩,⟨Z3757,Z6931,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3806,(R Z6968 u111 111),(R u1 Z12 1)⟩,⟨(R u65 Z856 65),(R Z4782 u86 86),Z7580,(R u65 Z856 65)⟩,⟨Z1909,(R Z5403 u90 90),Z1909,Z1909⟩,⟨Z2873,Z5783,Z2873,Z2873⟩⟩,⟨⟨(R Z269 u14 14),Z4022,Z7100,(R Z269 u14 14)⟩,⟨(R u7 Z1139 7),(R Z4873 u107 107),(R Z7762 u28 28),(R u7 Z1139 7)⟩,⟨(R Z2078 u100 100),Z5489,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3211,Z5865,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4374 u93 93) u100 100),Z7227,(R u65 Z430 65)⟩,⟨Z1387,(R (R Z5250 u86 86) u100 100),Z1387,Z1387⟩,⟨Z2406,(R (R Z5591 u96 96) u100 100),Z2406,Z2406⟩,⟨Z3449,(R Z6756 u68 68),Z3449,Z3449⟩⟩,⟨⟨(R u78 Z679 78),Z4582,(R Z7380 u111 111),(R u78 Z679 78)⟩,⟨Z1715,(R (R Z5333 u90 90) u93 93),Z1715,Z1715⟩,⟨Z2651,(R Z5683 u100 100),Z2651,Z2651⟩,⟨Z3644,(R Z6851 u68 68),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3837,(R Z6995 u28 28),(R u65 Z30 65)⟩,⟨Z932,Z4803,Z7612,Z932⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5421 u93 93),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z5801 u107 107),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4218 u86 86) u107 107),(R Z7130 u28 28),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),Z4892,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2131 u107 107),Z5508,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3321,Z6213,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z484 78),(R (R Z4421 u96 96) u100 100),(R (R Z7254 u28 28) u111 111),(R u78 Z484 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5268 u86 86) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z5619 u96 96) u107 107),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3517,(R (R Z6783 u28 28) u68 68),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z716 7),Z4624,(R Z7420 u111 111),(R u7 Z716 7)⟩,⟨Z1756,(R (R Z5353 u90 90) u100 100),Z1756,Z1756⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z5700 u100 100),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3672,Z6888,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3874,Z7039,(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4821 u93 93),(R Z7691 u28 28),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u7 Z1992 7),(R Z5449 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),Z5822,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4276 u90 90),(R Z7164 u111 111),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),(R (R Z5203 u86 86) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R Z5543 u93 93),Z2207,Z2207⟩,⟨Z3355,(R Z6715 u68 68),Z3355,Z3355⟩⟩,⟨⟨Z522,(R Z4470 u100 100),Z7286,Z522⟩,⟨Z1598,(R Z5286 u86 86),Z1598,Z1598⟩,⟨(R u121 Z2548 121),(R Z5641 u96 96),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3564,(R Z6807 u68 68),Z3564,Z3564⟩⟩,⟨⟨Z775,Z4666,Z7461,Z775⟩,⟨Z1787,(R Z5370 u90 90),Z1787,Z1787⟩,⟨(R (R Z2770 u118 118) u125 125),Z5736,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3716,(R Z6907 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z159,(R Z3927 u100 100),(R Z7072 u28 28),Z159⟩,⟨(R Z1072 u86 86),(R Z4847 u100 100),(R Z7735 u28 28),(R Z1072 u86 86)⟩,⟨Z2044,(R Z5473 u107 107),Z2044,Z2044⟩,⟨(R u57 Z3034 57),Z5848,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z387,(R Z4307 u90 90),(R Z7199 u111 111),Z387⟩,⟨Z1361,(R (R Z5230 u86 86) u93 93),Z1361,Z1361⟩,⟨Z2295,(R Z5567 u93 93),Z2295,Z2295⟩,⟨Z3413,(R Z6736 u68 68),Z3413,Z3413⟩⟩,⟨⟨Z578,Z4526,(R Z7343 u28 28),Z578⟩,⟨(R u1 Z1672 1),(R Z5306 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2632,(R Z5665 u100 100),Z2632,Z2632⟩,⟨Z3609,(R Z6831 u68 68),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z814 1),Z4719,Z7513,(R u1 Z814 1)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5386 u90 90) u107 107),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨Z2850,Z5763,Z2850,Z2850⟩,⟨Z3762,(R Z6936 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,Z6975,(R u1 Z16 1)⟩,⟨Z873,(R Z4789 u90 90),(R Z7589 u28 28),Z873⟩,⟨Z1920,(R Z5407 u90 90),Z1920,Z1920⟩,⟨Z2877,Z5787,Z2877,Z2877⟩⟩,⟨⟨(R Z296 u86 86),Z4030,Z7107,(R Z296 u86 86)⟩,⟨(R u7 Z1146 7),Z4877,(R Z7800 u111 111),(R u7 Z1146 7)⟩,⟨(R Z2082 u100 100),Z5496,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R Z3234 u61 61) u64 64),Z5869,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z443,(R (R Z4387 u93 93) u107 107),Z7233,Z443⟩,⟨Z1391,(R (R Z5254 u86 86) u100 100),Z1391,Z1391⟩,⟨Z2412,(R (R Z5595 u96 96) u100 100),Z2412,Z2412⟩,⟨Z3472,(R (R Z6761 u68 68) u111 111),Z3472,Z3472⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R Z4594 u107 107),Z7398,(R u94 (R u78 Z684 78) 94)⟩,⟨Z1724,(R (R Z5337 u90 90) u93 93),Z1724,Z1724⟩,⟨Z2657,(R Z5687 u100 100),Z2657,Z2657⟩,⟨Z3651,(R Z6858 u68 68),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3850,Z7002,(R u65 Z34 65)⟩,⟨(R Z942 u20 20),Z4808,Z7622,(R Z942 u20 20)⟩,⟨Z1963,(R Z5426 u93 93),Z1963,Z1963⟩,⟨(R u57 Z2939 57),(R Z5806 u107 107),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4227 u86 86),(R Z7136 u28 28),(R u71 Z324 71)⟩,⟨Z1196,Z4899,Z1196,Z1196⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5515 u93 93) u96 96),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3326,Z6469,Z3326,Z3326⟩⟩,⟨⟨Z497,(R (R Z4434 u96 96) u107 107),(R Z7262 u111 111),Z497⟩,⟨Z1556,(R Z5272 u86 86),Z1556,Z1556⟩,⟨(R u57 Z2509 57),(R Z5626 u96 96),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,(R Z6787 u68 68),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),Z4644,(R Z7434 u28 28),(R u7 Z723 7)⟩,⟨(R Z1760 u100 100),(R (R Z5357 u90 90) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2735,(R Z5704 u100 100),Z2735,Z2735⟩,⟨Z3689,Z6892,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3878,(R Z7043 u28 28),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z4826 u96 96) u100 100),Z7698,(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u7 Z1997 7),(R Z5455 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z5827,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4286 u90 90),Z7180,(R u7 Z340 7)⟩,⟨(R u121 Z1276 121),(R (R Z5207 u86 86) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2212 u44 44),(R Z5550 u93 93),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3373,(R Z6719 u68 68),Z3373,Z3373⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4478 u100 100) u107 107),Z7313,(R Z543 u107 107)⟩,⟨(R (R Z1603 u93 93) u96 96),(R Z5291 u86 86),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2560,(R Z5646 u96 96),Z2560,Z2560⟩,⟨Z3572,(R Z6811 u68 68),Z3572,Z3572⟩⟩,⟨⟨(R Z780 u14 14),Z4674,Z7468,(R Z780 u14 14)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5374 u90 90),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2827,Z5742,Z2827,Z2827⟩,⟨Z3733,Z6912,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3955,(R Z7079 u111 111),(R Z166 u20 20)⟩,⟨Z1077,Z4853,(R Z7741 u28 28),Z1077⟩,⟨Z2052,(R Z5477 u107 107),Z2052,Z2052⟩,⟨(R u121 Z3048 121),Z5852,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4319 u96 96),(R Z7205 u28 28),(R u1 Z396 1)⟩,⟨(R Z1365 u28 28),(R (R (R Z5235 u86 86) u96 96) u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5575 u93 93),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3424,(R Z6741 u68 68),Z3424,Z3424⟩⟩,⟨⟨(R u108 Z588 108),Z4542,Z7352,(R u108 Z588 108)⟩,⟨(R u65 Z1692 65),(R Z5311 u86 86),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2636 u52 52),(R Z5669 u100 100),(R Z2636 u52 52),(R Z2636 u52 52)⟩,⟨Z3613,(R (R Z6836 u68 68) u111 111),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z823 1),Z4727,(R Z7526 u28 28),(R u1 Z823 1)⟩,⟨Z1876,(R Z5390 u90 90),Z1876,Z1876⟩,⟨Z2854,Z5768,Z2854,Z2854⟩,⟨Z3776,Z6941,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3827,(R Z6982 u28 28),(R u65 Z20 65)⟩,⟨(R Z885 u20 20),(R Z4793 u90 90),(R (R Z7594 u28 28) u111 111),(R Z885 u20 20)⟩,⟨Z1924,(R Z5411 u90 90),Z1924,Z1924⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5791 u107 107),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),Z4046,(R Z7118 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),Z4882,(R Z7824 u111 111),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z5500,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6001 u68 68),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z460,(R Z4403 u93 93),Z7242,Z460⟩,⟨Z1430,(R Z5258 u86 86),Z1430,Z1430⟩,⟨Z2423,(R Z5606 u96 96),Z2423,Z2423⟩,⟨Z3491,(R (R Z6769 u28 28) u68 68),Z3491,Z3491⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),(R Z4602 u107 107),Z7404,(R u94 (R u78 Z692 78) 94)⟩,⟨Z1729,(R (R (R Z5343 u90 90) u96 96) u107 107),Z1729,Z1729⟩,⟨(R u116 Z2693 116),(R Z5692 u100 100),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3656,(R (R Z6866 u68 68) u111 111),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3860,Z7008,(R u1 Z38 1)⟩,⟨(R u84 Z948 84),Z4812,(R Z7645 u28 28),(R u84 Z948 84)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5434 u96 96) u107 107),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2946 57),(R Z5813 u107 107),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4248 u86 86),(R Z7149 u111 111),(R u71 Z328 71)⟩,⟨(R Z1203 u20 20),Z4903,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 Z2166 108),(R (R Z5522 u93 93) u100 100),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3333,(R Z6549 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z509,(R Z4442 u96 96),Z7271,Z509⟩,⟨Z1560,(R (R Z5277 u86 86) u107 107),Z1560,Z1560⟩,⟨(R u57 Z2521 57),(R Z5631 u96 96),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3531,(R Z6794 u68 68),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z739 71),Z4650,(R Z7441 u111 111),(R u71 Z739 71)⟩,⟨(R Z1764 u100 100),(R (R Z5361 u90 90) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2744 u54 54) u61 61),Z5711,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3694,Z6896,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3882,Z7048,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1025,(R Z4835 u96 96),(R Z7709 u111 111),Z1025⟩,⟨(R u71 Z2016 71),(R Z5464 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),Z5835,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4295 u90 90),Z7188,(R u7 Z344 7)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5218 u86 86),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u108 Z2281 108),(R (R Z5557 u93 93) u107 107),(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3380,(R Z6724 u68 68),Z3380,Z3380⟩⟩,⟨⟨Z547,(R Z4494 u100 100),Z7323,Z547⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5297 u86 86),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2585 u54 54),(R Z5653 u100 100),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3579,(R Z6818 u68 68),Z3579,Z3579⟩⟩,⟨⟨(R u78 Z785 78),Z4686,Z7474,(R u78 Z785 78)⟩,⟨(R Z1817 u107 107),(R Z5378 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2833,Z5752,Z2833,Z2833⟩,⟨Z3752,(R Z6922 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3986 u90 90),Z7084,(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z4858,(R Z7747 u28 28),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2058,Z5481,Z2058,Z2058⟩,⟨Z3071,Z5856,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z404 1),Z4353,(R Z7212 u111 111),(R u1 Z404 1)⟩,⟨Z1373,(R (R Z5240 u86 86) u96 96),Z1373,Z1373⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z5582 u93 93),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨Z3430,(R Z6747 u68 68),Z3430,Z3430⟩⟩,⟨⟨Z615,Z4561,(R Z7356 u28 28),Z615⟩,⟨(R u65 Z1700 65),(R Z5322 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2642 116),(R (R Z5673 u100 100) u107 107),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3617,(R (R Z6841 u28 28) u68 68),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z840 65),(R Z4773 u86 86),Z7541,(R u65 Z840 65)⟩,⟨Z1894,(R Z5395 u90 90),Z1894,Z1894⟩,⟨Z2860,Z5775,Z2860,Z2860⟩,⟨Z3783,Z6950,Z3783,Z3783⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3801,Z6963,(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z4778 u86 86),(R Z7568 u28 28),(R u65 Z851 65)⟩,⟨Z1902,(R Z5400 u90 90),Z1902,Z1902⟩,⟨Z2868,Z5780,Z2868,Z2868⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4006,Z7096,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1132 7),(R Z4868 u107 107),(R Z7754 u28 28),(R u7 Z1132 7)⟩,⟨Z2072,Z5486,Z2072,Z2072⟩,⟨(R u116 (R u108 Z3105 108) 116),Z5861,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4364,Z7222,(R u65 Z424 65)⟩,⟨Z1381,(R (R Z5247 u86 86) u100 100),Z1381,Z1381⟩,⟨Z2402,(R (R Z5588 u96 96) u100 100),Z2402,Z2402⟩,⟨Z3445,(R Z6752 u68 68),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z629 78),Z4570,(R Z7367 u111 111),(R u78 Z629 78)⟩,⟨Z1712,(R (R (R Z5328 u90 90) u93 93) u100 100),Z1712,Z1712⟩,⟨(R u116 Z2647 116),(R (R Z5679 u100 100) u107 107),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3635,(R Z6848 u68 68),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3832,(R Z6992 u28 28),(R u65 Z26 65)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4798 u90 90),Z7607,(R (R Z915 u86 86) u90 90)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5416 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u116 Z2911 116),(R Z5797 u107 107),(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4211 u86 86),Z7127,(R u7 Z316 7)⟩,⟨(R u71 Z1171 71),Z4889,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2119 121),Z5505,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,Z6149,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z473 78),(R Z4415 u93 93),(R Z7250 u28 28),(R u78 Z473 78)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5263 u86 86),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2463,(R Z5615 u96 96),Z2463,Z2463⟩,⟨Z3503,(R Z6779 u68 68),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z710 7),(R Z4614 u107 107),Z7415,(R u7 Z710 7)⟩,⟨Z1744,(R (R Z5350 u90 90) u96 96),Z1744,Z1744⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z5697 u100 100),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3666,Z6885,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R Z7028 u111 111),(R u1 Z43 1)⟩,⟨(R u84 Z998 84),(R Z4818 u93 93),Z7668,(R u84 Z998 84)⟩,⟨(R u7 Z1986 7),(R Z5439 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),Z5818,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4267 u90 90) u100 100),Z7157,(R u71 Z333 71)⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z5200 u86 86) u90 90),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2202,(R (R Z5529 u93 93) u100 100),Z2202,Z2202⟩,⟨Z3351,Z6633,Z3351,Z3351⟩⟩,⟨⟨Z518,(R Z4461 u96 96),Z7278,Z518⟩,⟨Z1578,(R (R Z5283 u86 86) u107 107),Z1578,Z1578⟩,⟨(R u121 Z2541 121),(R Z5638 u96 96),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3548,(R Z6801 u68 68),Z3548,Z3548⟩⟩,⟨⟨Z758,Z4659,(R (R Z7450 u28 28) u111 111),Z758⟩,⟨Z1771,(R Z5367 u90 90),Z1771,Z1771⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z5723 u107 107),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3712,Z6904,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3895,Z7069,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1046,(R Z4842 u100 100),(R Z7724 u111 111),Z1046⟩,⟨Z2036,Z5470,Z2036,Z2036⟩,⟨(R u57 Z3031 57),Z5842,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4302 u90 90),Z7194,(R u71 Z369 71)⟩,⟨Z1341,(R (R Z5225 u86 86) u93 93),Z1341,Z1341⟩,⟨(R u108 (R (R Z2292 u100 100) u107 107) 108),(R Z5564 u93 93),(R u108 (R (R Z2292 u100 100) u107 107) 108),(R u108 (R (R Z2292 u100 100) u107 107) 108)⟩,⟨Z3388,(R Z6733 u68 68),Z3388,Z3388⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4511 u100 100),Z7338,(R (R Z572 u28 28) u44 44)⟩,⟨Z1659,(R Z5303 u86 86),Z1659,Z1659⟩,⟨Z2613,(R Z5661 u100 100),Z2613,Z2613⟩,⟨Z3596,(R (R Z6826 u68 68) u111 111),Z3596,Z3596⟩⟩,⟨⟨Z802,Z4702,Z7504,Z802⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5383 u90 90) u107 107),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2843,(R Z5759 u107 107),Z2843,Z2843⟩,⟨Z3758,Z6932,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3809,Z6970,(R u1 Z13 1)⟩,⟨Z859,(R Z4783 u86 86),Z7581,Z859⟩,⟨Z1911,(R Z5404 u90 90),Z1911,Z1911⟩,⟨Z2874,Z5784,Z2874,Z2874⟩⟩,⟨⟨Z270,Z4026,Z7101,Z270⟩,⟨(R u7 Z1141 7),(R Z4874 u107 107),(R (R Z7767 u28 28) u111 111),(R u7 Z1141 7)⟩,⟨(R Z2079 u100 100),Z5492,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3231,Z5866,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4375 u93 93) u100 100),(R Z7228 u28 28),(R u65 Z431 65)⟩,⟨Z1388,(R (R Z5251 u86 86) u100 100),Z1388,Z1388⟩,⟨Z2407,(R (R Z5592 u96 96) u100 100),Z2407,Z2407⟩,⟨Z3469,(R Z6757 u68 68),Z3469,Z3469⟩⟩,⟨⟨(R u78 Z680 78),Z4584,(R Z7389 u111 111),(R u78 Z680 78)⟩,⟨Z1717,(R (R Z5334 u90 90) u93 93),Z1717,Z1717⟩,⟨Z2652,(R Z5684 u100 100),Z2652,Z2652⟩,⟨Z3645,(R (R Z6853 u68 68) u111 111),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3839,(R Z6996 u28 28),(R u65 Z31 65)⟩,⟨Z935,(R Z4804 u107 107),Z7613,Z935⟩,⟨Z1951,(R (R Z5422 u93 93) u107 107),Z1951,Z1951⟩,⟨(R u57 Z2933 57),(R Z5802 u107 107),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4219 u86 86) u107 107),(R Z7131 u28 28),(R u71 Z320 71)⟩,⟨Z1182,Z4893,Z1182,Z1182⟩,⟨Z2136,(R (R Z5511 u93 93) u96 96),Z2136,Z2136⟩,⟨Z3323,Z6245,Z3323,Z3323⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4422 u96 96) u100 100),(R Z7256 u28 28),(R Z490 u90 90)⟩,⟨Z1553,(R Z5269 u86 86),Z1553,Z1553⟩,⟨(R u108 Z2498 108),(R (R Z5623 u96 96) u107 107),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3519,(R Z6784 u68 68),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z719 7),Z4630,(R Z7424 u28 28),(R u7 Z719 7)⟩,⟨Z1757,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1757,Z1757⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z5701 u100 100),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3674,Z6889,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,Z7040,(R u65 Z67 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4823 u93 93),(R Z7692 u28 28),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u7 Z1993 7),(R Z5450 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z5823,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4278 u90 90) u107 107),Z7176,(R u7 Z337 7)⟩,⟨(R u57 Z1244 57),(R (R Z5204 u86 86) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2208,(R Z5544 u93 93),Z2208,Z2208⟩,⟨Z3357,(R Z6716 u68 68),Z3357,Z3357⟩⟩,⟨⟨Z525,(R Z4471 u100 100),Z7295,Z525⟩,⟨(R (R Z1600 u93 93) u96 96),(R Z5287 u86 86),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u121 Z2550 121),(R Z5642 u96 96),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3566,(R (R Z6808 u28 28) u68 68),Z3566,Z3566⟩⟩,⟨⟨Z777,Z4669,Z7463,Z777⟩,⟨Z1788,(R Z5371 u90 90),Z1788,Z1788⟩,⟨(R Z2771 u125 125),Z5738,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3718,Z6908,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3931,Z7074,(R Z162 u20 20)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z4848 u100 100),(R Z7736 u28 28),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2047,(R Z5474 u107 107),Z2047,Z2047⟩,⟨Z3043,Z5849,Z3043,Z3043⟩⟩,⟨⟨(R u1 Z389 1),(R Z4308 u90 90),Z7202,(R u1 Z389 1)⟩,⟨(R Z1362 u28 28),(R (R Z5232 u86 86) u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2306,(R Z5570 u93 93),Z2306,Z2306⟩,⟨Z3415,(R Z6737 u68 68),Z3415,Z3415⟩⟩,⟨⟨(R u108 Z579 108),Z4528,Z7346,(R u108 Z579 108)⟩,⟨(R u1 Z1674 1),(R Z5308 u86 86),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2633,(R Z5666 u100 100),Z2633,Z2633⟩,⟨Z3610,(R Z6832 u68 68),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z817 1),Z4721,Z7515,(R u1 Z817 1)⟩,⟨Z1871,(R (R Z5387 u90 90) u107 107),Z1871,Z1871⟩,⟨Z2851,Z5765,Z2851,Z2851⟩,⟨Z3763,Z6938,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,Z6976,(R u1 Z17 1)⟩,⟨Z881,(R (R Z4790 u90 90) u107 107),(R Z7590 u28 28),Z881⟩,⟨Z1921,(R Z5408 u90 90),Z1921,Z1921⟩,⟨Z2878,Z5788,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z302 7),Z4038,(R Z7108 u28 28),(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),Z4878,Z7802,(R u7 Z1148 7)⟩,⟨Z2083,Z5497,Z2083,Z2083⟩,⟨(R (R Z3235 u61 61) u64 64),Z5871,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z450,(R Z4391 u93 93),(R Z7238 u28 28),Z450⟩,⟨Z1392,(R (R Z5255 u86 86) u100 100),Z1392,Z1392⟩,⟨Z2413,(R (R Z5596 u96 96) u100 100),Z2413,Z2413⟩,⟨Z3475,(R Z6763 u68 68),Z3475,Z3475⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R Z4595 u107 107),Z7400,(R u94 (R u78 Z686 78) 94)⟩,⟨Z1725,(R (R Z5338 u90 90) u93 93),Z1725,Z1725⟩,⟨Z2658,(R Z5688 u100 100),Z2658,Z2658⟩,⟨Z3652,(R (R Z6860 u68 68) u111 111),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z35,Z3854,Z7003,Z35⟩,⟨Z943,Z4809,(R Z7624 u111 111),Z943⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5428 u93 93),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R u57 Z2940 57),(R Z5809 u107 107),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4238 u86 86),Z7145,(R u71 Z325 71)⟩,⟨Z1197,Z4900,Z1197,Z1197⟩,⟨(R Z2161 u46 46),(R (R Z5516 u93 93) u96 96),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3327,Z6473,Z3327,Z3327⟩⟩,⟨⟨Z499,(R (R Z4435 u96 96) u107 107),Z7265,Z499⟩,⟨Z1557,(R Z5274 u86 86),Z1557,Z1557⟩,⟨(R u57 Z2512 57),(R Z5627 u96 96),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3527,(R Z6788 u68 68),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z725 7),Z4647,Z7436,(R u7 Z725 7)⟩,⟨(R Z1761 u100 100),(R (R Z5358 u90 90) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z5705 u100 100),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3690,Z6893,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3879,Z7045,(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z4831 u96 96),Z7705,(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u71 Z2007 71),Z5458,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z5831,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4288 u90 90),Z7181,(R u7 Z341 7)⟩,⟨(R u121 Z1277 121),(R (R Z5208 u86 86) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2213 u44 44),(R (R Z5551 u93 93) u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3375,(R Z6720 u68 68),Z3375,Z3375⟩⟩,⟨⟨(R Z544 u107 107),(R (R Z4479 u100 100) u107 107),Z7320,(R Z544 u107 107)⟩,⟨(R Z1604 u96 96),(R Z5292 u86 86),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨Z2570,(R Z5648 u96 96),Z2570,Z2570⟩,⟨Z3574,(R Z6812 u68 68),Z3574,Z3574⟩⟩,⟨⟨(R Z782 u14 14),Z4676,Z7469,(R Z782 u14 14)⟩,⟨(R Z1814 u100 100),(R Z5375 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2830,Z5746,Z2830,Z2830⟩,⟨Z3735,Z6916,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z194,Z3963,Z7081,Z194⟩,⟨Z1079,Z4854,(R Z7742 u28 28),Z1079⟩,⟨Z2053,(R Z5478 u107 107),Z2053,Z2053⟩,⟨(R u121 Z3055 121),Z5853,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4322 u100 100),Z7207,(R u1 Z398 1)⟩,⟨(R Z1366 u28 28),(R (R Z5237 u86 86) u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5576 u93 93),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3425,(R Z6742 u68 68),Z3425,Z3425⟩⟩,⟨⟨(R u108 Z591 108),Z4544,(R Z7353 u28 28),(R u108 Z591 108)⟩,⟨(R u65 Z1694 65),(R Z5312 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2637 u52 52),(R Z5670 u100 100),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3614,(R Z6838 u68 68),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z825 1),Z4730,(R (R Z7528 u28 28) u111 111),(R u1 Z825 1)⟩,⟨Z1879,(R Z5391 u90 90),Z1879,Z1879⟩,⟨Z2855,Z5771,Z2855,Z2855⟩,⟨Z3778,(R Z6943 u111 111),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3828,Z6983,(R u65 Z21 65)⟩,⟨(R Z887 u20 20),(R Z4794 u90 90),(R Z7596 u28 28),(R Z887 u20 20)⟩,⟨Z1925,(R Z5412 u90 90),Z1925,Z1925⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z5793 u107 107),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4191 u86 86) u90 90),Z7120,(R u7 Z308 7)⟩,⟨(R u71 Z1163 71),Z4883,Z7826,(R u71 Z1163 71)⟩,⟨(R u57 Z2097 57),Z5501,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R Z6009 u68 68),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4407 u93 93),Z7243,(R Z461 u14 14)⟩,⟨(R u84 Z1440 84),(R (R Z5259 u86 86) u107 107),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2425,(R Z5610 u96 96),Z2425,Z2425⟩,⟨Z3495,(R Z6771 u68 68),Z3495,Z3495⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R Z4607 u107 107),Z7406,(R u94 (R u78 Z695 78) 94)⟩,⟨Z1734,(R (R Z5346 u90 90) u96 96),Z1734,Z1734⟩,⟨(R u116 Z2694 116),(R Z5693 u100 100),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3658,(R Z6869 u68 68),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3861,Z7009,(R u1 Z39 1)⟩,⟨(R u84 Z950 84),(R (R Z4813 u93 93) u96 96),(R Z7647 u28 28),(R u84 Z950 84)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z5435 u96 96),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨(R u57 Z2947 57),(R Z5814 u107 107),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4251 u86 86),Z7151,(R u71 Z329 71)⟩,⟨(R Z1205 u20 20),(R (R (R Z5195 u86 86) u90 90) u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2171,(R (R (R Z5523 u93 93) u100 100) u107 107),Z2171,Z2171⟩,⟨Z3335,(R (R Z6557 u28 28) u111 111),Z3335,Z3335⟩⟩,⟨⟨Z512,(R Z4443 u96 96),Z7272,Z512⟩,⟨Z1562,(R (R Z5278 u86 86) u107 107),Z1562,Z1562⟩,⟨(R u57 Z2522 57),(R Z5632 u96 96),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3534,(R Z6795 u68 68),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z742 71),Z4651,(R Z7444 u28 28),(R u71 Z742 71)⟩,⟨Z1765,(R (R Z5362 u90 90) u100 100),Z1765,Z1765⟩,⟨Z2757,Z5712,Z2757,Z2757⟩,⟨Z3696,(R Z6898 u111 111),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3883,(R Z7050 u111 111),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1028,(R Z4836 u96 96),Z7711,Z1028⟩,⟨(R u71 Z2019 71),Z5465,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),Z5836,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4297 u90 90),Z7189,(R u71 Z362 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5220 u86 86),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u108 Z2284 108),(R (R Z5558 u93 93) u107 107),(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z3382,(R Z6725 u68 68),Z3382,Z3382⟩⟩,⟨⟨Z548,(R Z4502 u100 100),Z7327,Z548⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5298 u86 86),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2586 u52 52) u54 54),(R (R Z5654 u100 100) u107 107),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3589,(R (R Z6819 u28 28) u68 68),Z3589,Z3589⟩⟩,⟨⟨(R u78 Z788 78),Z4688,(R Z7480 u111 111),(R u78 Z788 78)⟩,⟨Z1819,(R Z5379 u90 90),Z1819,Z1819⟩,⟨Z2834,(R Z5754 u107 107),Z2834,Z2834⟩,⟨Z3753,Z6925,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3995 u93 93),(R Z7085 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4862,(R Z7748 u28 28),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2059,Z5482,Z2059,Z2059⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z5857,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4355,Z7216,(R u65 Z415 65)⟩,⟨Z1374,(R (R Z5241 u86 86) u96 96),Z1374,Z1374⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z5584 u93 93),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨Z3437,(R Z6748 u68 68),Z3437,Z3437⟩⟩,⟨⟨(R Z620 u14 14),Z4563,(R Z7357 u28 28),(R Z620 u14 14)⟩,⟨(R u65 Z1701 65),(R Z5323 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2643 116),(R (R Z5674 u100 100) u107 107),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3618,(R (R Z6842 u28 28) u68 68),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z843 65),(R Z4774 u86 86),Z7547,(R u65 Z843 65)⟩,⟨Z1895,(R Z5396 u90 90),Z1895,Z1895⟩,⟨Z2862,Z5776,Z2862,Z2862⟩,⟨Z3784,Z6959,Z3784,Z3784⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3803,Z6964,(R u1 Z7 1)⟩,⟨(R u65 Z853 65),(R Z4779 u86 86),Z7577,(R u65 Z853 65)⟩,⟨Z1903,(R Z5401 u90 90),Z1903,Z1903⟩,⟨Z2869,Z5781,Z2869,Z2869⟩⟩,⟨⟨Z247,(R Z4014 u107 107),(R Z7097 u28 28),Z247⟩,⟨(R u7 Z1135 7),(R Z4869 u107 107),(R (R Z7756 u28 28) u111 111),(R u7 Z1135 7)⟩,⟨Z2076,Z5487,Z2076,Z2076⟩,⟨(R u116 (R u108 Z3117 108) 116),Z5862,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4367,(R Z7224 u111 111),(R u65 Z427 65)⟩,⟨Z1384,(R (R Z5248 u86 86) u100 100),Z1384,Z1384⟩,⟨Z2403,(R (R (R Z5589 u96 96) u100 100) u107 107),Z2403,Z2403⟩,⟨Z3446,(R Z6753 u68 68),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z632 78),Z4578,Z7369,(R u78 Z632 78)⟩,⟨Z1713,(R (R Z5329 u90 90) u93 93),Z1713,Z1713⟩,⟨(R u116 Z2648 116),(R Z5680 u100 100),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3641,(R Z6849 u68 68),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3833,(R Z6993 u28 28),(R u65 Z27 65)⟩,⟨Z917,(R Z4799 u93 93),(R Z7609 u111 111),Z917⟩,⟨(R Z1947 u54 54),(R Z5417 u90 90),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2914,(R Z5799 u107 107),Z2914,Z2914⟩⟩,⟨⟨(R u7 Z317 7),(R Z4215 u86 86),(R Z7128 u28 28),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),Z4890,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2126 121),Z5506,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,(R Z6193 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z477 78),(R Z4416 u93 93),(R Z7251 u28 28),(R u78 Z477 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5265 u86 86),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z5616 u96 96),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3505,(R Z6780 u68 68),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z713 7),(R Z4615 u107 107),Z7416,(R u7 Z713 7)⟩,⟨Z1746,(R (R Z5351 u90 90) u96 96),Z1746,Z1746⟩,⟨(R u116 Z2703 116),(R Z5698 u100 100),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3668,Z6886,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R Z7035 u111 111),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4819 u93 93),(R Z7689 u28 28),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u7 Z1987 7),(R Z5441 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),Z5820,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z334,(R Z4271 u90 90),Z7158,Z334⟩,⟨Z1235,(R (R Z5201 u86 86) u90 90),Z1235,Z1235⟩,⟨Z2204,(R (R Z5530 u93 93) u100 100),Z2204,Z2204⟩,⟨Z3352,(R Z6713 u68 68),Z3352,Z3352⟩⟩,⟨⟨Z519,(R Z4464 u96 96),Z7282,Z519⟩,⟨Z1579,(R (R Z5284 u86 86) u107 107),Z1579,Z1579⟩,⟨(R u121 Z2542 121),(R Z5639 u96 96),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3550,(R (R Z6803 u68 68) u111 111),Z3550,Z3550⟩⟩,⟨⟨Z764,Z4662,(R Z7452 u28 28),Z764⟩,⟨Z1773,(R Z5368 u90 90),Z1773,Z1773⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z5724 u107 107),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3713,Z6905,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3907 u86 86),Z7070,(R u71 (R u65 Z127 65) 71)⟩,⟨Z1049,(R Z4843 u100 100),(R Z7733 u28 28),Z1049⟩,⟨Z2041,Z5471,Z2041,Z2041⟩,⟨(R u57 Z3032 57),Z5844,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4303 u90 90),Z7195,(R u71 Z370 71)⟩,⟨Z1355,(R (R Z5227 u86 86) u93 93),Z1355,Z1355⟩,⟨(R u108 (R (R Z2293 u100 100) u107 107) 108),(R Z5565 u93 93),(R u108 (R (R Z2293 u100 100) u107 107) 108),(R u108 (R (R Z2293 u100 100) u107 107) 108)⟩,⟨Z3390,(R Z6734 u68 68),Z3390,Z3390⟩⟩,⟨⟨Z573,Z4514,(R Z7340 u111 111),Z573⟩,⟨(R u1 Z1663 1),(R Z5304 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2626,(R Z5662 u100 100),Z2626,Z2626⟩,⟨Z3606,(R (R Z6829 u28 28) u68 68),Z3606,Z3606⟩⟩,⟨⟨(R Z809 u96 96),Z4711,Z7505,(R Z809 u96 96)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5384 u90 90) u107 107),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2848,(R Z5760 u107 107),Z2848,Z2848⟩,⟨Z3759,Z6933,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3818,(R Z6972 u28 28),(R u1 Z14 1)⟩,⟨Z864,(R (R Z4787 u90 90) u100 100),Z7587,Z864⟩,⟨Z1914,(R Z5405 u90 90),Z1914,Z1914⟩,⟨Z2875,Z5785,Z2875,Z2875⟩⟩,⟨⟨(R u78 Z288 78),Z4027,Z7102,(R u78 Z288 78)⟩,⟨(R u7 Z1143 7),(R Z4875 u107 107),Z7777,(R u7 Z1143 7)⟩,⟨Z2080,Z5493,Z2080,Z2080⟩,⟨(R (R Z3232 u61 61) u64 64),Z5867,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z436,(R Z4379 u93 93),Z7230,Z436⟩,⟨Z1389,(R (R Z5252 u86 86) u100 100),Z1389,Z1389⟩,⟨Z2409,(R (R Z5593 u96 96) u100 100),Z2409,Z2409⟩,⟨Z3470,(R Z6758 u68 68),Z3470,Z3470⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),(R Z4590 u107 107),Z7391,(R u94 (R u78 Z681 78) 94)⟩,⟨Z1720,(R (R Z5335 u90 90) u93 93),Z1720,Z1720⟩,⟨Z2655,(R Z5685 u100 100),Z2655,Z2655⟩,⟨Z3647,(R Z6856 u68 68),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3840,(R (R Z6998 u28 28) u111 111),(R u65 Z32 65)⟩,⟨(R Z938 u20 20),Z4806,(R Z7615 u111 111),(R Z938 u20 20)⟩,⟨Z1954,(R Z5424 u93 93),Z1954,Z1954⟩,⟨(R u57 Z2935 57),(R Z5804 u107 107),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4223 u86 86),(R Z7132 u28 28),(R u71 Z321 71)⟩,⟨Z1184,Z4895,Z1184,Z1184⟩,⟨Z2145,(R (R (R Z5512 u93 93) u96 96) u107 107),Z2145,Z2145⟩,⟨Z3324,Z6373,Z3324,Z3324⟩⟩,⟨⟨Z493,(R (R Z4423 u96 96) u100 100),Z7258,Z493⟩,⟨Z1554,(R Z5270 u86 86),Z1554,Z1554⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R Z5624 u96 96) u107 107),(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,⟨Z3521,(R Z6785 u68 68),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z720 7),Z4640,Z7425,(R u7 Z720 7)⟩,⟨Z1758,(R (R Z5355 u90 90) u100 100),Z1758,Z1758⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z5702 u100 100),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,⟨Z3675,Z6890,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3876,Z7041,(R u65 Z68 65)⟩,⟨(R u84 Z1007 84),(R Z4824 u93 93),(R (R Z7694 u28 28) u111 111),(R u84 Z1007 84)⟩,⟨(R u7 Z1995 7),(R Z5452 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z5825,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4279 u90 90) u107 107),(R Z7178 u28 28),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R (R Z5205 u86 86) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2209,(R Z5545 u93 93),Z2209,Z2209⟩,⟨Z3359,(R Z6717 u68 68),Z3359,Z3359⟩⟩,⟨⟨Z540,(R Z4474 u100 100),Z7299,Z540⟩,⟨(R (R Z1601 u93 93) u96 96),(R Z5289 u86 86),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R u121 Z2551 121),(R Z5644 u96 96),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3568,(R Z6809 u68 68),Z3568,Z3568⟩⟩,⟨⟨Z778,Z4670,(R Z7465 u111 111),Z778⟩,⟨Z1790,(R Z5372 u90 90),Z1790,Z1790⟩,⟨Z2825,Z5740,Z2825,Z2825⟩,⟨Z3719,Z6909,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z163,(R Z3939 u107 107),Z7075,Z163⟩,⟨(R (R Z1074 u86 86) u93 93),Z4849,(R (R Z7738 u28 28) u111 111),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2048,(R Z5475 u107 107),Z2048,Z2048⟩,⟨(R u121 Z3045 121),Z5850,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4311 u90 90),Z7203,(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),(R (R Z5233 u86 86) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,(R Z5571 u93 93),Z2310,Z2310⟩,⟨Z3417,(R (R Z6738 u28 28) u68 68),Z3417,Z3417⟩⟩,⟨⟨(R u108 Z582 108),Z4530,Z7348,(R u108 Z582 108)⟩,⟨(R u1 Z1675 1),(R Z5309 u86 86),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2634 u52 52),(R Z5667 u100 100),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3611,(R Z6833 u68 68),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z819 1),Z4722,(R Z7523 u28 28),(R u1 Z819 1)⟩,⟨Z1873,(R (R Z5388 u90 90) u107 107),Z1873,Z1873⟩,⟨Z2852,Z5766,Z2852,Z2852⟩,⟨Z3765,Z6939,Z3765,Z3765⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3825,(R Z6979 u111 111),(R u1 Z18 1)⟩,⟨Z882,(R Z4791 u90 90),(R Z7591 u28 28),Z882⟩,⟨Z1922,(R Z5409 u90 90),Z1922,Z1922⟩,⟨Z2888,(R Z5789 u107 107),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z304 7),Z4039,Z7110,(R u7 Z304 7)⟩,⟨(R u7 Z1149 7),Z4880,(R Z7809 u111 111),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),Z5498,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3255,Z5872,Z3255,Z3255⟩⟩,⟨⟨Z454,(R Z4396 u93 93),Z7240,Z454⟩,⟨(R u84 Z1428 84),(R (R Z5256 u86 86) u100 100),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2418,(R (R Z5599 u96 96) u107 107),Z2418,Z2418⟩,⟨Z3488,(R Z6764 u68 68),Z3488,Z3488⟩⟩,⟨⟨(R u78 Z689 78),(R Z4600 u107 107),(R Z7401 u28 28),(R u78 Z689 78)⟩,⟨Z1726,(R (R (R Z5340 u90 90) u96 96) u100 100),Z1726,Z1726⟩,⟨Z2659,(R Z5690 u100 100),Z2659,Z2659⟩,⟨Z3653,(R Z6863 u68 68),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3858,Z7004,(R u1 Z36 1)⟩,⟨(R u84 Z945 84),Z4810,(R Z7633 u28 28),(R u84 Z945 84)⟩,⟨(R Z1973 u118 118),(R Z5429 u93 93),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2941 57),(R Z5810 u107 107),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4245 u86 86),Z7146,(R u71 Z326 71)⟩,⟨Z1198,Z4901,Z1198,Z1198⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R Z5518 u93 93) u96 96),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3328,(R Z6493 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z500,(R Z4439 u96 96),Z7267,Z500⟩,⟨Z1558,(R Z5275 u86 86),Z1558,Z1558⟩,⟨(R u57 Z2516 57),(R Z5629 u96 96),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3528,(R (R Z6790 u68 68) u111 111),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z733 71),Z4648,Z7437,(R u71 Z733 71)⟩,⟨(R Z1762 u100 100),(R (R Z5359 u90 90) u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z5706 u100 100),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3691,Z6894,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3880,Z7046,(R Z87 u68 68)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R Z4832 u96 96),Z7706,(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u71 Z2010 71),Z5460,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3018,Z5833,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z342 7),(R Z4291 u90 90),Z7183,(R u7 Z342 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5209 u86 86) u96 96),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2214 u44 44),(R (R Z5552 u93 93) u107 107),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3376,(R (R Z6721 u28 28) u68 68),Z3376,Z3376⟩⟩,⟨⟨(R Z545 u107 107),(R Z4486 u100 100),Z7321,(R Z545 u107 107)⟩,⟨(R Z1605 u93 93),(R Z5295 u86 86),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R (R Z2581 u52 52) u54 54),(R Z5650 u96 96),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3575,(R Z6813 u68 68),Z3575,Z3575⟩⟩,⟨⟨Z783,Z4681,(R Z7471 u111 111),Z783⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5376 u90 90),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2831,Z5748,Z2831,Z2831⟩,⟨Z3737,Z6919,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3982 u86 86),Z7082,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z4856,(R Z7743 u28 28),Z1082⟩,⟨Z2054,(R Z5479 u107 107),Z2054,Z2054⟩,⟨(R u121 Z3057 121),Z5854,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4342,Z7208,(R u1 Z401 1)⟩,⟨Z1368,(R (R (R Z5238 u86 86) u96 96) u107 107),Z1368,Z1368⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5579 u93 93),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3427,(R Z6743 u68 68),Z3427,Z3427⟩⟩,⟨⟨(R Z593 u68 68),Z4545,(R Z7354 u28 28),(R Z593 u68 68)⟩,⟨(R u65 Z1695 65),(R (R Z5314 u90 90) u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2638 u52 52),(R Z5671 u100 100),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3615,(R (R Z6839 u28 28) u68 68),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z827 1),(R Z4769 u86 86),Z7532,(R u1 Z827 1)⟩,⟨Z1885,(R Z5392 u90 90),Z1885,Z1885⟩,⟨Z2856,Z5772,Z2856,Z2856⟩,⟨Z3780,Z6946,Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3829,Z6985,(R u65 Z22 65)⟩,⟨(R Z888 u20 20),(R Z4795 u90 90),Z7598,(R Z888 u20 20)⟩,⟨Z1928,(R Z5413 u90 90),Z1928,Z1928⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z5794 u107 107),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4199 u86 86) u93 93),Z7121,(R u7 Z310 7)⟩,⟨(R u71 Z1165 71),Z4884,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2100 57),Z5502,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z6029,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4411 u93 93),Z7247,(R Z462 u14 14)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5260 u86 86),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨Z2426,(R Z5611 u96 96),Z2426,Z2426⟩,⟨Z3498,(R Z6773 u68 68),Z3498,Z3498⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4610 u107 107),Z7411,(R (R u78 Z700 78) u110 110)⟩,⟨Z1735,(R (R Z5347 u90 90) u96 96),Z1735,Z1735⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z5694 u100 100),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3661,(R Z6873 u68 68),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3862,Z7015,(R u1 Z40 1)⟩,⟨(R u84 Z952 84),(R (R Z4814 u93 93) u100 100),(R (R Z7649 u28 28) u111 111),(R u84 Z952 84)⟩,⟨Z1977,(R Z5436 u96 96),Z1977,Z1977⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z5815 u107 107),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4259 u90 90) u93 93),Z7152,(R u71 Z330 71)⟩,⟨(R Z1207 u20 20),(R (R (R Z5196 u86 86) u90 90) u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u108 Z2177 108),(R (R Z5525 u93 93) u100 100),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3337,Z6577,Z3337,Z3337⟩⟩,⟨⟨Z514,(R Z4455 u96 96),Z7273,Z514⟩,⟨Z1563,(R (R Z5279 u86 86) u107 107),Z1563,Z1563⟩,⟨Z2530,(R Z5633 u96 96),Z2530,Z2530⟩,⟨Z3545,(R (R Z6796 u28 28) u68 68),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z745 71),Z4653,(R Z7445 u28 28),(R u71 Z745 71)⟩,⟨Z1767,(R Z5363 u90 90),Z1767,Z1767⟩,⟨Z2758,Z5715,Z2758,Z2758⟩,⟨Z3707,Z6900,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3884,Z7052,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1032,(R Z4837 u96 96),Z7712,Z1032⟩,⟨(R u71 Z2022 71),Z5467,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),Z5837,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4298 u90 90),Z7191,(R u71 Z363 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5221 u86 86),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u108 Z2287 108),(R Z5559 u93 93),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3384,(R Z6726 u68 68),Z3384,Z3384⟩⟩,⟨⟨Z551,(R Z4506 u100 100),(R Z7329 u111 111),Z551⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5300 u86 86),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u116 Z2589 116),(R Z5657 u100 100),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3591,(R Z6821 u68 68),Z3591,Z3591⟩⟩,⟨⟨Z791,Z4691,(R Z7491 u28 28),Z791⟩,⟨Z1822,(R Z5380 u90 90),Z1822,Z1822⟩,⟨Z2836,(R Z5755 u107 107),Z2836,Z2836⟩,⟨Z3754,Z6926,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z3998 u96 96),Z7088,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4863,(R Z7749 u28 28),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2064,Z5483,Z2064,Z2064⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z5858,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4358,(R Z7217 u28 28),(R u65 Z418 65)⟩,⟨Z1375,(R (R Z5242 u86 86) u96 96),Z1375,Z1375⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z5585 u93 93),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨Z3439,(R Z6749 u68 68),Z3439,Z3439⟩⟩,⟨⟨(R Z621 u14 14),Z4566,(R (R Z7359 u28 28) u111 111),(R Z621 u14 14)⟩,⟨(R u65 Z1703 65),(R Z5324 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2644 116),(R (R Z5675 u100 100) u107 107),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3619,(R (R Z6843 u28 28) u68 68),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4775 u86 86) u107 107),(R Z7549 u111 111),(R u65 Z845 65)⟩,⟨Z1897,(R Z5397 u90 90),Z1897,Z1897⟩,⟨Z2863,Z5777,Z2863,Z2863⟩,⟨Z3786,Z6960,Z3786,Z3786⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37072 ok37072)
