import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s47400 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539297) (lf 999907975236354118) (lf 90117)) (node (lf 2214846491) (lf 837769593363054646) (lf 2214846491) (lf 2214846491)) (node (lf 9150449853405433594008) (lf 1130525562998865952) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 53332690034767) (lf 7453277320681902964756) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 10268778629) (lf 123157383045216) (lf 10268778629) (lf 10268778629)) (node (lf 15235113123) (lf 8265123235300205346880) (lf 15235113123) (lf 15235113123)) (node (lf 15235375299) (lf 1130514569895690302) (lf 15235375299) (lf 15235375299)) (node (lf 16711983305) (lf 720660608680460314) (lf 16711983305) (lf 16711983305))) (node (node (lf 5435957257) (lf 1116987275788779544) (lf 5435957257) (lf 5435957257)) (node (lf 102815948431523) (lf 131956697071722) (lf 102815948431523) (lf 102815948431523)) (node (lf 58829979623499) (lf 7305604282303086018568) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040055) (lf 7453250307880231714852) (lf 2040055) (lf 2040055))) (node (node (lf 18143619768341) (lf 1117024659453116444) (lf 18143619768341) (lf 18143619768341)) (node (lf 16174686381) (lf 1130525561656688652) (lf 16174686381) (lf 16174686381)) (node (lf 53331750395977) (lf 8781559980984648679432) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195163) (lf 7453367408067613327408) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 14966579355) (lf 136353670414390) (lf 14966579355) (lf 14966579355)) (node (lf 35738356211759) (lf 138001058676774) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332689952801) (lf 8781559987581718446100) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 80999653353768227677749252) (lf 864793387331960843) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125906229502117) (lf 125358554284104) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377182341) (lf 13288276038) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906480301) (lf 7453340374375221149722) (lf 15906480301) (lf 15906480301))) (node (node (lf 1812111379) (lf 1116998270905221144) (lf 1812111379) (lf 1812111379)) (node (lf 130303739076749) (lf 16845881406) (lf 130303739076749) (lf 130303739076749)) (node (lf 981897982089117834) (lf 7453223270889304653832) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17249018097) (lf 7453250308979743342630) (lf 17249018097) (lf 17249018097))) (node (node (lf 88520954912905) (lf 1117004869317263404) (lf 88520954912905) (lf 88520954912905)) (node (lf 12550824083) (lf 1130525562193559572) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556881) (lf 7305604284502109274124) (lf 123709085556881) (lf 123709085556881)) (node (lf 3162411) (lf 936853188446388286) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 98966248185880) (lf 1409392645) (lf 1409392645)) (node (lf 87046201075363972919820304) (lf 8486367067296275890234) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 864796144030826654) (lf 111062083518506) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789635) (lf 7453250300183650320406) (lf 15369789635) (lf 15369789635))) (node (node (lf 385041) (lf 136352327852096) (lf 385041) (lf 385041)) (node (lf 8486322024707295297670) (lf 1117024662405906504) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490512067) (lf 138004682096728) (lf 13490512067) (lf 13490512067)) (node (lf 131957436235950) (lf 7010528447911373914144) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 117108257235091) (lf 8486276978811053899804) (lf 117108257235091) (lf 117108257235091)) (node (lf 7449600047) (lf 138001058430984) (lf 7449600047) (lf 7449600047)) (node (lf 1062963875027697860) (lf 7231916385199915925512) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 3318163) (lf 7674755353052736733222) (lf 3318163) (lf 3318163))) (node (node (lf 50031738740763) (lf 102266661847098) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107859607) (lf 1130534358420930582) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728707) (lf 7674638245168773726220) (lf 1728707) (lf 1728707)) (node (lf 3211583) (lf 1071971072872398928) (lf 3211583) (lf 3211583)))) (node (node (node (lf 73735) (lf 136349911965724) (lf 73735) (lf 73735)) (node (lf 8265006124671624773784) (lf 8486484160886587736122) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1153027620231119024) (lf 1130525564072607792) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040911015) (lf 7453376400973216923670) (lf 16040911015) (lf 16040911015))) (node (node (lf 1433739) (lf 123154631311456) (lf 1433739) (lf 1433739)) (node (lf 1351817) (lf 136355549708400) (lf 1351817) (lf 1351817)) (node (lf 48933166948361) (lf 7674512142180183867400) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057660081) (lf 8781505950983259668512) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7822230220957885309074) (lf 864776897476165660) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62125695672337) (lf 1130493675819008012) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027448523) (lf 7674701293364533772296) (lf 14027448523) (lf 14027448523)) (node (lf 3162383) (lf 882798991359115306) (lf 3162383) (lf 3162383))) (node (node (lf 1286173) (lf 125359359426656) (lf 1286173) (lf 1286173)) (node (lf 12953526455) (lf 1130525562596212762) (lf 12953526455) (lf 12953526455)) (node (lf 135254024700054) (lf 909804096448970764) (lf 135254024700054) (lf 135254024700054)) (node (lf 3195211) (lf 8781587032269226901566) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286727) (lf 3457387) (lf 999910174259609674) (lf 286727)) (node (lf 2080595991) (lf 7527136373262611120182) (lf 2080595991) (lf 2080595991)) (node (lf 172627486793754) (lf 1130500274499485732) (lf 172627486793754) (lf 172627486793754)) (node (lf 6376087631) (lf 936849887495585812) (lf 6376087631) (lf 6376087631))) (node (node (lf 1138699) (lf 16644472971) (lf 1138699) (lf 1138699)) (node (lf 160531180961796) (lf 1026943873228472384) (lf 160531180961796) (lf 160531180961796)) (node (lf 112713432342723) (lf 138001460691006) (lf 112713432342723) (lf 112713432342723)) (node (lf 2040049) (lf 7453232287984164061210) (lf 2040049) (lf 2040049))) (node (node (lf 9731940489) (lf 7084369463003828371480) (lf 9731940489) (lf 9731940489)) (node (lf 837765199746654346) (lf 136354877751398) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 99740291179273090748661770) (lf 8191047997842755108872) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023607) (lf 792723700276658212) (lf 2023607) (lf 2023607))) (node (node (lf 48930482233367) (lf 7084369473998944649260) (lf 48930482233367) (lf 48930482233367)) (node (lf 12953460881) (lf 1130491477332590612) (lf 12953460881) (lf 12953460881)) (node (lf 53331750363153) (lf 999873890375893000) (lf 53331750363153) (lf 53331750363153)) (node (lf 3375389) (lf 7674737344151785357360) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1204363) (lf 3473791) (lf 1204363) (lf 1204363)) (node (lf 8191210140627843104918) (lf 1117015865104793654) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4228341815) (lf 111061815083046) (lf 4228341815) (lf 4228341815)) (node (lf 1585320401457250336) (lf 7453178242589612261398) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 112710479126669) (lf 1008908580441292858) (lf 112710479126669) (lf 112710479126669)) (node (lf 1368103) (lf 8855419050058031251528) (lf 1368103) (lf 1368103)) (node (lf 8412670170696942895236) (lf 114362765934666) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7584211051) (lf 7305793443383040573466) (lf 7584211051) (lf 7584211051))) (node (node (lf 12013707411) (lf 125358553890840) (lf 12013707411) (lf 12013707411)) (node (lf 1062944631225090188) (lf 16846028880) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 42336231399437) (lf 7305658325498614562824) (lf 42336231399437) (lf 42336231399437)) (node (lf 17248952513) (lf 909828290939273254) (lf 17248952513) (lf 17248952513))) (node (node (lf 6789122479188201341064) (lf 981879283881033772) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 101716973625493) (lf 1130493676490096662) (lf 101716973625493) (lf 101716973625493)) (node (lf 132506252353681) (lf 7453205258689818394636) (lf 132506252353681) (lf 132506252353681)) (node (lf 3309867) (lf 891820490707484740) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 981868290979348504) (lf 4630683653) (lf 4630683653)) (node (lf 106113677910169) (lf 8043681238323460374586) (lf 106113677910169) (lf 106113677910169)) (node (lf 175926223028272) (lf 138000118513706) (lf 175926223028272) (lf 175926223028272)) (node (lf 1035953273856082082) (lf 855785094336987158) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 253959) (lf 136352864755784) (lf 253959) (lf 253959)) (node (lf 1368229) (lf 136354744336460) (lf 1368229) (lf 1368229)) (node (lf 15503777987) (lf 6051162634893771505672) (lf 15503777987) (lf 15503777987)) (node (lf 131407076245678) (lf 7674638256163890004000) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 86321931657349) (lf 7084369465202851627036) (lf 86321931657349) (lf 86321931657349)) (node (lf 16040468655) (lf 111059801817096) (lf 16040468655) (lf 16040468655)) (node (lf 1062963875027648652) (lf 792708307113869320) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 3178761) (lf 8781587019075087368230) (lf 3178761) (lf 3178761))) (node (node (lf 85232590957989897477251082) (lf 918844287226576968) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015642742935) (lf 93468823470106) (lf 105015642742935) (lf 105015642742935)) (node (lf 14295908548) (lf 909828289194442764) (lf 14295908548) (lf 14295908548)) (node (lf 3350935) (lf 7453367415764194721854) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122439) (lf 981879282806915079) (lf 1122439) (lf 1122439)) (node (lf 1335331) (lf 1117015865373229114) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 13557497930) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 7674755344256643710998) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695879) (lf 126450951569415) (lf 1695879) (lf 1695879)) (node (lf 1515657) (lf 136354744451162) (lf 1515657) (lf 1515657)) (node (lf 110514274869385) (lf 6493929528659879837704) (lf 110514274869385) (lf 110514274869385)) (node (lf 9445818464107209818288) (lf 7453376406470775062560) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1237015) (lf 8855337961075482624028) (lf 1237015) (lf 1237015)) (node (lf 11216124826914795126800) (lf 12349177868) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 13893198023) (lf 7305793433487435923464) (lf 13893198023) (lf 13893198023)) (node (lf 3293455) (lf 909820589123387434) (lf 3293455) (lf 3293455))) (node (node (lf 18143888187405) (lf 131956697628784) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622839) (lf 1130496975696117792) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 7305586274501646270484) (lf 1794139) (lf 1794139)) (node (lf 3178833) (lf 7453376426261984362564) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548883) (lf 3408241) (lf 1071971067906162768) (lf 548883)) (node (lf 6375596055) (lf 1026926280371077174) (lf 6375596055) (lf 6375596055)) (node (lf 1126004372998078618) (lf 1130512369127571492) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101321423) (lf 7453367392674450538516) (lf 15101321423) (lf 15101321423))) (node (node (lf 614411) (lf 864791193341919286) (lf 614411) (lf 614411)) (node (lf 125905692565667) (lf 8855473088855513284672) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182403) (lf 1130512371275055172) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 7674611231267590848538) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715081) (lf 8043618169236979400728) (lf 10805715081) (lf 10805715081)) (node (lf 26941055131685) (lf 16845471756) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410416455883) (lf 7305631303900850290696) (lf 120410416455883) (lf 120410416455883)) (node (lf 2105595) (lf 7674701308757696561188) (lf 2105595) (lf 2105595))) (node (node (lf 48930482233353) (lf 7379535393577343860780) (lf 48930482233353) (lf 48930482233353)) (node (lf 12282405043) (lf 1130500273425743892) (lf 12282405043) (lf 12282405043)) (node (lf 101553901350691461298454544) (lf 7305577262904345001996) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3277089) (lf 909823887658270768) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1597587) (lf 94567060045835) (lf 1597587) (lf 1597587)) (node (lf 35736342732825) (lf 136351656525878) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691405487) (lf 1130525563401519142) (lf 106115691405487) (lf 106115691405487)) (node (lf 141302345490593) (lf 8781370837496880168982) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 6346382602072256233604) (lf 102263910383674) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10847144912192639614982) (lf 1117015866312753224) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 56629748359235) (lf 130855440597066) (lf 56629748359235) (lf 56629748359235)) (node (lf 62129856897103) (lf 7674755346455666966554) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 12013756563) (lf 136354743910424) (lf 12013756563) (lf 12013756563)) (node (lf 3288719399) (lf 1130484879457419272) (lf 3288719399) (lf 3288719399)) (node (lf 114912724082829) (lf 8191102041038283653128) (lf 114912724082829) (lf 114912724082829)) (node (lf 3187075) (lf 7305793449980110340134) (lf 3187075) (lf 3187075))) (node (node (lf 828750302635278472) (lf 8855473077860397006892) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 99517749035156) (lf 138001058545686) (lf 99517749035156) (lf 99517749035156)) (node (lf 8855446076609906966672) (lf 6272640659568023879692) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3260721) (lf 936857586492899398) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074084997) (lf 136349643497496) (lf 11074084997) (lf 11074084997)) (node (lf 123705863938201) (lf 8043699252721969889338) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691389105) (lf 138001058758704) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369543845) (lf 936849887629803542) (lf 15369543845) (lf 15369543845))) (node (node (lf 647215) (lf 1008926172627337306) (lf 647215) (lf 647215)) (node (lf 12416508041) (lf 125359359688800) (lf 12416508041) (lf 12416508041)) (node (lf 44535120453701) (lf 7305541231908302716936) (lf 44535120453701) (lf 44535120453701)) (node (lf 202317723713584) (lf 909828290536620064) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 117108257235077) (lf 7084387479601361141788) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819226791) (lf 1130525561388253192) (lf 12819226791) (lf 12819226791)) (node (lf 6376005711) (lf 909828288926007304) (lf 6376005711) (lf 6376005711)) (node (lf 3293449) (lf 7453277332776530870314) (lf 3293449) (lf 3293449))) (node (node (lf 102814874558611) (lf 125358017249356) (lf 102814874558611) (lf 102814874558611)) (node (lf 9076653869361651925142) (lf 104463939911706) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14161600663) (lf 7674701295563557027852) (lf 14161600663) (lf 14161600663)) (node (lf 3547567) (lf 7674737351848366751806) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122313) (lf 94567328989228) (lf 1122313) (lf 1122313)) (node (lf 11208532131) (lf 1080966172667363386) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 16845832280) (lf 13356277955) (lf 13356277955)) (node (lf 16711999717) (lf 936831191771381782) (lf 16711999717) (lf 16711999717))) (node (node (lf 7600842271574581133446) (lf 16644137066) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 58827831877675) (lf 136354072445018) (lf 58827831877675) (lf 58827831877675)) (node (lf 14027399365) (lf 7453160220494521352200) (lf 14027399365) (lf 14027399365)) (node (lf 2023603) (lf 8191264183819008819232) (lf 2023603) (lf 2023603))) (node (node (lf 10256632915856673923078) (lf 1026943870812553244) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11879702701) (lf 1130511268005314572) (lf 11879702701) (lf 11879702701)) (node (lf 16040714439) (lf 8191237149027105013768) (lf 16040714439) (lf 16040714439)) (node (lf 3227925) (lf 882806693846089776) (lf 3227925) (lf 3227925))) (node (node (lf 86322065875085) (lf 136355549446256) (lf 86322065875085) (lf 86322065875085)) (node (lf 136902151184565) (lf 1130507970812559392) (lf 136902151184565) (lf 136902151184565)) (node (lf 1558297154224209946) (lf 7453178241490100633620) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3391835) (lf 8781541999571487998020) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 12819112095) (lf 8855337975369133785142) (lf 12819112095) (lf 12819112095)) (node (lf 1564735) (lf 1130525563267301412) (lf 1564735) (lf 1564735)) (node (lf 1008928926708908190) (lf 891794095985967124) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1663115) (lf 100062672109579) (lf 1663115) (lf 1663115)) (node (lf 15369347237) (lf 1117024661869035584) (lf 15369347237) (lf 15369347237)) (node (lf 117111478853765) (lf 1130525565414785092) (lf 117111478853765) (lf 117111478853765)) (node (lf 16175177933) (lf 891813891624452122) (lf 16175177933) (lf 16175177933))) (node (node (lf 14027071633) (lf 1116994972370288664) (lf 14027071633) (lf 14027071633)) (node (lf 97318390292645) (lf 16845684774) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043708269824413548682) (lf 8781370829800298774536) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449862207) (lf 7674755351953225105444) (lf 7449862207) (lf 7449862207))) (node (node (lf 101715094462613) (lf 837764095804915756) (lf 101715094462613) (lf 101715094462613)) (node (lf 12550856883) (lf 108861583835156) (lf 12550856883) (lf 12550856883)) (node (lf 123709085573321) (lf 7453160222693544607756) (lf 123709085573321) (lf 123709085573321)) (node (lf 3211559) (lf 999895880608448560) (lf 3211559) (lf 3211559)))) (node (node (node (lf 872488965) (lf 16644104203) (lf 872488965) (lf 872488965)) (node (lf 35736342700049) (lf 954868686601584698) (lf 35736342700049) (lf 35736342700049)) (node (lf 7084410014100092207262) (lf 104465013653546) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 140752589668512) (lf 828753600967917590) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 7527046286980775231620) (lf 105560230330375) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15503515811) (lf 1035937872572366920) (lf 15503515811) (lf 15503515811)) (node (lf 98531217785703672605851654) (lf 1130525566220091472) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960527) (lf 8781587012478017601562) (lf 7449960527) (lf 7449960527))) (node (node (lf 15944596496403) (lf 1117024659184680984) (lf 15944596496403) (lf 15944596496403)) (node (lf 4228243499) (lf 1130493675550572552) (lf 4228243499) (lf 4228243499)) (node (lf 130306155323589) (lf 7674611221371986198536) (lf 130306155323589) (lf 130306155323589)) (node (lf 3252619) (lf 7453376409769309945894) (lf 3252619) (lf 3252619))) (node (node (lf 50029859676187) (lf 1117024660526858284) (lf 50029859676187) (lf 50029859676187)) (node (lf 170428463505430) (lf 1130514567211335702) (lf 170428463505430) (lf 170428463505430)) (node (lf 14698586323) (lf 765688908372852748) (lf 14698586323) (lf 14698586323)) (node (lf 3359035) (lf 936859785516154954) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 981870490002604060) (lf 11074183301) (lf 11074183301)) (node (lf 123708011454617) (lf 125358554169402) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115288670369) (lf 111062486171696) (lf 106115288670369) (lf 106115288670369)) (node (lf 196819964190790) (lf 7453340372176197894166) (lf 196819964190790) (lf 196819964190790))) (node (node (lf 1302673) (lf 119855827992666) (lf 1302673) (lf 1302673)) (node (lf 11879620745) (lf 131956697890928) (lf 11879620745) (lf 11879620745)) (node (lf 44535120453641) (lf 828743704423596040) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194321) (lf 7453340377673756033056) (lf 16175194321) (lf 16175194321))) (node (node (lf 117110136348821) (lf 837755299711893532) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 1130485979237498892) (lf 1450033) (lf 1450033)) (node (lf 7449731147) (lf 1071957875511640072) (lf 7449731147) (lf 7449731147)) (node (lf 3244301) (lf 7453340383171314171946) (lf 3244301) (lf 3244301))) (node (node (lf 8043492070650799079562) (lf 16644735156) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115288719541) (lf 111061009776666) (lf 106115288719541) (lf 106115288719541)) (node (lf 16577519767) (lf 7674737324360576057356) (lf 16577519767) (lf 16577519767)) (node (lf 3227975) (lf 7674755366246876266558) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9740205138888510980100) (lf 112162266767436) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11476983971) (lf 8265060184905422045248) (lf 11476983971) (lf 11476983971)) (node (lf 13624729795) (lf 1130511271360757822) (lf 13624729795) (lf 13624729795)) (node (lf 1974503) (lf 7010483408616565243930) (lf 1974503) (lf 1974503))) (node (node (lf 3288473613) (lf 1026906487148216344) (lf 3288473613) (lf 3288473613)) (node (lf 90067113590792198824411146) (lf 1117024664016519264) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 936859236700815496) (lf 8781325793804024987656) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1859795) (lf 1071944679627096096) (lf 1859795) (lf 1859795))) (node (node (lf 12282159251) (lf 1035913683316555804) (lf 12282159251) (lf 12282159251)) (node (lf 16174686383) (lf 114358605185036) (lf 16174686383) (lf 16174686383)) (node (lf 44535523156041) (lf 8191246156226359771144) (lf 44535523156041) (lf 44535523156041)) (node (lf 3277079) (lf 7305766433879904206896) (lf 3277079) (lf 3277079))) (node (node (lf 87971467575436) (lf 954865387798216758) (lf 87971467575436) (lf 87971467575436)) (node (lf 12953526425) (lf 111061412429856) (lf 12953526425) (lf 12953526425)) (node (lf 1126021967331868826) (lf 7453205263087864905748) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3318163) (lf 909835982286176326) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 155653) (lf 3424615) (lf 936859779073704010) (lf 155653)) (node (lf 2214846487) (lf 8855274924974350483510) (lf 2214846487) (lf 2214846487)) (node (lf 1531963) (lf 1130534359092019232) (lf 1531963) (lf 1531963)) (node (lf 6510338139) (lf 855785094202769428) (lf 6510338139) (lf 6510338139))) (node (node (lf 10268844169) (lf 12080734314) (lf 10268844169) (lf 10268844169)) (node (lf 8338730055520019054755) (lf 8486484164185122619456) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 114361960628286) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2040037) (lf 7305649328194964455450) (lf 2040037) (lf 2040037))) (node (node (lf 3288604689) (lf 125356406407192) (lf 3288604689) (lf 3288604689)) (node (lf 102816082649251) (lf 16644866154) (lf 102816082649251) (lf 102816082649251)) (node (lf 58829979639883) (lf 7453178234893030866952) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712130743) (lf 765702102512386084) (lf 16712130743) (lf 16712130743))) (node (node (lf 13745439023113) (lf 837768498280611884) (lf 13745439023113) (lf 13745439023113)) (node (lf 106114751766673) (lf 1130534357749841932) (lf 106114751766673) (lf 106114751766673)) (node (lf 62127843418185) (lf 936823495189987336) (lf 62127843418185) (lf 62127843418185)) (node (lf 3244315) (lf 7674728336952530599984) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1204359) (lf 3359103) (lf 1204359) (lf 1204359)) (node (lf 12819095703) (lf 8486484158687564480566) (lf 12819095703) (lf 12819095703)) (node (lf 35738356211743) (lf 1130507971215212582) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332287299617) (lf 936830092259754004) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 81000833945388945089052676) (lf 864793392365174842) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 125905692565637) (lf 136353670561864) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172896167502018) (lf 138001997561926) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1080994217999302828) (lf 855768597501820954) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1812127763) (lf 954873082366459928) (lf 1812127763) (lf 1812127763)) (node (lf 792728653582860428) (lf 16845930564) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1679437) (lf 738665111585325064) (lf 1679437) (lf 1679437)) (node (lf 17249018081) (lf 7305703377987562766374) (lf 17249018081) (lf 17249018081))) (node (node (lf 101715631349909) (lf 125358554054700) (lf 101715631349909) (lf 101715631349909)) (node (lf 6863008549520194945170) (lf 1130534358286712852) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 132505178579089) (lf 7453178237092054122508) (lf 132505178579089) (lf 132505178579089)) (node (lf 3195179) (lf 104465953390654) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 819738704393715736) (lf 2483134469) (lf 2483134469)) (node (lf 87046201075363972919787536) (lf 864793390150582330) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 860289795624386718) (lf 1130514568553513002) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789603) (lf 7305703369191469744150) (lf 15369789603) (lf 15369789603))) (node (node (lf 647185) (lf 125357748445256) (lf 647185) (lf 647185)) (node (lf 11879637157) (lf 125358554316876) (lf 11879637157) (lf 11879637157)) (node (lf 127007083520195) (lf 1130534363252768862) (lf 127007083520195) (lf 127007083520195)) (node (lf 1080995317645164718) (lf 7453250305681208459296) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 99516339626131) (lf 8855211860285916020764) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879702699) (lf 1130507969201946632) (lf 11879702699) (lf 11879702699)) (node (lf 936861435992506508) (lf 7305703361494888349704) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3350935) (lf 909818390100131878) (lf 3350935) (lf 3350935))) (node (node (lf 50031738707987) (lf 136351925567546) (lf 50031738707987) (lf 50031738707987)) (node (lf 105015642841255) (lf 1130491477735243802) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728659) (lf 792710506137124876) (lf 1728659) (lf 1728659)) (node (lf 3244351) (lf 122058139484248) (lf 3244351) (lf 3244351)))) (node (node (node (lf 188423) (lf 98967590330412) (lf 188423) (lf 188423)) (node (lf 8265006124671624773776) (lf 981886980462428218) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1153027620231119008) (lf 1130534360165761072) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577781959) (lf 7674737329858134196246) (lf 16577781959) (lf 16577781959))) (node (node (lf 1695883) (lf 136354475335776) (lf 1695883) (lf 1695883)) (node (lf 12416589961) (lf 1008926170412744794) (lf 12416589961) (lf 12416589961)) (node (lf 48933703852041) (lf 666607517547266056) (lf 48933703852041) (lf 48933703852041)) (node (lf 17248952529) (lf 7305793446681575456800) (lf 17248952529) (lf 17248952529))) (node (node (lf 7822230218758660702340) (lf 1116998271173656604) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62126769446929) (lf 1130494775330652172) (lf 62126769446929) (lf 62126769446929)) (node (lf 14027448519) (lf 855758701897170952) (lf 14027448519) (lf 14027448519)) (node (lf 3211535) (lf 7453376411968333201450) (lf 3211535) (lf 3211535))) (node (node (lf 18143888236565) (lf 136354475704416) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115288719513) (lf 1130534358689366042) (lf 106115288719513) (lf 106115288719513)) (node (lf 135254830006422) (lf 936825694213242892) (lf 135254830006422) (lf 135254830006422)) (node (lf 3260747) (lf 999903577189843006) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 155659) (lf 3244399) (lf 1071967769371279434) (lf 155659)) (node (lf 4228112411) (lf 954868686333149238) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276699) (lf 138001058660388) (lf 105015911276699) (lf 105015911276699)) (node (lf 6376087583) (lf 101165002588180) (lf 6376087583) (lf 6376087583))) (node (node (lf 106507) (lf 837769590141796359) (lf 106507) (lf 106507)) (node (lf 11611185315) (lf 1117015865775882304) (lf 11611185315) (lf 11611185315)) (node (lf 117111478853827) (lf 1130525565012131902) (lf 117111478853827) (lf 117111478853827)) (node (lf 1974473) (lf 7674593216869081333786) (lf 1974473) (lf 1974473))) (node (node (lf 10805715085) (lf 1116992773347000344) (lf 10805715085) (lf 10805715085)) (node (lf 837764100167843978) (lf 1117024664419172454) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99740291233317385855918090) (lf 6051252706886319079432) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140754200477880) (lf 909828290805055524) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 48929945346057) (lf 819749697295401004) (lf 48929945346057) (lf 48929945346057)) (node (lf 16174817457) (lf 1130493676355878932) (lf 16174817457) (lf 16174817457)) (node (lf 101553310987325458780586000) (lf 1071931485487562760) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178785) (lf 891809489148756016) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335435) (lf 3506559) (lf 1335435) (lf 1335435)) (node (lf 1318945) (lf 136354744156214) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 1130514568285077542) (lf 4228341791) (lf 4228341791)) (node (lf 12986944728738332016672) (lf 828750302432985110) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 112711552868493) (lf 102261695397895) (lf 112711552868493) (lf 112711552868493)) (node (lf 30239724199971) (lf 1117012567777820744) (lf 30239724199971) (lf 30239724199971)) (node (lf 8412670172896167501956) (lf 1130517869235929162) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129856929871) (lf 7453376403172240179226) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 14161191059) (lf 136353670168600) (lf 14161191059) (lf 14161191059)) (node (lf 1062946280693858444) (lf 16846143582) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535388872717) (lf 7453232278088559411208) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248821441) (lf 101166210547750) (lf 17248821441) (lf 17248821441))) (node (node (lf 720660063086346376) (lf 8486511174787770613804) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 101167217918116) (lf 1130494776001740822) (lf 101167217918116) (lf 101167217918116)) (node (lf 8855446076609906966728) (lf 7453223273088327909388) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3178801) (lf 936856486981271620) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630814725) (lf 1008889888743620632) (lf 4630814725) (lf 4630814725)) (node (lf 123705863954585) (lf 8486403096093294919738) (lf 123705863954585) (lf 123705863954585)) (node (lf 175926223028256) (lf 1130525563669954602) (lf 175926223028256) (lf 175926223028256)) (node (lf 15369789637) (lf 882806692101259286) (lf 15369789637) (lf 15369789637))) (node (node (lf 647175) (lf 1080976069815566412) (lf 647175) (lf 647175)) (node (lf 12416589991) (lf 1117024662674341964) (lf 12416589991) (lf 12416589991)) (node (lf 15503843527) (lf 6272523563778688778248) (lf 15503843527) (lf 15503843527)) (node (lf 1974385) (lf 855785095008075808) (lf 1974385) (lf 1974385))) (node (node (lf 99516339658901) (lf 8043600157037493141532) (lf 99516339658901) (lf 99516339658901)) (node (lf 11745452199) (lf 1130514566271811592) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 855785093397463048) (lf 1695823) (lf 1695823)) (node (lf 3211529) (lf 999890383050309670) (lf 3211529) (lf 3211529))) (node (node (lf 85232590957989897410068490) (lf 125357748813896) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 135802505322647) (lf 1130496975293464602) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295908500) (lf 936849886958714892) (lf 14295908500) (lf 14295908500)) (node (lf 3375425) (lf 7674728344649111994430) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1237127) (lf 981879285827190828) (lf 1237127) (lf 1237127)) (node (lf 2617548835) (lf 136354744188986) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 138002266783818) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 909809594007109654) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433759) (lf 126450951569419) (lf 1433759) (lf 1433759)) (node (lf 828759099600830600) (lf 1035947768177016922) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027399367) (lf 828744803935240200) (lf 14027399367) (lf 14027399367)) (node (lf 2056439) (lf 891800693055733792) (lf 2056439) (lf 2056439))) (node (node (lf 84022336846697872777953286) (lf 1117002669220233244) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 91882494649641645491191824) (lf 138001058463756) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14966972619) (lf 7453367386077380771848) (lf 14966972619) (lf 14966972619)) (node (lf 3326223) (lf 936842186887659562) (lf 3326223) (lf 3326223))) (node (node (lf 1279039888305635348) (lf 16644866228) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 136901614297241) (lf 1130500274231050272) (lf 136901614297241) (lf 136901614297241)) (node (lf 52232909840411) (lf 7453160227091591118868) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244369) (lf 7674737355146901635140) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 548899) (lf 3457393) (lf 8781650092559614853200) (lf 548899)) (node (lf 6375858207) (lf 8486367065097252634678) (lf 6375858207) (lf 6375858207)) (node (lf 1126004372998013082) (lf 111061680865316) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101321375) (lf 882786896731209748) (lf 15101321375) (lf 15101321375))) (node (node (lf 1155211) (lf 1008906381149601846) (lf 1155211) (lf 1155211)) (node (lf 125906229436579) (lf 1117019164310814784) (lf 125906229436579) (lf 125906229436579)) (node (lf 117111747322053) (lf 1130514570298343492) (lf 117111747322053) (lf 117111747322053)) (node (lf 199018987479114) (lf 7305703371390492999706) (lf 199018987479114) (lf 199018987479114))) (node (node (lf 11879456905) (lf 8264979098121896673304) (lf 11879456905) (lf 11879456905)) (node (lf 26941055131661) (lf 16845553686) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410282221763) (lf 7453205256490795139080) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056429) (lf 7453367401470543560740) (lf 2056429) (lf 2056429))) (node (node (lf 10330573011789929414664) (lf 7527109346167288709164) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12550840499) (lf 138001058529300) (lf 12550840499) (lf 12550840499)) (node (lf 114912858317001) (lf 7453151215494289850380) (lf 114912858317001) (lf 114912858317001)) (node (lf 3195173) (lf 8191264192615101841456) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 100064618266635) (lf 1597603) (lf 1597603)) (node (lf 53328528777241) (lf 1117024661197946934) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691405471) (lf 1130534359494672422) (lf 106115691405471) (lf 106115691405471)) (node (lf 141302345375905) (lf 7305649325995941199894) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 7526974222789667537028) (lf 1080966172666970119) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 10847144912193109417990) (lf 125357748207688) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 56630151028807) (lf 1130534361910591562) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584211023) (lf 909811793030365210) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161240211) (lf 1117019161626460184) (lf 14161240211) (lf 14161240211)) (node (lf 4228259887) (lf 1130485978969063432) (lf 4228259887) (lf 4228259887)) (node (lf 130305886871749) (lf 7231889363602151653384) (lf 130305886871749) (lf 130305886871749)) (node (lf 3195139) (lf 7453367402570055188518) (lf 3195139) (lf 3195139))) (node (node (lf 828750302635262088) (lf 1117019162968637484) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 101167217803412) (lf 1130507970141470742) (lf 101167217803412) (lf 101167217803412)) (node (lf 8855446076609906933904) (lf 7305658327697637818380) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3309873) (lf 108863999901766) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000375941) (lf 774704907143184412) (lf 10000375941) (lf 10000375941)) (node (lf 106113677893777) (lf 8486421110491804434490) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691389089) (lf 1130507971886301232) (lf 106115691389089) (lf 106115691389089)) (node (lf 1062975421309026468) (lf 101165136805910) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 81605370723245044590002182) (lf 1035947770123173978) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1515687) (lf 136354475966560) (lf 1515687) (lf 1515687)) (node (lf 48933166964805) (lf 7453115184498247565320) (lf 48933166964805) (lf 48933166964805)) (node (lf 202317723467824) (lf 936849888300892192) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 117110136316053) (lf 7379535384781250838556) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452263) (lf 1130534357481406472) (lf 16040452263) (lf 16040452263)) (node (lf 7449747535) (lf 936849886690279432) (lf 7449747535) (lf 7449747535)) (node (lf 3326217) (lf 792726998811541546) (lf 3326217) (lf 3326217))) (node (node (lf 120407060603027) (lf 1080976072835465292) (lf 120407060603027) (lf 120407060603027)) (node (lf 9076626847213796245654) (lf 1130507970409906202) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577716423) (lf 7305793435686459179020) (lf 16577716423) (lf 16577716423)) (node (lf 3227973) (lf 891817185730150462) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40133852209157) (lf 1080958477897957420) (lf 40133852209157) (lf 40133852209157)) (node (lf 11476967587) (lf 136351924961338) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 138003608961118) (lf 13624713411) (lf 13624713411)) (node (lf 1892581) (lf 8781587010278994346006) (lf 1892581) (lf 1892581))) (node (node (lf 1187857) (lf 136355549077616) (lf 1187857) (lf 1187857)) (node (lf 32438747488291) (lf 136354744500320) (lf 32438747488291) (lf 32438747488291)) (node (lf 114912455598217) (lf 7674521149379438624776) (lf 114912455598217) (lf 114912455598217)) (node (lf 2056419) (lf 936836689329520672) (lf 2056419) (lf 2056419))) (node (node (lf 10256632915856606773254) (lf 8486511165991677591580) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106114751783085) (lf 1130512367516958732) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040845519) (lf 7453376393276635529224) (lf 16040845519) (lf 16040845519)) (node (lf 3162391) (lf 909828291610361904) (lf 3162391) (lf 3162391))) (node (node (lf 88521223348365) (lf 7084387493895012302902) (lf 88521223348365) (lf 88521223348365)) (node (lf 12416622745) (lf 1130511269347491872) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066907) (lf 828750302298767380) (lf 122610245066907) (lf 122610245066907)) (node (lf 3473755) (lf 909834882774548548) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 14966595743) (lf 8043699250522946633782) (lf 14966595743) (lf 14966595743)) (node (lf 35738356244535) (lf 1130534359360454692) (lf 35738356244535) (lf 35738356244535)) (node (lf 1843297) (lf 8191246162823429537812) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 1080963975187660854) (lf 1155085) (lf 1155085)) (node (lf 12148056197) (lf 1026932878648901704) (lf 12148056197) (lf 12148056197)) (node (lf 125908377247941) (lf 1130534361507938372) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177901) (lf 909828290133966874) (lf 16175177901) (lf 16175177901))) (node (node (lf 14027202705) (lf 8043645190834743672856) (lf 14027202705) (lf 14027202705)) (node (lf 97318390292621) (lf 16845717546) (lf 97318390292621) (lf 97318390292621)) (node (lf 927853687049044106) (lf 6272631650169745866760) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 25636487262) (lf 909817290588504100) (lf 25636487262) (lf 25636487262))) (node (node (lf 88520954929289) (lf 864785693569187884) (lf 88520954929289) (lf 88520954929289)) (node (lf 12282388643) (lf 1130512368053829652) (lf 12282388643) (lf 12282388643)) (node (lf 123709085556937) (lf 675616915825278988) (lf 123709085556937) (lf 123709085556937)) (node (lf 3227943) (lf 1071953475720118320) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409359877) (lf 702645113813434392) (lf 1409359877) (lf 1409359877)) (node (lf 53330676293657) (lf 8043645209526441345082) (lf 53330676293657) (lf 53330676293657)) (node (lf 864796144299327662) (lf 1130507971483648042) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1153045214564843680) (lf 7305658333195195957270) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 139275) (lf 105560230330379) (lf 139275) (lf 139275)) (node (lf 12282355879) (lf 8855473093253559795784) (lf 12282355879) (lf 12282355879)) (node (lf 12027736542807803314182) (lf 130855843250256) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927759) (lf 999883785980543002) (lf 7449927759) (lf 7449927759))) (node (node (lf 10182728842672787832836) (lf 6862963500321660567580) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7449468971) (lf 1130494775062216712) (lf 7449468971) (lf 7449468971)) (node (lf 114912724033677) (lf 765686709349597192) (lf 114912724033677) (lf 114912724033677)) (node (lf 3260675) (lf 7674737338654227218470) (lf 3260675) (lf 3260675))) (node (node (lf 32437539397651) (lf 100067638591542) (lf 32437539397651) (lf 32437539397651)) (node (lf 101717107957911) (lf 1130517865746268182) (lf 101717107957911) (lf 101717107957911)) (node (lf 14295916739) (lf 828759097855049740) (lf 14295916739) (lf 14295916739)) (node (lf 3391803) (lf 111063023157322) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 1008892087766876188) (lf 13221666949) (lf 13221666949)) (node (lf 123708011454609) (lf 136353670447162) (lf 123708011454609) (lf 123708011454609)) (node (lf 141300197695649) (lf 1130514568956166192) (lf 141300197695649) (lf 141300197695649)) (node (lf 196819964190758) (lf 7305793441184017317910) (lf 196819964190758) (lf 196819964190758))) (node (node (lf 1433745) (lf 119856096428122) (lf 1433745) (lf 1433745)) (node (lf 1450149) (lf 16644866260) (lf 1450149) (lf 1450149)) (node (lf 48933166964745) (lf 7231790284410349322248) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175194289) (lf 7674701306558673305632) (lf 16175194289) (lf 16175194289))) (node (node (lf 117110136283269) (lf 7379562406379015110684) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737416622125) (lf 1130488178260787212) (lf 35737416622125) (lf 35737416622125)) (node (lf 6375989319) (lf 7231979435594699227144) (lf 6375989319) (lf 6375989319)) (node (lf 3260685) (lf 7674701312056231444522) (lf 3260685) (lf 3260685))) (node (node (lf 8043618172539944263818) (lf 125358956773466) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12416639157) (lf 1130514567479771162) (lf 12416639157) (lf 12416639157)) (node (lf 135254830104774) (lf 891789697939456012) (lf 135254830104774) (lf 135254830104774)) (node (lf 3260743) (lf 909831584239665214) (lf 3260743) (lf 3260743)))) (node (node (node (lf 9740205143286557491204) (lf 14228553863) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12013854883) (lf 1117004870659440704) (lf 12013854883) (lf 12013854883)) (node (lf 14161600707) (lf 108864402407486) (lf 14161600707) (lf 14161600707)) (node (lf 2040039) (lf 7305631313796454940698) (lf 2040039) (lf 2040039))) (node (node (lf 5435957261) (lf 1116978479695626264) (lf 5435957261) (lf 5435957261)) (node (lf 90068884478223274941366282) (lf 126459138883686) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 5903651732698609958920) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 7305658340891777351716) (lf 1859763) (lf 1859763))) (node (node (lf 12282224791) (lf 8855473069064303984668) (lf 12282224791) (lf 12282224791)) (node (lf 132504104607919) (lf 1130517865075179532) (lf 132504104607919) (lf 132504104607919)) (node (lf 53331750412361) (lf 7674755336560062316552) (lf 53331750412361) (lf 53331750412361)) (node (lf 3293463) (lf 7453340386469849055280) (lf 3293463) (lf 3293463))) (node (node (lf 86321998758028) (lf 8043618185729653817398) (lf 86321998758028) (lf 86321998758028)) (node (lf 16711688377) (lf 1130514567882424352) (lf 16711688377) (lf 16711688377)) (node (lf 1126021967331803290) (lf 7453223277486374420500) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3408225) (lf 936857580050448454) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 286725) (lf 3391851) (lf 8191291228506517274698) (lf 286725)) (node (lf 4228128799) (lf 1116994974383554614) (lf 4228128799) (lf 4228128799)) (node (lf 34638576050203) (lf 1130494776941264932) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510338127) (lf 882806691967041556) (lf 6510338127) (lf 6510338127))) (node (node (lf 13490135177) (lf 131953476067440) (lf 13490135177) (lf 13490135177)) (node (lf 1315075282931302404) (lf 981890278997311552) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 42336097181763) (lf 1130517868430622782) (lf 42336097181763) (lf 42336097181763)) (node (lf 1876169) (lf 7453223280784909303834) (lf 1876169) (lf 1876169))) (node (node (lf 5436088337) (lf 136351522684952) (lf 5436088337) (lf 5436088337)) (node (lf 6862972516324592599178) (lf 136355549839472) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 58829979607107) (lf 7674539163777948139528) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023655) (lf 7305703376888051138596) (lf 2023655) (lf 2023655))) (node (node (lf 48929945346069) (lf 125356406571052) (lf 48929945346069) (lf 48929945346069)) (node (lf 132504104607917) (lf 1130485979774369812) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192781) (lf 8191291192222633558024) (lf 62128917192781) (lf 62128917192781)) (node (lf 3277083) (lf 882802289893998640) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1335431) (lf 3383707) (lf 1335431) (lf 1335431)) (node (lf 14966579351) (lf 981884781439172662) (lf 14966579351) (lf 14966579351)) (node (lf 4362592311) (lf 1130511269750145062) (lf 4362592311) (lf 4362592311)) (node (lf 1585320401457315920) (lf 999880487445659668) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 81000834017446539126980612) (lf 981886982408585274) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 125906229436549) (lf 1026940575230410824) (lf 125906229436549) (lf 125906229436549)) (node (lf 7822338331541218279556) (lf 1130525565549002822) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1957999) (lf 8191210137324945391642) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 1026930676404387864) (lf 10134659219) (lf 10134659219)) (node (lf 1062946280693907620) (lf 16845946950) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 44535388921925) (lf 6272640657369000624136) (lf 44535388921925) (lf 44535388921925)) (node (lf 17249018049) (lf 7453277330577507614758) (lf 17249018049) (lf 17249018049))) (node (node (lf 101715094446217) (lf 136353670332460) (lf 101715094446217) (lf 101715094446217)) (node (lf 101716973740181) (lf 1130488178931875862) (lf 101716973740181) (lf 101716973740181)) (node (lf 132506252353737) (lf 7010483400919983849484) (lf 132506252353737) (lf 132506252353737)) (node (lf 3244331) (lf 999903583229689918) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 837753102903230488) (lf 4630618117) (lf 4630618117)) (node (lf 106113677910173) (lf 8855301948771138011194) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 114360618450986) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 7453277321781414592534) (lf 15504007363) (lf 15504007363))) (node (node (lf 253963) (lf 125357748478024) (lf 253963) (lf 253963)) (node (lf 12416508069) (lf 136353670594636) (lf 12416508069) (lf 12416508069)) (node (lf 15503794375) (lf 5534653800828964536328) (lf 15503794375) (lf 15503794375)) (node (lf 131957436039342) (lf 828759099197227040) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 117108525670547) (lf 136351522717724) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702695) (lf 1130511267736879112) (lf 11879702695) (lf 11879702695)) (node (lf 1062963875027697804) (lf 7453277314084833198088) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 3482023) (lf 8191264187117543702566) (lf 3482023) (lf 3482023))) (node (node (lf 85231410240267290920763402) (lf 125357211942976) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015642841239) (lf 1130493676758532122) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569923) (lf 855785093665898508) (lf 14698569923) (lf 14698569923)) (node (lf 3277119) (lf 130854232637528) (lf 3277119) (lf 3277119)))) (node (node (node (lf 319495) (lf 837764092583575559) (lf 319495) (lf 319495)) (node (lf 8265006124671624741008) (lf 8855419042361449857082) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1153027620231053472) (lf 138001461477438) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15503777959) (lf 891795195497594902) (lf 15503777959) (lf 15503777959))) (node (node (lf 1302663) (lf 16644866183) (lf 1302663) (lf 1302663)) (node (lf 1515697) (lf 8855446081551400173658) (lf 1515697) (lf 1515697)) (node (lf 114912455614661) (lf 8191020976244990836744) (lf 114912455614661) (lf 114912455614661)) (node (lf 16174948529) (lf 7453367399271520305184) (lf 16174948529) (lf 16174948529))) (node (node (lf 7822230220957683957892) (lf 8043681221830785957916) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11215908654132681342992) (lf 1130496974353940492) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14966989007) (lf 8191210127429340741640) (lf 14966989007) (lf 14966989007)) (node (lf 3244303) (lf 7674737340853250474026) (lf 3244303) (lf 3244303))) (node (node (lf 18143888236557) (lf 126459139489894) (lf 18143888236557) (lf 18143888236557)) (node (lf 136902151184567) (lf 1130493677161185312) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108007568218308758) (lf 999876089399148556) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3293515) (lf 1071961172301512766) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 286731) (lf 3285391) (lf 8781650089261079969866) (lf 286731)) (node (lf 6375596059) (lf 8043645207327418089526) (lf 6375596059) (lf 6375596059)) (node (lf 105015911211163) (lf 1130507971080994852) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913153249393756454942) (lf 7453340371076686266388) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 221195) (lf 837769595577647158) (lf 221195) (lf 221195)) (node (lf 12148056227) (lf 136354744238144) (lf 12148056227) (lf 12148056227)) (node (lf 117111747289283) (lf 130854635290686) (lf 117111747289283) (lf 117111747289283)) (node (lf 2040009) (lf 7010528444612839030810) (lf 2040009) (lf 2040009))) (node (node (lf 11879456909) (lf 7084387477402337886232) (lf 11879456909) (lf 11879456909)) (node (lf 837765199679471754) (lf 136355548889194) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 99740291233317385788735498) (lf 828750301493461000) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056411) (lf 7305766427282834440228) (lf 2056411) (lf 2056411))) (node (node (lf 18143619751945) (lf 1116992774689177644) (lf 18143619751945) (lf 18143619751945)) (node (lf 132504104607889) (lf 1130494775867523092) (lf 132504104607889) (lf 132504104607889)) (node (lf 101553901283135817486237712) (lf 8781650052977196253192) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3211553) (lf 8191246178216592326704) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597579) (lf 3539327) (lf 1597579) (lf 1597579)) (node (lf 35736342749213) (lf 1035927976967716918) (lf 35736342749213) (lf 35736342749213)) (node (lf 96111964126363120197550110) (lf 1130517866820010022) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 141302345490641) (lf 7305631311597431685142) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 112710479093893) (lf 102263641948218) (lf 112710479093893) (lf 112710479093893)) (node (lf 10846928735012479320070) (lf 1026943873765343304) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1630279) (lf 138002265997386) (lf 1630279) (lf 1630279)) (node (lf 62129856929839) (lf 7674737332057157451802) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10403111059) (lf 1026943870544117784) (lf 10403111059) (lf 10403111059)) (node (lf 1433647) (lf 16846274670) (lf 1433647) (lf 1433647)) (node (lf 114912724082885) (lf 7674593206973476683784) (lf 114912724082885) (lf 114912724082885)) (node (lf 1157561459784024256) (lf 7305766428382346068006) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 828750302635278484) (lf 136354744074284) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 101167217918100) (lf 1130496975025029142) (lf 101167217918100) (lf 101167217918100)) (node (lf 8265082710607389065360) (lf 738667310608580620) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3211569) (lf 107764488273988) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9463472261) (lf 125354527252504) (lf 9463472261) (lf 9463472261)) (node (lf 123708011454623) (lf 8855337977568157040698) (lf 123708011454623) (lf 123708011454623)) (node (lf 1441187619047604256) (lf 130853293113386) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 125909316706469) (lf 891813891356016662) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 385055) (lf 16644735111) (lf 385055) (lf 385055)) (node (lf 11879637129) (lf 125358957035610) (lf 11879637129) (lf 11879637129)) (node (lf 8486430125394151096454) (lf 828739306377019400) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856716849) (lf 882806692772347936) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 117108525703317) (lf 819740901202378780) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226795) (lf 1130517864806744072) (lf 12819226795) (lf 12819226795)) (node (lf 5436465227) (lf 882806691161735176) (lf 5436465227) (lf 5436465227)) (node (lf 3227913) (lf 1071947978161979430) (lf 3227913) (lf 3227913))) (node (node (lf 102815008792731) (lf 1080973873812209736) (lf 102815008792731) (lf 102815008792731)) (node (lf 7010591510958326464662) (lf 1130500273828397082) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 117112082825364) (lf 101164465717260) (lf 117112082825364) (lf 117112082825364)) (node (lf 3473729) (lf 8781532989073698357310) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1368199) (lf 981879286095626284) (lf 1368199) (lf 1368199)) (node (lf 2885984291) (lf 1035930175990972474) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 13960151120) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 8191264178321450680342) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695903) (lf 136354877988966) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 8855473103149164445786) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 7231799291609604079624) (lf 114912455614601) (lf 114912455614601)) (node (lf 2023651) (lf 7674755349754201849888) (lf 2023651) (lf 2023651))) (node (node (lf 10256524826167014998022) (lf 8265060165114212745244) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11216124835161333678096) (lf 104463000387596) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16040714443) (lf 7674728314962298044424) (lf 16040714443) (lf 16040714443)) (node (lf 3178773) (lf 8191291210914331230250) (lf 3178773) (lf 3178773))) (node (node (lf 88521223397525) (lf 136354878357606) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526453) (lf 138001058627616) (lf 12953526453) (lf 12953526453)) (node (lf 190221820584010) (lf 7010456383720266088468) (lf 190221820584010) (lf 190221820584010)) (node (lf 3293521) (lf 891820484265033796) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 1071978764487606360) (lf 77978150488493595035746308)) (node (lf 10805829787) (lf 864791191127326774) (lf 10805829787) (lf 10805829787)) (node (lf 1126002723126591642) (lf 1130514568150859812) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14967070927) (lf 7453376399873705295892) (lf 14967070927) (lf 14967070927))) (node (node (lf 1269899) (lf 1035927978913873974) (lf 1269899) (lf 1269899)) (node (lf 12148121765) (lf 1080969471202246720) (lf 12148121765) (lf 12148121765)) (node (lf 125907840344261) (lf 1130517868833275972) (lf 125907840344261) (lf 125907840344261)) (node (lf 199018987479082) (lf 7453277323980437848090) (lf 199018987479082) (lf 199018987479082))) (node (node (lf 14026940553) (lf 837753100688637976) (lf 14026940553) (lf 14026940553)) (node (lf 24741897609229) (lf 16845586458) (lf 24741897609229) (lf 24741897609229)) (node (lf 120410416439491) (lf 7674566185375712411656) (lf 120410416439491) (lf 120410416439491)) (node (lf 2105581) (lf 7674737337554715590692) (lf 2105581) (lf 2105581))) (node (node (lf 88520954929301) (lf 8043618180232095678508) (lf 88520954929301) (lf 88520954929301)) (node (lf 12148170915) (lf 104463537258516) (lf 12148170915) (lf 12148170915)) (node (lf 123709085573325) (lf 828744804203675660) (lf 123709085573325) (lf 123709085573325)) (node (lf 3227941) (lf 8781560002974881234992) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 105562176487435) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35736342732817) (lf 7379562422871689527354) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115691372719) (lf 1130500274902138922) (lf 106115691372719) (lf 106115691372719)) (node (lf 140752589668560) (lf 7453223278585886048278) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 7527046280383705464964) (lf 136351925231674) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 88859811120685952352403462) (lf 1080989268317175880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 56630151012419) (lf 13959364688) (lf 56630151012419) (lf 56630151012419)) (node (lf 7449960551) (lf 8191264180520473935898) (lf 7449960551) (lf 7449960551))) (node (node (lf 7748434236364146507923) (lf 1080947480969691160) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449485359) (lf 1130488177992351752) (lf 7449485359) (lf 7449485359)) (node (lf 112713566560397) (lf 7305676339897124077576) (lf 112713566560397) (lf 112713566560397)) (node (lf 3219847) (lf 7674728331454972461094) (lf 3219847) (lf 3219847))) (node (node (lf 1269787) (lf 1080958476085968940) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 1130511268676403222) (lf 1499191) (lf 1499191)) (node (lf 8855446076609772716176) (lf 7453232280287582666764) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3326257) (lf 999907981276201030) (lf 3326257) (lf 3326257)))) (node (node (node (lf 11074117765) (lf 837755301926486044) (lf 11074117765) (lf 11074117765)) (node (lf 123708011454621) (lf 918836585679126586) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197744825) (lf 1130511270421233712) (lf 141300197744825) (lf 141300197744825)) (node (lf 1892455) (lf 999900282413105174) (lf 1892455) (lf 1892455))) (node (node (lf 1187979) (lf 1035947770391609434) (lf 1187979) (lf 1187979)) (node (lf 1368201) (lf 126459139752038) (lf 1368201) (lf 1368201)) (node (lf 40136939708425) (lf 7674476113383164837896) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194349) (lf 101165807894560) (lf 16175194349) (lf 16175194349))) (node (node (lf 99516339626117) (lf 7527109337371195686940) (lf 99516339626117) (lf 99516339626117)) (node (lf 16040583343) (lf 81373255860236) (lf 16040583343) (lf 16040583343)) (node (lf 5302214727) (lf 101164197281800) (lf 5302214727) (lf 5302214727)) (node (lf 3178765) (lf 909828291207708714) (lf 3178765) (lf 3178765))) (node (node (lf 120409073885339) (lf 136353133527116) (lf 120409073885339) (lf 120409073885339)) (node (lf 9076653869361651826838) (lf 1130511268944838682) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14966907031) (lf 882782498684698636) (lf 14966907031) (lf 14966907031)) (node (lf 3162439) (lf 8191246185913173721150) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9739988966106397196292) (lf 136350985707564) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12013838499) (lf 1117024661466382394) (lf 12013838499) (lf 12013838499)) (node (lf 14161584323) (lf 15973417070) (lf 14161584323) (lf 14161584323)) (node (lf 16712081639) (lf 999881586957287446) (lf 16712081639) (lf 16712081639))) (node (node (lf 1140957193) (lf 136355549110384) (lf 1140957193) (lf 1140957193)) (node (lf 58827831894059) (lf 8855473106447699329120) (lf 58827831894059) (lf 58827831894059)) (node (lf 13490495625) (lf 675614716802023432) (lf 13490495625) (lf 13490495625)) (node (lf 2056403) (lf 8191291205416773091360) (lf 2056403) (lf 2056403))) (node (node (lf 10671562903) (lf 1117015863359963164) (lf 10671562903) (lf 10671562903)) (node (lf 132503030849709) (lf 111060070252556) (lf 132503030849709) (lf 132503030849709)) (node (lf 8781650092566125297862) (lf 7674737322161552801800) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3211543) (lf 936849889374634032) (lf 3211543) (lf 3211543))) (node (node (lf 720662262378037388) (lf 7379535399074901999670) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 16711622837) (lf 108862389141536) (lf 16711622837) (lf 16711622837)) (node (lf 122610245001371) (lf 7010483405318030360596) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277151) (lf 936856480538820676) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 10671579287) (lf 8486421108292781178934) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244527) (lf 1130496976098770982) (lf 35738356244527) (lf 35738356244527)) (node (lf 53332690018385) (lf 7674755343157132083220) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 24740152582149) (lf 136351656796214) (lf 24740152582149) (lf 24740152582149)) (node (lf 15369412773) (lf 1117004871196311624) (lf 15369412773) (lf 15369412773)) (node (lf 117111747289221) (lf 1130514570432561222) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906676941) (lf 936849887898239002) (lf 15906676941) (lf 15906676941))) (node (node (lf 1204243) (lf 1026926278357811224) (lf 1204243) (lf 1204243)) (node (lf 95119232770189) (lf 16845766704) (lf 95119232770189) (lf 95119232770189)) (node (lf 981897982156300426) (lf 7231862342004387381256) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 25636487230) (lf 936838888352776228) (lf 25636487230) (lf 25636487230))) (node (node (lf 101715631349911) (lf 1117002670293975084) (lf 101715631349911) (lf 101715631349911)) (node (lf 12282388627) (lf 1130514567077117972) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579145) (lf 6272586616372495335436) (lf 132505178579145) (lf 132505178579145)) (node (lf 3260711) (lf 891817192172601406) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483101701) (lf 702645114081869848) (lf 2483101701) (lf 2483101701)) (node (lf 87045020344130017658339344) (lf 8265006138411358617658) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 864796144299327646) (lf 1130511270018580522) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 140752589553824) (lf 7453232285785140805654) (lf 140752589553824) (lf 140752589553824))) (node (node (lf 139271) (lf 105562445267008) (lf 139271) (lf 139271)) (node (lf 15503581351) (lf 1080973869248757832) (lf 15503581351) (lf 15503581351)) (node (lf 12027736546106405347334) (lf 1130534362313244752) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 110620845065368920025317422) (lf 7453223284083444187168) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10182728842672787832836) (lf 7379472334386467536924) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4228243495) (lf 1130496974085505032) (lf 4228243495) (lf 4228243495)) (node (lf 130306155323533) (lf 8191120055436793167880) (lf 130306155323533) (lf 130306155323533)) (node (lf 3285391) (lf 891803991590617126) (lf 3285391) (lf 3285391))) (node (node (lf 50029725442067) (lf 136351657132086) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015777091751) (lf 137998776336406) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916691) (lf 7305703363693911605260) (lf 14295916691) (lf 14295916691)) (node (lf 3440955) (lf 999910180299456586) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221798021) (lf 85771235967004) (lf 13221798021) (lf 13221798021)) (node (lf 7084274890716363292816) (lf 8265123232001670463546) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 141300197630113) (lf 1130517867491098672) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007367) (lf 7453367393773962166294) (lf 15504007367) (lf 15504007367))) (node (node (lf 1695889) (lf 1080983766665396314) (lf 1695889) (lf 1695889)) (node (lf 12416491657) (lf 136354878619750) (lf 12416491657) (lf 12416491657)) (node (lf 48933703852101) (lf 7305577260705321746440) (lf 48933703852101) (lf 48933703852101)) (node (lf 132507191877809) (lf 855771896036704288) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6641530511650192507012) (lf 8043645193033766928412) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416605713) (lf 87970325725196) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449731143) (lf 7305766411889671651336) (lf 7449731143) (lf 7449731143)) (node (lf 3293453) (lf 8781505956480817807402) (lf 3293453) (lf 3293453))) (node (node (lf 8043618171440365453450) (lf 119858847891546) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 101717107974297) (lf 1130517866014703642) (lf 101717107974297) (lf 101717107974297)) (node (lf 122059885166742) (lf 8191246158425383026700) (lf 122059885166742) (lf 122059885166742)) (node (lf 3293511) (lf 936853182003937342) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740205143287027277830) (lf 119858848161882) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15235080355) (lf 125358554218560) (lf 15235080355) (lf 15235080355)) (node (lf 15235342531) (lf 1130512370872401982) (lf 15235342531) (lf 15235342531)) (node (lf 1892553) (lf 7453205266386399789082) (lf 1892553) (lf 1892553))) (node (node (lf 2214731785) (lf 6862963498122637312024) (lf 2214731785) (lf 2214731785)) (node (lf 90068884532267570048622602) (lf 1080990369707851878) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 50033081294923) (lf 828747002958528520) (lf 50033081294923) (lf 50033081294923)) (node (lf 1728691) (lf 7453232293481722200100) (lf 1728691) (lf 1728691))) (node (node (lf 6715326495144419672198) (lf 1117019161894895644) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953460909) (lf 9395961868) (lf 12953460909) (lf 12953460909)) (node (lf 62127843434569) (lf 909801897425715208) (lf 62127843434569) (lf 62127843434569)) (node (lf 3424537) (lf 7674701315354766327856) (lf 3424537) (lf 3424537))) (node (node (lf 87971467526284) (lf 8264979114614571089974) (lf 87971467526284) (lf 87971467526284)) (node (lf 136902151184537) (lf 1130517866417356832) (lf 136902151184537) (lf 136902151184537)) (node (lf 1126020317460381850) (lf 7453232284685629177876) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3490145) (lf 8191291226307494019142) (lf 3490145) (lf 3490145)))))) (node (node (node (node (node (lf 548869) (lf 3441003) (lf 8781587038866296668234) (lf 548869)) (node (lf 6375612447) (lf 7379562420672666271798) (lf 6375612447) (lf 6375612447)) (node (lf 172627486793770) (lf 1130496975964553252) (lf 172627486793770) (lf 172627486793770)) (node (lf 6510338079) (lf 909828289731313684) (lf 6510338079) (lf 6510338079))) (node (node (lf 7379382255801213173892) (lf 16644472967) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1315075282931302404) (lf 8855419045659984740416) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 11953832472922519257092) (lf 12751405118) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16712081609) (lf 7305658335394219212826) (lf 16712081609) (lf 16712081609))) (node (node (lf 5436219409) (lf 6863008534118911098904) (lf 5436219409) (lf 5436219409)) (node (lf 783720904639398026) (lf 1080990361923174502) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 99739700883462732043010058) (lf 693629115311538184) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781943) (lf 7453277329477995986980) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619768329) (lf 136351522848812) (lf 18143619768329) (lf 18143619768329)) (node (lf 132503030833297) (lf 1130488178797658132) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192777) (lf 8781587002582412951560) (lf 62128917192777) (lf 62128917192777)) (node (lf 3293467) (lf 7453376415266868084784) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1597575) (lf 3408255) (lf 1597575) (lf 1597575)) (node (lf 14966841503) (lf 1008906379203444790) (lf 14966841503) (lf 14966841503)) (node (lf 34638576148511) (lf 1130512369261789222) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401457315872) (lf 7305604289999667413014) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 95118293082253) (lf 981886982677020730) (lf 95118293082253) (lf 95118293082253)) (node (lf 8412526040113556504708) (lf 981894677043822664) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8412634141899923931268) (lf 1130534361642156102) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129856929895) (lf 8781505947684724785178) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10403094675) (lf 8855355973274968883224) (lf 10403094675) (lf 10403094675)) (node (lf 1062946280693907596) (lf 16845979722) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 44535388921869) (lf 7231871349203642138632) (lf 44535388921869) (lf 44535388921869)) (node (lf 17248952545) (lf 891813892429758502) (lf 17248952545) (lf 17248952545))) (node (node (lf 101715631349897) (lf 8486484153190006341676) (lf 101715631349897) (lf 101715631349897)) (node (lf 99517816152213) (lf 1130491477466808342) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085524113) (lf 7305631306099873546252) (lf 123709085524113) (lf 123709085524113)) (node (lf 3260715) (lf 1071961177267748926) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483200005) (lf 116558434197528) (lf 2483200005) (lf 2483200005)) (node (lf 123705863954589) (lf 1116998273186922554) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738356162593) (lf 1130517867088445482) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 792716003695263766) (lf 15504007331) (lf 15504007331))) (node (node (lf 385035) (lf 136352864723016) (lf 385035) (lf 385035)) (node (lf 11208532105) (lf 1117015866581188684) (lf 11208532105) (lf 11208532105)) (node (lf 13893165251) (lf 5903588682303826657288) (lf 13893165251) (lf 13893165251)) (node (lf 1080995317645164718) (lf 7453277327278972731424) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 117110136283283) (lf 6863008536317934354460) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819243183) (lf 1130512367248523272) (lf 12819243183) (lf 12819243183)) (node (lf 1062962225558880396) (lf 7674638242969750470664) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3383707) (lf 936839987864404006) (lf 3383707) (lf 3383707))) (node (node (lf 85232590831888008332066826) (lf 136352328220736) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 100617327796375) (lf 1130494776270176282) (lf 100617327796375) (lf 100617327796375)) (node (lf 14698569875) (lf 891813890684928012) (lf 14698569875) (lf 14698569875)) (node (lf 3309887) (lf 7305793463174249873470) (lf 3309887) (lf 3309887)))) (node (node (node (lf 581639) (lf 837764098019508268) (lf 581639) (lf 581639)) (node (lf 8265006124671490523280) (lf 1008908578226700346) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1153027619828400288) (lf 138001998348358) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 127008828350631) (lf 8191246163922941165590) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433735) (lf 16644866187) (lf 1433735) (lf 1433735)) (node (lf 1450121) (lf 1117015867520712794) (lf 1450121) (lf 1450121)) (node (lf 13490512069) (lf 6051207670890045292552) (lf 13490512069) (lf 13490512069)) (node (lf 141303419117745) (lf 882793493800976416) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7822230220957885309060) (lf 900805694495195164) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11216124835161333678124) (lf 1130500272888872972) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 16040730831) (lf 8781505937789120135176) (lf 16040730831) (lf 16040730831)) (node (lf 3260687) (lf 891806190613872682) (lf 3260687) (lf 3260687))) (node (node (lf 15944730714125) (lf 15302295658) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416639129) (lf 1130494776672829472) (lf 12416639129) (lf 12416639129)) (node (lf 53332287234073) (lf 828744804740546580) (lf 53332287234073) (lf 53332287234073)) (node (lf 3342667) (lf 8781650082664010203198) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 286739) (lf 3375473) (lf 999913472794493008) (lf 286739)) (node (lf 4228112407) (lf 8265006136212335362102) (lf 4228112407) (lf 4228112407)) (node (lf 1126004372998078634) (lf 1130511269615927332) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101321435) (lf 7305793440084505690132) (lf 15101321435) (lf 15101321435))) (node (node (lf 352267) (lf 864791188308672523) (lf 352267) (lf 352267)) (node (lf 15369281699) (lf 1035933474525855808) (lf 15369281699) (lf 15369281699)) (node (lf 125907840311491) (lf 1130534361105285182) (lf 125907840311491) (lf 125907840311491)) (node (lf 1117024664420122824) (lf 7453250302382673575962) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 14026940557) (lf 7527109335172172431384) (lf 14026940557) (lf 14026940557)) (node (lf 1417261) (lf 16845438984) (lf 1417261) (lf 1417261)) (node (lf 113813212455107) (lf 7231844327605877866504) (lf 113813212455107) (lf 113813212455107)) (node (lf 2056379) (lf 7453340379872779288612) (lf 2056379) (lf 2056379))) (node (node (lf 48929945329673) (lf 7084387488397454164012) (lf 48929945329673) (lf 48929945329673)) (node (lf 8855301943827497320592) (lf 1130496974890811412) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 101553901350691461298487312) (lf 7010429357724455305228) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3244321) (lf 7674755358550294872112) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1335443) (lf 83571943604235) (lf 1335443) (lf 1335443)) (node (lf 53328528793629) (lf 1117019163639726134) (lf 53328528793629) (lf 53328528793629)) (node (lf 106115691405495) (lf 137999850078246) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025113761) (lf 7453205264187376533526) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 112711552966797) (lf 102261695397899) (lf 112711552966797) (lf 112711552966797)) (node (lf 10847144907794593103878) (lf 8855446071655795523656) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 43435608825923) (lf 1130525565817438282) (lf 43435608825923) (lf 43435608825923)) (node (lf 7584211047) (lf 891797394520850458) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013723795) (lf 1117015863091527704) (lf 12013723795) (lf 12013723795)) (node (lf 3288719403) (lf 1130480481410842632) (lf 3288719403) (lf 3288719403)) (node (lf 130306155323595) (lf 747672310840082440) (lf 130306155323595) (lf 130306155323595)) (node (lf 3162371) (lf 7453340380972290916390) (lf 3162371) (lf 3162371))) (node (node (lf 828746454143238280) (lf 1035922479409578028) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 828761849185206420) (lf 1130500273559961622) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8855378520966094717072) (lf 8781388846397831544844) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3244337) (lf 1071964475802632260) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000343173) (lf 1035911486239457304) (lf 10000343173) (lf 10000343173)) (node (lf 106113677893785) (lf 1117002671233499194) (lf 106113677893785) (lf 106113677893785)) (node (lf 175926222913568) (lf 1130534359763107882) (lf 175926222913568) (lf 175926222913568)) (node (lf 15906676933) (lf 909828289865531414) (lf 15906676933) (lf 15906676933))) (node (node (lf 647199) (lf 16644735115) (lf 647199) (lf 647199)) (node (lf 1450151) (lf 136354073313370) (lf 1450151) (lf 1450151)) (node (lf 1646665) (lf 7231754255613330292744) (lf 1646665) (lf 1646665)) (node (lf 202317723713616) (lf 891813892027105312) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 99516071190661) (lf 1116992773615435804) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040452267) (lf 137997836812296) (lf 16040452267) (lf 16040452267)) (node (lf 5436465223) (lf 891813890416492552) (lf 5436465223) (lf 5436465223)) (node (lf 3260681) (lf 7305703380186586021930) (lf 3260681) (lf 3260681))) (node (node (lf 120407194837147) (lf 136352865091656) (lf 120407194837147) (lf 120407194837147)) (node (lf 9076653869361651925158) (lf 138001058578458) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295793812) (lf 7453340366678639755276) (lf 14295793812) (lf 14295793812)) (node (lf 3522881) (lf 7453376422963449479230) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1630343) (lf 1035922481624170540) (lf 1630343) (lf 1630343)) (node (lf 2886000675) (lf 8855473085556978401338) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 138002669437008) (lf 5033746499) (lf 5033746499)) (node (lf 16175128805) (lf 8781559988681230073878) (lf 16175128805) (lf 16175128805))) (node (node (lf 1695919) (lf 131948912394247) (lf 1695919) (lf 1695919)) (node (lf 58827026571307) (lf 1080983764853407834) (lf 58827026571307) (lf 58827026571307)) (node (lf 13490512009) (lf 7305586267904576503816) (lf 13490512009) (lf 13490512009)) (node (lf 2023635) (lf 909815091565248544) (lf 2023635) (lf 2023635))) (node (node (lf 10256632912558071889926) (lf 1008922875233304604) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11216124835161333661712) (lf 1130507969470382092) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14966972615) (lf 882780299661443080) (lf 14966972615) (lf 14966972615)) (node (lf 3195157) (lf 999892582073565226) (lf 3195157) (lf 3195157))) (node (node (lf 88521223397517) (lf 16644472938) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288703129) (lf 104464342564896) (lf 106115288703129) (lf 106115288703129)) (node (lf 190221820583962) (lf 7305604288900155785236) (lf 190221820583962) (lf 190221820583962)) (node (lf 3342673) (lf 8191246189211708604484) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1106053) (lf 3539313) (lf 1106053) (lf 1106053)) (node (lf 10805829783) (lf 1116998272918487094) (lf 10805829783) (lf 10805829783)) (node (lf 9224227823600260169882) (lf 1130517866685792292) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967070879) (lf 7674737328758622568468) (lf 14967070879) (lf 14967070879))) (node (node (lf 1400971) (lf 100064618692662) (lf 1400971) (lf 1400971)) (node (lf 11611185285) (lf 136352327614528) (lf 11611185285) (lf 11611185285)) (node (lf 125908377215173) (lf 138001863344196) (lf 125908377215173) (lf 125908377215173)) (node (lf 16175177957) (lf 855785094605422618) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879587985) (lf 8855274908481676066840) (lf 11879587985) (lf 11879587985)) (node (lf 26941055082509) (lf 16845668388) (lf 26941055082509) (lf 26941055082509)) (node (lf 981897982156300482) (lf 720650713075810312) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 17181917420) (lf 891802892078989348) (lf 17181917420) (lf 17181917420))) (node (node (lf 84122774184073) (lf 8486340038001930223660) (lf 84122774184073) (lf 84122774184073)) (node (lf 12148170899) (lf 1130507970007253012) (lf 12148170899) (lf 12148170899)) (node (lf 132505178595533) (lf 7305586270103599759372) (lf 132505178595533) (lf 132505178595533)) (node (lf 3162407) (lf 936845485422542896) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1089541) (lf 123154362793995) (lf 1089541) (lf 1089541)) (node (lf 53330676293661) (lf 7527136375461634375738) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691372703) (lf 138001058709546) (lf 106115691372703) (lf 106115691372703)) (node (lf 123709957996704) (lf 738672808166719510) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 7527046286980976582794) (lf 981890281211904064) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282290339) (lf 136354744303688) (lf 12282290339) (lf 12282290339)) (node (lf 12027628456416746422278) (lf 138002668650576) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61030076833871) (lf 936833390794637338) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1220629) (lf 136349643259928) (lf 1220629) (lf 1220629)) (node (lf 3154468903) (lf 1130491476527284232) (lf 3154468903) (lf 3154468903)) (node (lf 130305886871693) (lf 7453250292487068925960) (lf 130305886871693) (lf 130305886871693)) (node (lf 3227907) (lf 882796792335859750) (lf 3227907) (lf 3227907))) (node (node (lf 32437673631771) (lf 136350985437228) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638307581975) (lf 1130512368188047382) (lf 34638307581975) (lf 34638307581975)) (node (lf 1745107) (lf 7453250294686092181516) (lf 1745107) (lf 1745107)) (node (lf 3424567) (lf 1071965575314260038) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221601413) (lf 864776894657298439) (lf 13221601413) (lf 13221601413)) (node (lf 106113677861009) (lf 981901279482298426) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691323553) (lf 1130512369932877872) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808136231) (lf 1071957876451164182) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187975) (lf 119853881704455) (lf 1187975) (lf 1187975)) (node (lf 12416589989) (lf 15302557802) (lf 12416589989) (lf 12416589989)) (node (lf 48933703852103) (lf 630578720528236552) (lf 48933703852103) (lf 48933703852103)) (node (lf 17248952559) (lf 999900283084193824) (lf 17248952559) (lf 17248952559))) (node (node (lf 117108525670533) (lf 8043618171436002656284) (lf 117108525670533) (lf 117108525670533)) (node (lf 8781505959783715651750) (lf 1130484879725854732) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6375989323) (lf 999900281473581064) (lf 6375989323) (lf 6375989323)) (node (lf 3195149) (lf 936849888971980842) (lf 3195149) (lf 3195149))) (node (node (lf 6862900449933387776138) (lf 15302557876) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9076653868811560468630) (lf 1130512368456482842) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16577716375) (lf 7453376395475658784780) (lf 16577716375) (lf 16577716375)) (node (lf 3211591) (lf 8781541996272953114686) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760533807327459983364) (lf 109963243511880) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15235063971) (lf 1117002671636152384) (lf 15235063971) (lf 15235063971)) (node (lf 15235326147) (lf 138004682702958) (lf 15235326147) (lf 15235326147)) (node (lf 16175128777) (lf 1071939182068957206) (lf 16175128777) (lf 16175128777))) (node (node (lf 2214731789) (lf 954848893110288408) (lf 2214731789) (lf 2214731789)) (node (lf 58827831861283) (lf 1080987063388291168) (lf 58827831861283) (lf 58827831861283)) (node (lf 14027399305) (lf 8191029983444245594120) (lf 14027399305) (lf 14027399305)) (node (lf 2056371) (lf 999887084515426336) (lf 2056371) (lf 2056371))) (node (node (lf 12282175639) (lf 136354743943196) (lf 12282175639) (lf 12282175639)) (node (lf 12953460911) (lf 1130514566540247052) (lf 12953460911) (lf 12953460911)) (node (lf 1712209) (lf 891787498916200456) (lf 1712209) (lf 1712209)) (node (lf 3227927) (lf 101166881636400) (lf 3227927) (lf 3227927))) (node (node (lf 87971467575444) (lf 7527109351664846848054) (lf 87971467575444) (lf 87971467575444)) (node (lf 136901614280857) (lf 1130512368859136032) (lf 136901614280857) (lf 136901614280857)) (node (lf 1126021967331868874) (lf 7305631310497920057364) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293535) (lf 999906875724726340) (lf 3293535) (lf 3293535))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 12819095707) (lf 918834386655871030) (lf 12819095707) (lf 12819095707)) (node (lf 4362592315) (lf 1130500274633703462) (lf 4362592315) (lf 4362592315)) (node (lf 53332690018337) (lf 909808494495481876) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 42334217805837) (lf 864793387331960839) (lf 42334217805837) (lf 42334217805837)) (node (lf 99517413499013) (lf 1008922878186094664) (lf 99517413499013) (lf 99517413499013)) (node (lf 125907840311429) (lf 1130517868967493702) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676909) (lf 101165405241370) (lf 15906676909) (lf 15906676909))) (node (node (lf 1543675923) (lf 864774698452910104) (lf 1543675923) (lf 1543675923)) (node (lf 97318390243469) (lf 2056376) (lf 97318390243469) (lf 97318390243469)) (node (lf 981896882577490058) (lf 7305649318299359805448) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 25636356158) (lf 999889283538681892) (lf 25636356158) (lf 25636356158))) (node (node (lf 101715094462601) (lf 8043699245025388494892) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550824099) (lf 1130517865612050452) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353741) (lf 7010456379322219577356) (lf 132506252353741) (lf 132506252353741)) (node (lf 3309863) (lf 909831590682116158) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630585349) (lf 774702707851493400) (lf 4630585349) (lf 4630585349)) (node (lf 87046200935750735069642768) (lf 1026926280639512634) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 864796144299262110) (lf 1130512369530224682) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504023779) (lf 747680007421476886) (lf 15504023779) (lf 15504023779))) (node (node (lf 253969) (lf 1080969472745799744) (lf 253969) (lf 253969)) (node (lf 15503646887) (lf 136352864485448) (lf 15503646887) (lf 15503646887)) (node (lf 12027736546106338197510) (lf 138003608223832) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 131957436235982) (lf 7453232291282698944544) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 99516071190675) (lf 8043555121041219354652) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468967) (lf 1130500272620437512) (lf 7449468967) (lf 7449468967)) (node (lf 130305886822541) (lf 828759097586614280) (lf 130305886822541) (lf 130305886822541)) (node (lf 3293443) (lf 8191246172719034187814) (lf 3293443) (lf 3293443))) (node (node (lf 50031738724379) (lf 981886985428484154) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015777091735) (lf 1130525562327777302) (lf 105015777091735) (lf 105015777091735)) (node (lf 1794259) (lf 7453277316283856453644) (lf 1794259) (lf 1794259)) (node (lf 3473723) (lf 114361558040656) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1105927) (lf 1080949681804935196) (lf 1105927) (lf 1105927)) (node (lf 8264866511433774596240) (lf 1026940574290886714) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 869299194036617376) (lf 138000521166896) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 16040911047) (lf 882787996242837526) (lf 16040911047) (lf 16040911047))) (node (node (lf 1302667) (lf 136354072715354) (lf 1302667) (lf 1302667)) (node (lf 1515685) (lf 16644735082) (lf 1515685) (lf 1515685)) (node (lf 44535120437257) (lf 7453151213295266594824) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177937) (lf 8191210140623480274976) (lf 16175177937) (lf 16175177937))) (node (node (lf 7822122132367603810436) (lf 1026926278626246684) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62126769446957) (lf 1130491476795719692) (lf 62126769446957) (lf 62126769446957)) (node (lf 7449862223) (lf 7453340364479616499720) (lf 7449862223) (lf 7449862223)) (node (lf 3326221) (lf 7305793452179133595690) (lf 3326221) (lf 3326221))) (node (node (lf 8043618172539877081226) (lf 136354073051226) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 136901614297269) (lf 137999044771866) (lf 136901614297269) (lf 136901614297269)) (node (lf 135254830104726) (lf 7674755338759085572108) (lf 135254830104726) (lf 135254830104726)) (node (lf 3342663) (lf 8191291221909447508030) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9731907717) (lf 123157383012448) (lf 9731907717) (lf 9731907717)) (node (lf 12013887651) (lf 136353670496320) (lf 12013887651) (lf 12013887651)) (node (lf 14161633475) (lf 111063425695806) (lf 14161633475) (lf 14161633475)) (node (lf 1974501) (lf 7674566195271317061658) (lf 1974501) (lf 1974501))) (node (node (lf 3288473609) (lf 774702705905336344) (lf 3288473609) (lf 3288473609)) (node (lf 90068884532267569981440010) (lf 136354878750822) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 50032947060803) (lf 7010456377123196321800) (lf 50032947060803) (lf 50032947060803)) (node (lf 1126035161941164210) (lf 7305676355290286866468) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1253401) (lf 136349911695388) (lf 1253401) (lf 1253401)) (node (lf 11879686289) (lf 137998105247756) (lf 11879686289) (lf 11879686289)) (node (lf 62128917192783) (lf 8191264170624869285896) (lf 62128917192783) (lf 62128917192783)) (node (lf 3162395) (lf 7305793455477668479024) (lf 3162395) (lf 3162395))) (node (node (lf 1302559) (lf 1026922981836144694) (lf 1302559) (lf 1302559)) (node (lf 16711622809) (lf 137999447425056) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 7453250299084138692628) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 8781587036667273412678) (lf 3514795) (lf 3514795)))))))
set_option maxRecDepth 524288 in
private def p47400 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4438786f70dd643dc22183e107a643ec1678466a1f743dc22290dd189e1c343878593132a26a417a886b10da21a449f808f0dea1bac22b8c63218a32f4818811901e2158c2f250f7888a4374627870d0e1e164c4ca89a905ea21b4434893f011e036c077834718c6430c87acc0321d7114c63b50e1a1e62f022c9d0dd0b26313a86fc45118ed43763878853812e43722c9d0e1088a437c875893f0e1a023c87a8cc30b26036c07080ef065a0d441a38c3318c6019487b4593811e1114035893f0e1e110c1da83bf079230cc032826f066e0ab43cb879b0e621ce43d5876510a6318c2c9836490a724fc1c484571806214c078854b0aca034c0828cbc90a7300c0498095170607e45f181e510a543d604790e1088a437c03590eb127e1c3c85e90f508860ed41df83c9186601941378337055a1e6c39c876501a603cc2c98457180603dc0828b83197a024c86780f117c615842f58cb28b2703cc222806b0e22318c23390c501f203fc65e8b8316a6024c026819b010e03c42c980b4a1eb42f438680e101de0cb41a88347219e30cc6318be300ca43342f590c501f243d465950f98a621472870d0e121bd43d628e8cbd0a622e0a86fd0eb127e1c3c5e090df087e0d3462790f3a1e642c608e81232161437e86f8cc31782018c875893f0e1a111487a80db01c203bc1968347069a318c627808f21ef430c8628c03206232f287ad0eb21db1c3c87b505b8132416a86fcbc100c643ac49f870f0e1a42f487680910bd62f8c04a81df21be047462790f3088a43d487bc44307c231da87ac0950e1a1c3c0ed893f01b603bc196834718c6430c8668c0301f207bc5c150f380c61c3c21d843f076a0cb41a88173186643c63bd826f055a43be3a0879ea1db17fc38686f50dd643a2875c70d0dea1bac1138223043e330c5f185eb21d332cc873d0850bc94396413880590422012871c79f01a61d043b450e18e1e429421d50cf8e1e1c3486750df8e1e43761a68308a1b740c4661493fa1ae300c49f8be304122f0463b90d98e1e0efc229843a927f435c60181ff018a02fc387870d012a076c0f681e103de2e8c5c1804101421d5c39a87ad21ae300c0ff80cd017e1c3c49f843f088a115c1b28c62a1af07fc387870d0402080c5f18bc121ab025486740c9819a0324868c26f055924fe0ff80cd01921c3c38680e101de0d441a3834d21a230cc6318c4f198609bc30c893f08760ed4156879d0e7a1de486a8be303be0474096812717822e8c0b781851981435610490d3a14a2f0249fc1ff019a031405f870d088a434c1b28be30f5608043988c030f42095417c81c1036e24fa869c70f0e1a076c0ef8255025a300c1018bc0a1a31c3c3868211041a2f045f190cf825a077a866c3652197034c864c7ab218f20743b050c58e1a041c1b287ab0e621d84069854d0a9e42ea861c70f0e1a040c1b287ab0f621cc439e87610f22034c85e8cc30c32186c12081e12182076c5f147e397c6300c86090bd011a1c3c38685eb1352265417a893f038e07e40fb87810f0a014c05a87350e7a148c3b187e30a0e034c2368105193614ec65e50c183c2078c0f28ba3170642fe02980b0a17b1c342ad85572177329c8428cb2a1731c3c07280e7088542de38790b581b2204e06d84428e8b1d1440950b388ce10fa858d0ad17c542be14e9082a15b1c3c38690ab812a077a854c6f50dd613342b785dea14f0ef463b50a5877e31da21ec6f50dd6178221dc43d01d610ea851c70f06aa1b24076843ea143124c2e4427b84f609f437f509f82ee0f4a0f5c1bf03d542761c883ac87cb1c0c39283e50e15426e82f80348f9716dc3e543f782960fda3e5c1590b951d1e3a387cb08950fde1c983f7075942660a681f6a12f16dc84ac14d0b95424e1c9815307594246387841108260e7c183437b871a0dec07846d58daa1c5a847c02f00621922846c34d0609422e1a5830690471a7424d85408b6b1c6c3678823104a203a2d5c5ab01ba16d2844c411082a025c139834d060d421e1d3812902b9421604c856908f21482841c3ed075542060ca907f824a057283ec65d0dfd41ee1b490798f2e41de40e87aa882b1c3c20a507581b2037430c507381ba03b412f507180de1c14266506f80d204440d08086a0db20343bc506b80de15a4834c4cd20cf197433186fea0cb0e4c1d5506384361862830c0e301d200d282fc27504ee1bfa2eec7050bba01bc2b484cca0bb02645a8905b8ad6148282cc111042e066c12e50578ae603c282ac6ed0df2177a2c7c54d0b1d18a63018628a0a7044410b819b04bd41462f490312071413e0ca904d824a057a133c0d701ca098a130c26701b20982825c62f209315942d95047896e162c822c7d5208720743f4504186921b1a2f1c5e30dde177281fc7110c7940f63198716a07718b438b5039969617ac5a850378e561c5a81ac5df0bba1c148195029813211cc81450338ac601bc2728471099940c610d862f205f159430c502d80d2158c27684cca05701a408a84f3010d40a629685610a31409e2e085c30dfa0eac812c2a5052600d2811c34f0611408613c8304a03f1a8438b45a78dfa1bbc1f382bf07a516662cc85a701e140764128822a03704cc0ec46ad8b7616f401a46ab8d561ab406946d386be1b4a80cc41b080d405e13c834b05812b1e2c18587158d) (q (ReplayFast.packedGroup 6 0x152c06950df8b2644a418d8c4f066e023c032870f044e330c85e80d30eca1ce43cd90d1076a437a870c59321b6318c88a8c030e1e03f45a990e1044643ac86fd0df087543ae37b86eb05c60f4a870c3470e1e0df421f50db8376306c619826b2252024c2c9830f0e261c3c1ac8325069a0c34017910117c6023486d90a70206300c8858c76a1b71c3c1a6912901260c3401291210a9642f407882271985429e19880650e1e034c8668765088a1ce421d879b076a0ab20ddd1290b260c3c387831d063e313c631808f065e06ec0ff8227044608646618bc1180642f4031810301a61d9439c879b214e30cc86690d3a1a21114858c3b50875429e0dd81ff2252164c18e8c4f011e0c7c631832f044e330c85e82231782018c10c8c030206034c3b087310f560c3c1b2870f088a429c21d41bba252164c18f8c63063a313c197808f061e1c4438790b103c2443c5f181bb06a2110c21f83bd079211142338bc1058e018c1048b5301fe436a0ddd0b103c2443c5f191290b260c746278c770376300c22990d91782082487941bba252164c18f8c6322662d4c07f831d189e30cc1378065216207848878be300aa448404980b3065e023c187870f21ae434c21d844506ca43143d58cbd0e6214ec298872f0f42326c65982f9007e11b40dd801490d321a43cb50db8e1a43148668cbd217a436a858d0f502fe44a48708c03225a2f8c87583b522662d4c0308593063e318c18e8c4f065e43dc39887730f2e434461983c9178242c489bc20902d543de87a817f21d644a42c9831f18c644cc5a980ff00c24384601831d189e0cbc187870f0dee1bac3a487ab00ea43dc1b2803b088a2e8c21f81a3226b0d441e950f5a1d60ed48948593063e318c8998b5301fe01848708c03063a313c19791210e1e43d421f825d06a207cc6198ba321a200ec3cb87310e9201d463b8183077e2f0287ad0e121e944b60f7910ea1d74384601870f21d610ea87bc06102fe065403a803b17454386870913316a543868948593063a313c8968351186609bc073831f18c60cbc047870f21a610ec22290f6a1a744a42c9831f18c60c74627826f065e0ed487090d2a2670b7463b513186ca41e4156512f903a1e5a896c22b2252164c18f87110e1e110c21f83e108cd44a689480df225944a65c18593224e445460180f701161c4c8948c4f065244b41138223043e330c5e08be32262061c897513180c642f486b910501a60cdc1618c32a25b164c89383470e1e44b2897c2d916a544b686f843ea257207c3c051299706164c8939115180603dc86b834701160c3c387870d06320c3460d802f0066010c8808be303ca02843aa87310efe44a421f80ed044e088c2908cc3178232cc09185eb038d44a62c990df224f1c4c38783270656025c1a69122a243164c389870f01aa036406d843f0706448419391258656448e139830ca243164c38780d901b610fc1c18c63088a42dc06e80d5061e1c4438680ab021e042c084851d197a300c2338b531966435c1de8061012230cc19890c4a08f148c38690850a6a14c46538c9b197a019c2a7846b09a24474661856b0c32186c823511f903a1f5288ec54f00ce083488dc0d30eca1ce488cc7d9096d445e40f8762a22b0864387834708ae10fa2c9c59318ed441609180632209444e387843f01e211142a5823d2223034c863878aa21f1c3c38690e9812a076a860d0c103ca024c5c150b98e221c3c21d8443068e119a436c6f70dd601ac03683d32171164e86e8c4f0e1e164c010802300d2035c07280e7215a2d4c21f910b17c6114460190c121d2318a2c9d0dd189e1c3c436910b1806164c631845108760ed41df83bd178230cc031826f066e0b5c17182ad18362d4c3cb803d01fa061c886c7310e9201d2885c70f0432114c21f4593a1ba313c2c9831118360c4c5c1805501260cbc436870f0e1a300c86b82dd16a643a40f080b101b242dc0ed83b5077e0ef45f18bc11866048c13790c2a1d3018408190d7065e023c87482270446087c6618bc117c642f40c391098246441e06991058eca440e39c877702d943a6197808f0e1e110c21f83bf077a11145e08c33030e09bc8745101843e42b2436c59321ba313c047870f01b60384075832d06a20d1c6198c6304de0c441898c1b1706015405881e110da10ec2228453180643dc16e8b52a1ef43a40bf818d030e2e8c5e090ed824a05f2874c10321ae019411e878b0f1e1e4439887390e7a1d843cb874d0f62034c157807d00ea0db432a84b30afa00fc6538cbd2066326a436c0db01c243746278593068e318c1888c1b06262e0c02a80b106a230cc137832d076a0efc5e082dd16a6438460181ef03e621b2870c065055a1e5c398874901fe435c8618187000601d2861c065030e05ac852c2ad127f1de4406879c90db2f8c091820900ca2e8c16e8b53030600ec07f886b82d601d43b98869903a1d223f1c81f0edd164e38785930fc621ac21d90a50b261f8c435893f21ba438462747e38e1a21b4434893f21ba313c37a86eb01b2089c111821f0432330c5e08be302461f8c874486b888a4374627870d0e1e164c4ca89a905ea21ac4368869127e023c37a86eb21ee43b406d80ef068e318c86290c3197a300c8188cc3217a433407c80ff17062d4c026819b21ff021c87ec4ed0bb543ee2918506a1ef) (ReplayFast.packedGroup 6 0x194388870f0dee1bac1a68309063a10fc221830d07c20ed400e802504d243d41e9846705d60ab40cd879f010e1d0426784f509de1f7462a8c5708d6195c25c518f8e1e02340478bcd186a4636856834d231700bc1865189a2fe0cfc03280d30eca1ce43cd9181205a460e62890f385be0ba4879518180ca1c3c15690d104d230d48bdc34d061940b638783b5205a10ea8a6c093219e45348bad12d17d504d60dd917f0196307c19f80650e1e1c348938b6721ba022c61a8135087645ec8c1918101a6110c07080ef219e2fac8ba8baf229a08448878c61230f095430c517584de0cfc032870d22f246145e68c57041a195c63082af206245d462e50cf8402080c5e690cf175d46168bc8bcd041a1754630518384de022c19f80650e1a1d8c3b287350e721e8c3cd82af0cae315c8428c5b0d220bec18a8c0905be31428bdc1350e1e10ec5b380f717d640b62298c50826b032c60f912721ba30d41378b67011606ec8bf833f00ca1c3437986eb076a0ab43cc879b0f3a1cd439c873d0f461d943bc917b18ba460409a902d01a619b407a9085167e316c170869118120c5417d5181811607fc10c80d301ee2faa816d17b18ba307c89390dd186a09bc19f8065076a0ab43ce873d0ef21e6c39c87650f321cd43f08b67011645fc38686f50dd604d406980f717d640c481685dea2ff1c342ac855d21fb316c8428c56a05b45e45e6806b224e437461a8b6701161c3437a86eb20620464630855f01a603d459f917d21fa10d4078802d205a176a87ec70d206245e437a86eb20b207ec02790fd20dd45f62af85610ac6316c62b869108de17ac28641358e1a04d48bc8bcd041a0804630903117d545ee60f912721ba30d4137833f00ca0ed4156879d0e7a1de43cd87390eca2d9c04580fb0aa6034c0ff813522f22f34106917518c145e604a90cea2eb1e7c3a087dd22d3154c03285d518be315c26b91398cae12f209ac1ff076a307c0328baf229a42b408e8127172205bc0c28c5e819706ec3878351026a449c8ba80cb03fe10fc22183e107920afc628871108ce11140ff80bf0676023c036870d16d60c4c43783650f561eb439887350f421d5c89c903102324544078910f03da15840f080a1000a010417d8691173944e60ff87130e221ba489c86cd177608241648bdd182e443c0f09168a27326c435a89b4819706ec8ba8135224e43741a8806d0e1e032c10c910b087e110c1e482bf18a22dac222870d062600242a585530abe21bc078811904b6186465c486f90e21ad443740cb86a21c4438780cb08ce10ec21f83b50792089c10f8c51011e2ec416a913881970cec047912721ba0d4438782c5077a0b4421d8443088a089c11180cb21e600245af8b5916c244f459750f397d6302459f913d175d0026047831301f20022065c70d019615642af855d21e645de8428ca4a2eb04d489390dd225145ce3bb816aa2e31c342a9855f188e40c4625516f823a048c8808bcaa2db2f5c8428bdaa2d701d4001816aa2ab041c2a9915486d70dac069516981f2010c8b3c0a122cb0d948b1c75722c3207c3d6515fa2b6034a8abd15701a5457640c877695232a5435a8a90a2b71ddc8acc8190ec944e65a08063066a03fc5f68bcf2272061c09191578ece41b6836816a826b0b2409a515581a61b341b5c76906d6454e3a087b2a2a3453c5f082111749453e104820d177d451e00384b880130cd43868365219a1eac004806300ce1cc45d68bb70f42421417d869117714426046808f179543de08380ff169904d61a880930b2601b40dd87130e221c3c37b86f5064a43dc884843f088611141de83c921ea119c078912d228a04d48a38c37176231445e7833b041202342a580930dea1bcc03190cd020e03fc6378b41009a15842b180b520c214ec2415149a292452c188914d979a08245d7514b979608245d65149975208245e2514798a2450e8a18c0aa28b024c0f990bea2870c4461b51418fc21422890c81d0ee544261a880930b2606ec0ff82270446087c10c9129011e0cec8908c0917522f145f28c190206157c884818718160b4459c513f812607840f180b100a62e2a890c1bb06a2024c2c991290676023c10c8223044e07fc8908beb175e31842af913d227e2cfa884c063221144fe1688c50a27b018c01e80fd030e44ee03a913381a6431e8638748a24306ec1a880930b2644a41368219043e088c11381ff01da1c4c192831105a644cc049870d017a040c083912117fa43e45fd51338676023c89987ab0e621d8489ccbb118e6018c2af80d2a2670cec049870d06d21b345d88c6f00c6448487c8c6aa2530b4c61b51218676023c38685590d2226a417d87a30e6a1d8c0698103178617ac60050f786a21c4438782b70876110c10c82d308cd43d6388870f01b2042c8594c0f981e2ce426a8c10a1e70cec0478c5b182a2fec65783110206157c86645938e1e43d20ddc7130e1e164c89480930376435c1a890f3064a43d613c830ca1e7435c8708c76a1d7195425f50e18e1e114486dc3bd0875435e0dd8c1b186609ac0328593061e1c4c38790db017e03340ff90d7180644546318325069a110c21f90df876a111489850db8376306c619826b00ca44a404991210b261c3c86d8c63068e0c6c627808f066e438486f8443087e0ed422882ad0f362064436876501e2))) (q (ReplayFast.packedGroup 6 0xc4c5b98b5b16f61b3426c897b21f22cba8e2c70d0dea1bac8e1d0310bb546c60478b6316b62e048d8846aa3570cd4387870d134e265c4d786a9232d04d60659199037602ec19a813512f2307461f8b3d0aba03fc8d58b65235216728e0c20103ca034c05191bd8ec220743aa51aba37a04d40658979167a30fc04991ab09b213546238c3d021e14ec8dfc057016946f609a80cb12f22cf461f9127235646a626d8c4892f31c3c04b834d061246a48934135817a088c03587110e1e04d404b834d06120c3421f8443224e00741df8109010e066c2334135817a032c8cc86eb0de619b41119179037602ec19a8713221230745e58c3f0aba04d408a90f912f20b841928c0704d60abc3cb87310f5646ec5b280f9062e0da28ddc093009a02c24bcc3350e261c341708325180e09ac157879b0e721d948d091bb0d5225e28ddc1b7037e034c1b089a6a3431c3c3548a6c92f71c3c3868aed14de06fc4bd50f980d64364043819b032e07da86cc04d009e07ea09ac1bb187e02f406586eb0de619b405d87130e221ba462386cd1576135c62440bd8196466437586f30cda088c8bc81bb01760cd438987110e1e1c3426780bd224e4374884813516ca30745e58c3f01f215742ce8b3d09ee1ba462386cd15da29bc0df919712f6469486c81f88b3b00e48678079055e1d2400987310faa12e209ac22322f202f489390dd2212133c06586eb0de619b40dd80bb066a1c348dd8135234243e404c85610a3a16748de8313136326bc35489b0a37b46645b18b73165e11ac2ae90cea377467408380f916f502f626780cb0dd61bcc336822322f202ec0dd80bd235244248d591bb21ee46728ddd0f9205b158481650f9866a1c348dc90f9020603fc59b8b35169641443488aeaa37315642ae8c9ca1f34664387870d21f2309c5eb8c9d08d61a443cd8a6d15d646de39c81c1235943e68db846b0f3e433c3a08b4b0fba43e28dbc70f0e1a2f1c615869108de29b457584b9038246d63ef91b381a61d0c3b550cf8f2e1e7c39887410e921f7486751ab819646a404991990dd61bcc336822322f206ec05d8335183a30fc59e855d01fe46ac08791b301de40b4621846f09721f543ee87310e821d243cf8079000a0aba8d9c22322f22f2c884806b0e1e110c07883b50aca0acc62591b18f3608348d7c739235b1d9406951ab8e261c4437491a6a353024c111870f069a0c24221831d077e0baa8d3d0f7066a1c3c3869109179630fc6238b3d0aba1b345768a6f0382451e06987610eca1cc439c87490fb2433e8a38078817b024c06586eb0de619b41119179037602ec3898711021202f48d084f70dd2433c8d151a5869a30da8cbc22322f21c3c21f8443088a0ed41b687ab0e621d843cb80d30566465a8d1c68d1615433e2679199066a1bd437586cd193e157486785daa343133c27b919ca33f1e7c3fc87dca33b466437586f30cda1c4c38886e92329466e3878b0714de0bc41b4519980ca019c6135195811e0cd4387870d232a154c3668b0715da29bc17883690f561cc43b0879701a611ac8cbc1c1178d46566168c9f08d615748cb40bd8212024c26780cb037602ec19a80bd0186040c083873d232a13dc6168c9f08d6465e3cf87410fba12f28cac22300d61c348678565206203c41a68be8a19f088c035870f188e30b464f834d088603c41da856b056632ac3cf846f0e821f7425c50b9855e2a9e134830c8e7b1bd437585da826b040c05e8335026a11ac5f390d9184111ae13782ae826b040c06180bd0f3e1d043ee813517ee43646334135899e12f205dc0cb0376307c032833f22fe04d486780bb01e61cf4035822308d630d41378aa7009a0ba485c8c5d020a2fac0cd8087099e4654157879f0e821f7427784bd18ad465632b84ef18ad43e623784b8a1730134137822322f22f34049833f21721e643cf87350e8243e43ee8c61232715948bf8065205a316c8c8c5d518ae463e32b9182a173088c035833f23020ed485c819b22fb13dc0434aa7983e088c2358c3504de45e45e680f301760cfc032870d167e03f40808beb18ba436481882eb18c2015487c87350f320abc32a865718ae4214275903318b6315434885eb154e138462f50f9812645fc3d187e122fa40b462d86910bd60bec285830f21e7148c05a502d81261c3487c473da19e03cc05f81350376032c60f833f00ca2ebc879846b186a09bc8c78b3f01fa2fac896902d179a0ab4091879d0e7a1de40b5817f030631445c8845303e609728c7c2e918a146261788a6ea1e7433c05f80bb037645fc0658c1f067e086487991858e221c3c37b86eb07a6119c21d518388de12fa867c1bb22fe032c60f833f219e07fc111821f04322f340469182a19f04d404980cb183e06ec8c7846b186a464407380ef219e45348c450cf84de45fc19f80650e1a45e45e690cf055e195432b8c57210a461462d80d30d221d8c39a87e10baa31842f5850d0d5e11a457791698d161332867d179179a45fc19f80650e1a1e6c3cf87390e821d943ee80d3219e08345f58c61206245a462e51918196307c0dd813508d630d41378093231e45fc19f80650e1e1c3437b86f30dd610fc22183e1076a21b487a83d3055a03c48bc879b179a1ce43b280d3041a31842b7856b0cda315c62d86570d2229b40e08aea88d7024c8bf8c1f067e) (q (ReplayFast.packedGroup 6 0xed486847538e1a2f1c5ed8657210a2f5a3a1c22f044645e488480bd0caa02ec06581bb0e261c4438685590d2225e45e380650cae2f5c2ea8be1134e0c3c1888313178a2d6c1708055166a03fc35787430dd22bbc301863515ed1d0e049806b09d6043c2b19033099a02d45ea84690a4600fc5ef850909c21f9c03c87430ea5269e1378065134d25e60658979163142ce3868103020e2f9c8188c2ca0a31d843d082fb05fa09b40e08c0501a60b8407f8b3a92f306ec05e865712f22c942ea8b2a95e31d843d080d303820bfa4d8cc9f0baa32e24d5cb730baa2e024d3c3350e1e0bec3d087a30e621cd43d5879921a20ed421d84450d5e0d9a4bcc0bd037608bc348870d0bd61abc577868915e108be1119179221202f40dd80bb066a032c387870d183a2f2c0328657187e42142ea822f1886312c2ac820d0bd6034c3b087630eca1cc439a87390f561f843cd8979055a265e1da843b088a1abc1b649798e1a195c61f90851886156400986b50a19181e087813580aa02c205ec22322f206ec05d833501961c3405e90850baa04d42778c1d18962f2c621855f012208bc03285d518961c3c106860701a643343b284450e7210ec3cd83b5056508be03580f30206041c07f80f917d2311c59e822f16c9181e11185d5189617ac106809100ca45e4187860701a603cc08380ff01f2311c59e8b65237613b487c4607861e0244032870f0ec61d9439a87390f021f843cd82b3055e0ed40078013216e110c0e3850701c20784291809f016e2d92277c70f012e0d34184897909de449c111806b0e261c44387804d02120b841748087064a066c1a690b2826b088c05e85d522f206ec05d8335019604d41b0869112f62f1c3038c3092f7023c032826f08d623be17d879911af207c3d146078376032c05d80bd044604d41b086910ab20bb404783350e261c3410685eb11ae26a419282df05c2181c06987650e7230843cd846a8c0f03fc5a04361811e088c2ea870d210a45e40358bdb185632bc106826f0abe429c0798103020e03fc07c8bfb19562d2c5bb822f833601342768086826b023c2ea870d210a45e419a830f06220c4c09a86cb0d9a0d7c1b0822f17b630ac657820d00ca11ac2af90e285ef45643cd422f8e1a156434882f70c0e019411788d68c0f156434882f7011e1c4438691b10126181c39c879b08d630b45e38c05021e158c2f5805509d60b7c2d98a85016223a612a84668c0f024c386876501a6083430382070c162f145ee8ae317862a1402a810f04aa02c217bc08f170230646188cb901260154032810f016a11ac291853b0f32326439a846d228104d62ea9179066a04d42ac86910d7a202c39c879b05ee30c4437c06508d50bde386886f0cf223a417b8aea90df1c344778aef05ef11ac117c5eb178d04d61898311061e023c2ea870d210a45e419a8b7717b630ac60a8caf00ca11ac02a855f041a1e643cd87350e721e043b2880b01a61af408382f11956024c386908522f22f6c19a810f016217540f08caf0abe083406981c5020604845fd9145173902f61119179037602ec06587130e221c3c37986eb0cda02f409a822f01260bdc1878311128221bc374867f021e40b457d869105e2327460a8a4b00aa0b8405a8b4b0a761354649494186220c3c0479199066a1c4438686cd23420d7c1b082f1151e2bac4a086b3021e40b44bd80d30382182c5e28be105be40c4233497b8126023c8cc87630eca1cd439c87e10f3611ac6138c2b180a11bc284805521e525060479199185a327c5ee846b0aba46dc3cd486f8e1e462458342f7845e04d404780cb23321bac379866d044645e40dd80bb066a1c4c38882f7178e09bc23587970f321cc439a87ab0f460bec3488bdb205a1ba45ee81070d9a466a17bc713026a0bb417b8325053208bc04780bd0196466437586f30cda06ec05d83350e2221bc3748941132e25ec3668c2d04de11ac3cc87350f461aa417d497b8126088c8bc83350e1e1c344bd8b0715da29bc05390f9015e1ae487b851d01de465a4cbc08f0e1e1c3465591b91856041c366826f214e2bb40e08a6e90df1c4c09a82ed05ee0c9414c822f011e02f406591990dd61bcc336822322f206ec05d8335021e40b44cb8941185609bc23587990e6a1e8c17d86a912f643e443749978e260bb41928299066a1b2c170886f12831a4457d486f98562d2c23580ff20f50bde1178135011e02f406586eb0de619b41119179017606ec38987110e1e1c344d38997135e26c417b86910d721ba4087902d18562f6c0e081bf214e250408180ff21f241445fd422f826a023c06591990dd61bcc336822322f206ec05d83350e261c44387870d224e46740fc91c3238a0c4c07c89a7132e26bc8d589b112820bdc07786e9037e21bc5e38bc3135608bc85351c5811e2d8c5ad8b5f08d6040c10090e290df1c3c386886f134e265c4d789b112821a442cf81bf0a3a2f6a8e1c70d0a96154c2af855d23722dcc64f8ca50132147418986190b3e26c28cec0bb03761c348e1919d0aa6157c2ae8c9f206232928e1c70d0dea1bac08380f923862dea8ced127026a023c06591990dd61bcc336822322f206ec05d83350e1e1c348ce80db01ba10fc8d5825b062618648d8519da24e04d405e80cb0dd61bcc336822322f202ec0dd87130e224714374919d1362) (ReplayFast.packedGroup 6 0x1482475c0990e1a40b42b0902916e2147404583170e6b148c05246bd80ca0cd43868bb917522ccc5db826b01fe157432b82af219e136426a8bbb20522ed21b1c979017a06ec05d833501961c3c38686f70dd6250421d83d306c61af45d58bb9210a0b7c5db8ba90cae0c444bd46bd819602ec05e897912820d8c176808f0dd61bdc387843b07a60ed40dd87130e1a1bcc03186bd013242143368735233a0b7c8858325180a03bc1888521135e00c44d3880ba2022f1a39ac0cb0dd61c340dd80bb12f21c3c4a0843b076a1bdc05e83d306c6018c35e908505da023c19a826f21a21e6439a87a305f60c44189919d05d20b7c10c8b6118222ce4896855d01fe45244cb46bd811e0cd4615826f21a21e6439a87a305f60c4416f8c1486c706ec3878b0706c6310c6158097069a0c24186822f087e0c3c1348bfb03fe089c10f8103195e2f6c2af808d214d0d8e031870f08760ed40dd83350e1a1bcc3758099210a19b48d280ef069a148460e8c3f0062157432b9101151e23ac159914b0f361ce43b2880b01a60d8c35e51a58e1a421438786f50dd6471c21f4b078e1e1c345dc8bad01320d34186843f006603b4290494192f202f4065870f0e1a25045838bb9175a02648e94b07928225e405e80bb019606ec387870d160e02648d28c1d23a70d34186822f0066461429083e123a303b422151a58dee1bac8e983d3234a47428e9c70d210a0264031833507c2114c8e880ef069a148461f8be9006211a42ae86570206080c88084bf0fb244248d751d18e1a421438786f50dd6110c8e3c2270bc92c1e3878c431856025c1a68309061a08bc187802f04d246145fd910107c2040c1018bdb0886023411390a70abe32ba4a0c979238e31ac06580bd238e461411780ef01c211140dd80bb0e1a1484018910118421bac379870d210a19b417687130e2225043748577205a40c48a88b07236e32942af8008960f0bb42ae800916d5250619a91d1176e195c583897b12820c4c5ac51d185da0cd46338bcf0aba195c1048009160e25ec4a08b6aa38f114c8ce51b78e1a0264842851d16e614c464f519d811e25e405e81bb01760cd4065870d233a30ac5d58be7210a13bc2ae8c26a33b02ec174914105be023c4bc80bd03760cd438690d306222ea460a91c7210a080c608855d132d450608180ff166d25e605d8979233a040c07f914108a646c28a0d19d228246dc13781bb0d2225e4032809101760cd4387843b076a0fa486887990e6a1e8c17d835d152d46760dd91b70d2246744bc91410ab2024405d8335132e07fc101820921a60c4418991c705be2f148968b60a3972a3c3578a90a38f0b7c5f250d384de019438782fb0f421e8c39887350f561e648698364a38b1c3c1fc83e70875265e03283350e1e034c3b087650e621ce43d5879b08d6265c86851b7a33a25e40dd8559012202ec19a91b721ba47145f491c705d22cf28e3c203227a471a8e2c1bb017602f40488559228225e48ce91b72396471486e916f00ca0cd4387821908a610ec1da91d1225a2d9418b91c6a3a302448a591cf81a61d948e6c7390eee05ca8e5d0dd01e6040c08380ff01f22fa46238b3d16ca08642298069034e01340438093016a47262cd8264a38b43748e48203229647145f451c9a14e09ac8e3c2df180d471686e821f215a049c5c7910f03c2019419a870f08a644b421d8b65076a010405087550eae1cc439a87970f5a0acc3578368a36f25e438991b723870b7c19251b7a24e024c187919d12f245040dd8559012202f405d80cb0e1e0d34186822f005e09a488091ab214e040c07f91b185d22cda8d5c20304122f0a8cec979228206ec2ac8091017a02ec065870f233a2eb404b834d06120c34117830f005e09a45d3910102062e9410090a6a33b024419a869104de0ba416f8b33175203fc188897b05f61abc8b0c7a322b345841b44979817a2ec406580bd230a08bc07782190e1e1bac37b83d3087625e410482110e1a2f3c8ac8c7292f3032c05e9185045e0d3438786eb0dee0f4c21d8445043206ec2ac80bb0e1a1bd461b800916d644b45e78979232f40c42ef49798376032c05e9185045e0d3461b86912282156404880bb066a1c4c38886e918de041c3668978a3130c445b0506f809e41ba8c3c03b00e9458e386820904222f1c6189159a30e443a8a0c0cb16311d0e19a84ef84060ba416f8b3b227a3012117c70f0dee1bac10c910b07a6110a05ec0cb03761c3c11180bd045e0d342778443077e319c32b8c2086c330ac32b8c9c845f02f411191790376032c884822f0e861d4c1b08c2b0d6a269a879d1630149432e40f8756a0a3432c1b449a7819602ec57b81bb0d5e269a57bc10701f230b48168b62934f06ec065870d210a309c2ae919901760cd43898711134e0da43d5873120a226a45779127205a1ba24d3c311180a0b7c61043618376032c1119179017a1d0c3a9822f221202ec38689a7210a0d84578c311182a0b7c63549a78376195c137806501760cd43878c9d134e2bc417d87a10f461cc439a87ab0f3243441da843b088a0d9c1b286cd01f2327c8168b7295e31ad40dd49a78376195c05d83350e261c44188831318222dcc170902d0dd2327c87b85530d9a1ad44bcc26f00ca1c3c3868aef14e22bc40e0873101a61eac3b2836d0e7211143cd843b0fcf)))) (q (q (ReplayFast.packedGroup 6 0x1fe429187690fca14242368bd50a762f74083842b01a5483616783ce937726ec906920f85be2f3a906cbc506222f34905c2e5179d26ee21489baa40f0bb422c912d12f22d9c18a8c08937745e420c86f70dd6107c4dd9207058a0f5c8fdd1fb1429481e8bc86f70dd61c441e88a1505b611824ddd1790dee1bac90383d1075626ea903c6f7240e0f6c8418a14a40f45e490389baa413085489652078dee1bac902c2d307ad480e8f88466a4030b8c16e8bcd06222f128bcc21d22f147f604a870d0e1e47f28ffc0950e1a1c3c01c803b16de2e5c8fec12703e207728fdc3e107da26ea8fcc355068e01128fbc6af037502ee10f871101762d9c1aa912d23eb0d8c23351f3843e45e437b86eb0e221c3c1ac804506aa0d8c221843f07a6119c89682c912f147c6085914496af061c0c18b89225a2d5a8f7c35523db159c8f5c6d90d8947a65e5869117b540e681c8b34a3bb16142808caa8c17152c2b685670ae6182c8668107197232ac2f58bdc8c1707043058be0a3ab048c27740c3a3ba0d64388870f008a0d54061843b0886086423340c3a1ba47741b38359008a0d5443686f70dd61c4438783b507a6088c21f844508ce030c8b7c5710f67197c36440c3a2f2442443991990f6603cc06180f9020e45bc8eb80e30ada159c2b990f7185a2dec5ee8cb91956327c868804d016a11bc2f5879f0a461fe43f28506a2df2d9462380930ace03c2439c32f066230723d9d19922f20d943d788190f361ecc3f690d118411fb68cc8c1d055a09ac1708c068f670d943d788190f361d348cc91090f660acc86882ad0caa2cf461f80050d8201e436c84d9188d1ece1b287b30ff21fb48cc8bc7184e2cec43986cb0d8a152c2b990cd041a30c2439d16f185a046436c856710e603c28b7c70d0a9e13648288591041a186c61885730c310d9e1ac804506aa1c4438791e5088a119c10c8443076a0afc1e486c10d921b2c36c85710ae60b2416a90f706ce0dbc3d788190e6e1ddc8b7832f23a945be0318c4b22de08440b951d580c60d5436485730ae215b404791d522a208448808ca516a23064657811d04da00f48f3c46f00290d9e87b8bad065e0d9c5dd8bb70f5e2ea459984d900ce206401e874d00f14796387843b057e428a398c55b0aae1cc28f1c70f04460efc22151e1821246ea8efc127220142fe06c80df217d2e1e8ef8b8716ae078c5ad4b8783d207945c351df97122f0c0f38b5e97172e2c0c08ba8a3bb474c8edc35506c6476607691d78d9219e436243638e1e0d8a8e3c06b0446471a8eac6c10d921b2c2a5836aa3a70d6402251cf97f6080c5dc51c7877e05f28d5c1a708a6044412e51a5a3562e941008ba6a34707fc5f4820104062f2c8bc8baca0db41b403287670f3a034c35d82b4a33b0bec88bc0d3222e1e8a8c4c81d0f4125e64bc918916c9466e0c38074a31b1c346219085187d429e04b834d0e1e0c24186830f04d2429a8c3c44506d94616386851d236e148c8b1c0390145452e13786570569452603290d10566195c61f4bb585ee43425b8c8190f352c1e5d68b8f167a2bde0c1816a951f03fc07c8b2e92f30c5c1898c0692831e3c405c8190e991d0e03291868e83186c12040898e1e0224046808f178e307410f918c8e731a4461547358e1a15642ae87319856421461344ef80c6473a05ec11d0246202a022c0cb03761c3c38680bb066a02f44bc804518562eac57b8099210a018c613855d0e621cd460e808f09de10ec1da873917ce442c0778521006244045e382090246473a39cc08f0aba1d0a277c045019625e461581bb017602f43988735183a023c3869085184e15745d5833508a613bc5f347318e1a4214613855d1756018c57b83350e1e1bdc37583d3230a10ec10c822f088a03bc1a69163183a00240478b6301a640b43b08c2d0e621b343d5836c808b02f40dd80bb066a032c387870d0dee1bac032804507a6461421d822f01c203bc1a68941210a1484018846908e6440439c8bb7176a2eb42ae865708d61e7c3a087dd0972134c5de4739a2121c34842844500ca0cd461b8c67179e09bc2ae865704120abc004879b16d61ce4816876518de269e08380d2928301144bc8c6a808b0b7c0224825904a1ee239ac0990e1e1c341a6830d006614840768363887e0f84221404580ca0d8c4bc80bd037602ec19a870d05d201148428bb9182a2d2c13580ff007a1cd44a083690d4e0abc3cb87310e9201d44cbc18b19592506032870f0f561ebc39887390f2e1d341568075076a061c21d845317f51cd6187831121ba310a022c2e912f206ec05d833501961c4c38886f30dd619b40228c1518222ce439a855d0cae25043748c170d9a13648d18aba92832ce460880650e1a40b48148b61181e1672022c1bb017625e40328335019609ac0228b4b06c246e464e80ff055e433c35ec4db195901160dd80bb017a25e435e83630d6a02ec39a826b01961bac379866d00ca06ec19a82af0f2e1cc43a48045168e00f403a818b194523ae23985488e6b03fc07c90f7205a2cba022c1bb0aba1e5c39887ab0eaa026405d870d11d62504816856120522cbc28e8b4501160c5c0228734928306ec05d83350e261c443748b4d0d9a0da48cd830f21ba2cf2475c7970e621d543a480990e1a00f4867807509b213540c388eb17fa3254885847301de) (q (ReplayFast.packedGroup 6 0xd9c1ad8bcd06c62f4c19980bb0dee1bac1da82bb178e0f3c1eb806507c2182c1a78be321462f0c1028447020622ec86687190aba2f842ea8bd6a1472f8c5e683330e1a270420f842b0e322f848188bdd117645524e0cbe3179a1c3438887130e1e1c645f0903117ba1ba44cdc6cd14e123be3878999083e266a305c065179644242ccc26f11de43421b3c36317a60d6c05d871113822f1c1b3859908c211941f0860a93832f4c43887110e1e164c51389c11332107c4cd83e108c1270638989c0944f2f4c389889713830c941628bce917b471452148978e1e48144cc459981760d6c43883630e220aa41b3844508c211941f083f90b3121c6389809701260c9c438460b8e1a085c10d824d174a2f841db8a250c06289a2ccc06506b62f341b18bd3066602ec3868599117a225c44c8a2520f61e5c40e87ab06ca03cc08380f117ba182c81889b597c626be38c8be0917b16641b1842917a516661ad836317a602ec389870f133222b450083b7174a05f4017830d23850d9e1b18bd30e1e0d9c521842514022f3c1ed89c086cf26d45e1836706c626bc0358bc706b62f345e980bb0dee1bac8e283cf07ce22f407980ff020e03e412e8265166a2f745ad90f90126166245ed1c5076a0ccc20f88bca0f70194387907a917b019438788bd06ca1ebc40c879b20f743441568aa7179526d61b18bc700ca0d6c5e68bd3066602ec3878205088e040c52188bb06ca433421487af0a9620643cd82b323ae1aec5f1436786c626bc1b38217178526be5e38bd30dee1bac3878ba507ae0edc8e28a0086cf07fc5e3806506b62f341b18bd3066602ec38686f70dd61c3c2238103148622ec54291c5219a0f5c304822517c10d8e1ad80bb0e1e47e40228363179a0d9c5e38065066226bc21d843f21460ed407682190caa1b145e182b30d96040c83d49af86b602ec1b18bcd06ce2f1c19880650186449c049804523f21c44387844523b621b487a84670432110c07883b50ada159c5ed8bdd0122041c869836517961ebc186881904d21e6c15643678186449c04991f90e26164c1b3898b858a0c921b1d1f90dee1bac387809522f2484c10f910106c600bc1e9830d06ce31421adc0bb0dee1bac387835b23f2262c8bc9213043e0d8c21f83d306fa0e2c15f89b50d8247dc4d7498b81760d6c387898b087647962288bce931702ec1ad91f913160df41c590dd136a2f2c1678bc7066e25ec32a86af0d82435a4c5c0bb06b647e437b86eb0e1e10fc111898b05ca0f4a4c5c70f23f210fc1138be104462e940ff80df222a2f0c16182cd23ca164c5e28b3503762f2c884855f067644f23f2c2cf07a50d6e1ad86f70dd61f945e9898b06fa4714172920ca40f0b941e7498b8fca2f4c1ad86f70dd6107c214899b13160f8490652058852262a8e2c429083e28523f2c2e522f20d6c37b86eb07a21f941be91c513151f9637b86eb07a20d6c3f28a15238b10a463247e586b6107c632435b8dee1bac387899906fa0dc4521835b241645e417283d124490d6e387843f043e471205dc6f70dd61c3c05d835b0fca47e490291792426087c1b1843f07a60e2c15f8a7114da1b048fb52058fca0d6c05d91c5979e44545e191f90e1e471417191e3243e24523f2c35b01761f949054a67884a2802457c2c3079d1f9637b86eb0e1e45e417283d114021f949108a428fcb1c3c45688b10e1a298c388871308c60ddc1c58389042a29c40ed912d01e20954533860318e615942b5854518de161452a435b81761bdc375870f0fca48548bc922906b6314c90288af1485481618789bb186a45e45d78c5324521c4438783e108ca280410a9207076e0b1460f435ba4521c3c1ad8a4307f629ca1add22922f21bdc375870f06b622be212920514010d6e1ae835b061e26ec8bc870f115e22ac5d98c3b24360c441898c23181a2dbc13782dd23fa0bfc5a18b970f4a47fc0c188190e9a01d2914d1790dee1bac388870f08c20f445219225940248862128c64a42b2f3c5e680bb0fca2f4c38788b1061e1c34388922101b603ac0779215178a0c4418b8bcb16b60c2c1a7801d17c602d4058871917c218649128a7106be290c913c25508c9489638887130b3e1ba290ac0bb0fca2f34910870f11620c3c16282dd166a03fc90a8bc701de2f4c5e683330e1e22bc4558bcb06ae09bc17f87a50f46206440f879b0f5a434423584250caa488e1b686cb0d7d488638780bb11620c3c1848bcb06220b7c5e252018d961b023f2c30f0e1e43748fc87e517962f3c8e2910b23c6480448a8bc3243f2e940c38b34962b088c1e947e5a3f20c3c86e821f23e60d8c62840bb861e1bdc375870f0fca43748fc8b15243e45e4909821f23e60f4c21f82cf017630d418a82c91811487e5e78b158fca47e41b1821f16291f963f28b20a43b319490dc2c5059630341888c52a43346dc64052179902156464749bb812a1c3c4dd521584e60c2a909c70f23f247ee10f84428fcb10a43f249bb86160c2401780eb21591f964dd8419061e1bdc37587110e1e107c8fd87e5012a45e41e88a1508c20ddc1848c368fcb0c3c3878bcb0fca025c908c269061547ee8fd83e107d22a5a3f2c30f0e1a1c3c5e5809706160c2400e803304e609e406d80ef065a0d0c1a78521178a2f1c5e68be317b60c5c03282ad012215645ad879f016a) (ReplayFast.packedGroup 6 0x1e7c3fc9238a53703ac06f870f21a20ab494ccaa717d14a5e030916b0ff21e7c156800f000a21aa949c8a1042a08840ff80eb01be01843879291067a4a5c9498c01030e45ac3fc879f21a20ab45538c4aa2d701843a8877b22d54a5e948833d114208540ff80eb00c203f407a8b5f23fa498c5c48be90306047c868893f02d54a4e948833d114207fc07680eb00c24a4c40687670f3a0ab4159800d0caa034c36492958abe42f2949d29111424a1c94942f785ee0aca949c21501da03ac38c925d18054a46450821f042a07fc03091ff17e203f40c380750e9220743b98170a51f1b6c601528d8e1a1c3c20f89faa5172fec8428bf6a50f1de40ff8061030e05c2942c1e1047d49fe40687c4a4f707fc06f80610e1a1c3c0c3816b047a047493f48a1a4f6085410f917900c21c443878ba7176603f419e928508ca49e4223921b0852228290dd179042a2e9c10f8bb3088e08845df928103fe03ac0698761103a1eac1b686cb24354a168bc8221177e4a0410f8bb3067a08545d380fd036a02ec0ff80ed01d6037c030870d0e1e4a0c0698761103a1d549428b5900724a1c91a8b85024e07740f080a30142148c187851d13762ee45d685270d224a265dd90a317814a1e8bc928516b200e41108bbf2502087c5d9833d042a2e9c07e81ff00c203ac941913aa21b44343b05285a2f208845df9281043e2ecc19e8215174e03f40ff806101d64a0c0698761103a1d248fe8b850076063403a5283811e022c5d6926316b14a0638685570ab62ee48428bb6a4f7085410f80eb01be0184386870f076e47fc5f880fd030e01d43a4874b103a207c3b087730eae49ec0638331066e314c61d89bb24c60c341878b6f005e028493fc1e103b949ee10f821517e2061c0ff806124f62e5c08f816ca4fb155c069527b843e08545f880fd0442322c0ff80ed01be0184386870f23fa049c5b781dd0116078406985570aa2156c8c28c80a4f3314c1db8baea4ef1c3c1a391faa4eb048c104808f080a0edc0e2924722ba1e0a939c60b148549c63b482f924df1fe43d451238e1e302461a8097224549b61df8a66a4d749ac5f1431984e60c62935c405189d1f1e105808d0f8d49a61398326a4cf04948e352658f921f7a931c0930e1e0c6c18452618a961cd4619925f8692497636d86c48f8f10b40e287c70ff21e1a92dd1bd01a549663b180d2a41303f407a8be724122d8a92bc121023e2f1c8bc8baaa4ab30d42028c52a1b71c3c86d5253812e48a2928c1e103ca0c7c5b543198e1e025c18c830aa46b060c91a524f928208f2869d15921a5492e03080f5249549360c18b92a497028403b924990161d62923c12302d54916387821f068e10fa921c08f05f1481690280d2a48342b409381fca47f063c0c58b84a47b0d0c18652298e1e48a291dd1790dee1bac0d491df07a148e63b4875d01a615442ab855b230a2fea410c8270f7720843dd523780c203f4101823d02d645743c74b57901a1e9a0edc0950e1a1c3c0ed90ad024e07f404d917916ae2e1491ac18d174d1d7e3e4875ea4670284918c7a9245f1fe43ae431f8126043418f8134a45b44545e6522b84b218f28d9d1b30fdd48a613c834b0619489626a8bd4a4431ea400a921f8ff21cfa90dd17901da08843628bbf242b1c645e052138dea176a863c0d3218e01da906d111048148164068766a2b345645d38191166545660c58189166d434e5de8bff030e2d3a851c6dd0d89299e38784510875225e41387f190421fc23dcc4eb0b5d1d1e3a387b890e31da4069459397a645e45d94367a22a449a1b1cbb106b745e45e740bb8e1a1c3c05d835b06c621c41b39179112e314c5d9806314ce2fc410190d301d603b41108c8b22b230ec1868593006609cc6118521181a0cc464080910aae428a8acc103011e0cbc8ac8c8f0d8a1b24365865520a225ec2ad8c230cd231f28acc55f2419434e8bc88971766299c5f8820300c6314c438870d0e1e077c0ed802f0062049c0fe90d3187645649028c8f241a152c2ac852119014836197808f0206034c3b18c65103e1e8c16982fb04de308a902c6eb0dea475c8fbc57323b715c42f2515998a630ec197808f020603bc8ed8353184625ec137865505f61afc3d186cb22b1476e1ab915585a63192869d1791766080c386870f13760c3418e80af01de0cb41a78c0d0a3a323c64080910ab2428e89e8c6520ef0ba45a14a6790e2225c8bc8bb300c6314c386870f042a077c0ed912d005e00c409381e116de2e5c04580f9008202843ab8755103e20743b187ad0f42299c18680ef065a0d3c2908369191e32043668559190a034c81882111915299e5b7808b18a630ec19782fb04de09b46118a27981a262e1628c64917b0c3461d4897a2f21c4438988bd1316225c45d846108ca085489689c185be0caa4c5c8710dee1bac38983d707a20aec2c982c507c20c9447748bd90e21bdc3758713088a23bc30583d707a20aec2c9898a8c17111438788bc86cf0d8c3878bd30c160d9c22288bda38a299a1b3c0bb06c62f4c305889706b62f3419987110e2622ec2308367179644245138325178e0b741378b3505f603fc44cc7a120ee0d921b3c71106b60d8c5e9860b117611941b38bcd01760d2c1a78bc717c601944e083330e1a10a4215871911322f848aa903117b922ee38788bc8c17))) (q (q (ReplayFast.packedGroup 6 0x308a20ec1c522061e0a154c18701fa09c40ff806105520ac45e3808d248e1dcc3bc881d101a1d243b3841d01a621ac6029183807a01d2435c0fd01b2037c0308075006e00e45b1831f0162307c18e88728cd300e48c1441d8e6230c41138c23088e498460f42b1830e03f413881ff242a10745e682b1178a0c643348bca8563061c07e827103fe03b4075806104d64a5c8b5833f0ff22f8c3cf82b0883b07fc90a841d030e03f403092470ee620743a4886b16ce00e403a5215830e03f4198929690d701840c381ff248e1de4406879d0ee620743a480fd01da03ac435929700ea0cfc002803d22e60ac615892098caa1b228c1c1e5014145ce6278319183521ae0c381ff01fa19a619b929685530aa4115827103f21076030818703fe10749238773103a1d243bc880d0f3a061c07e81ff01da03ac030929700ea0cc419b833f000a00f489182b124c619543648c4e883b061c07e827103fe03ac94b8331066e2f349318bca855308ac13881f903c2061c07e816903fe03b406f80610e1a2f1c0468123248e1dcc3bc8777103a203440c87490ece1e0c0e281c7055230ac842851d205a14d46138c2d184a136401f8076855302340ff86f70dd617ac618822707ae308c305841d0a06034a138c1ff01da03ac06f870d0e1e087c11082150552485413886692412308c6188be725064a8460e89bb061a0c3c017803303ba14840f08c2b012221ac2238c1f250e498c4068b630eb60282435c1872506482411e92370f22495c4068b8d0eb647f40508b628cd308848bc925324f621ac875866890d71c3437586f5011e02448738c428cd3494c1389215042a088410f917903fe01844358c3b17d203f40c3866901a61d948c18819000645ca334d25301da03ac37586f5068219a46275183a42a08549298be9030e03f4886486ba42a085410f917903fe037c030870d0e1e460c4359235030e2fb45f892a717120ce401c812701a607743b081e1103a1d540508313253921ae8c18271242a087c0ff806110d6000c8ff816b0672457a435d18304e248540ff80df00c21c34387929103ba04744355183842a01c407e914101ea460c5f55291842a01c49529291043e4a9495481ff2557018489d52a986720cbc62952a58442087c8bc81ff01da03ac03086eb0dea4a948c1910d01a60ce419d8c8f0cd31b2433485e4a21b018488652a796be47f45c45183836a02ec10a80ed01d603f40808bfd16be40b48c18bfaa54b07840da80bb03fe018407a92a505de44ea952c0f504e248540ff806101421d6440c877702e149ee9298271242a0854110821f03fe01846458c01189603f40478339254a034c3b08765103a20643c5877724f6111c63982cb18c14a9692982211896023c90a82151802061c07680eb01be1c3438792a5195e42142908ca5006211cc2a7855d03ba326465c8cc303c200fc26a902d0d8a2e0436e924b06263182138d21505520854110821f03fe03b407580e501be018438683b504e230c46458c0124a603f40c38c4b18e6023c19c82c5183200f489e80750e9220743ea92a5195e42142908ca5006611a423982c11932195426a84baa54b03b407585550ab2329466192a38cd21b22210c691195d09c690a82a9042a087c0ff80ed01d6037c030870d0e1e09c49048c2317ce061c3989283254230744dd830d061e00bc01981dd0a42078461580910842207c3ab80a116c6498c60f844706664332210c7630f1a034c210823ca5430aa49418731242a08545f38187043e308c90481ff00c2023c19c913aa50700e401d8b6323fa2e32398c70d0e6109c613890eb8abe486c85e4271a42a085410f806104e21f5440e874921d600f494192a117e14a0e875803d04e21f5440e874924a6485410a806125062fa4950c0fd23354a7e1a08c4ea50709c43ec88190eca08540ff806100e2023c19c928301a603f48a0929d85962faa8c1c6912146300a875c2710fb220643b28215043e07fc030929d058a460c6068be5011e0ce4875529d84e21f6440c876524a6085410f81ff186e0b240478c0d2507018419c8bed21d703f40694c0f888e0db2138c27121d60b2407680df00c201c43868c15210a1484608846908e6303c25b5183a4a630dc1628c06a1d7018410f83b504e243ac9299183225143ae07680eb01ca037c3868c81210a148463e803308d243ac1605183811e485410a81ff067244f41698bec84e3494c90a81b50176085410f81ff012209c43488c3b17d20d0461b82c5227a301a138c3b500c24a0c138865523064a4c3348c11058a319a949cc1b058a31da138c0ed01d6039416086c904e2306a941c09124a6485410a821f03fe03b407592930d92024492980610caa460c3348c7d17ee4a0c61f5293991e300c6279283867244f2940c4d5097148568bc8221177e087c5d982a91756486c90a52398c42164290dc0ed01d6228633086c885530854110821f22f207fc0758061114248e45d38bb3177e03f419e928105524a0c069876510321e6c447c0eb01be1c3c86882ad154e2eb2154d179043e48e45d9833d042a2e9c07e88a10dee1bac15483d700c21c442328baf088e223c90d5239842a01c49499239252303f48a08beaa473228410a822122f207fc07680df00c21c343879291067a4a5c91a8187171230048fe812716be077404581e12536) (ReplayFast.packedGroup 6 0x1c3c186830900660c3c29090cd0ab232ba956c30f06114a6607680eb0d921b1432a86cb21cf4a64159507b867a09c407680eb01be283483d8797103a1eac38c8be30d8a1b2c9618bcd01fe0db2004c27121ce2f4c0008bf1011222f40b480eb256e4ab43ad80612562319400492c1191e4b0c93c80ff25754b0e07680eb24b94b06632827117a6023445e816903fe157c95e82e524f14afe3488c3aa57b0cfc03080ff01a61d843b2881d10321eac3cd836d055e1b2c3538655239500261388bd3011a22f40ff80d901d6037c030870f048a116493c80ff06624aec647855f219a0c3c1848c3b00120c445b7813518194aee19880ed01d61b2436286550d960abc94cd07906d9439e075816900021d6c044827101da08bc5e190e725320cc419b833f17d62fa460190dd070a1b1294cc0ed01d6037c030870f17da11445f580ff250e300c36486c50caa1b2c1b687af10321e6c157846b25314ae61868be8a50f1a94022475b80024a1c3ad92b78436089c5f852b5899a133c03c52b1917a048c0ff806125624ace95782aca56303b407580df0e1e0cc419b833f18a630ec64792b10611439e044800102d203b4075870f045e10ec1da90e706620cdc19f8beb17d2300c86e92b187021b12957c79f0ff21dec0b952ad991608bc6005287811200040b4827100c21bdc3758419067a0edc1eb860b10d628340469105250e318407f928d83fe03b4075928d05661e7c3fc876901a61ae48eb8cc2a51b03b407586550d6a1b24661528785ca31ca92bc08d067a03ac06f80610e1e10140df8c4b061a0c249318269061e2e0415680f500720284917d22f0f3d44161db833d220949461378405061e0be2882c21b21cf048c0ff806102e61de4406879d253528365f0821b178521ae2ff875b82d202f637586f50bbd0226000816904e203ac38686f70dd61bd45e38be7045e086c1eb8c23186202f404482a9884a4a3205ec00117ce086c618873101d605a41178c230dee1bac1eb8271178e02340ff80ed01be0184386870f017a30cc36286cb05523074186830900660c3c2908c2b0bd60ac41c28c1f01fe0ccc1b542b18e1a1c3c506842914750aa60008be7043630c40758169045e308c1388bc70e1a1bac38786f5080a0aa40448a3a855303ac0b4800117ce08bc611833901da02f461986c50d96086c6188731048a0aa460f845918410aa61388bc7011a07fc06c80df00c203fc1b5830f06260c445b18135180902f60008be7043630c40758169045e1c6461140898bd6439c6154001855221ac00082b101120ed45338c2081130ac4154886b0002089c6188731017a02241388bc7030e03f40ff80ed01d6018492392370ee61de40f2881d101a2d8c3c5876724c6090c0698c1d0c420cec61690a318650ac6435822701da03ac02286c902d21bac37a865f0bc900060c380fd00c200043c788190e9a1ddc03a818703fe0184001816c80030ac4113818701fa07fc0308243047a07843ad87730ef2207440687490f561d9c3ce8075006e00040028039007e49446308621220949460ff80ed01b203ac06f833106ca0db406982af061e1b2c35880b10d8a2e0a882c0d901be2d9c62a927b18b91d6e0ff80fd030e090c113827100c21d6c5f0861f17bd1d6e0ff812302d90ac615883b5044e061c07e827103fe01845338bcf18e6048c3ad8c0b253a460a3adc271179e02340c380fd03fe03b406f80610632494461b823d220a0cdc3c880d3101a15442ab855b0eb64614635518380c2460a435c2a9030e03f413881ff00c221ac92b9215250e2f4c6298123248e48dc3b981e103ca20748b18b6f0e9201dc18f803d18194a1e0ff886b24ae061c07e833d252d495e43582710552061c07e81ff01d601845e38c230246491c92b92370eee2d8c0f081e310322e343e190bf250e307419c92a1880a10b2435c2a910d62c62881d1030f494a1e187806124c60c7460f8c05066600f41b2807524c3202c3d7525784e22f1c04682a9030e03f40ff80eb01be018438781e5047a10743c88405101a30743ad8309061e00e4050441d8246023420e486b84e2061c07e81ff00c20edc5e9812310d60784930823c90d709c41db8bd3011a03f40b481ff01b2037c0309163250e32149508037007200f401f8b6f181a31e405880b3063e0c3c29a927919020cc42a690cc8553061c07e816904e207fc06c80df00c21c3c22282a9076a10ec43583b717a6023492b9163250e32149508037007200f401f8b6f181a31e4059831f0a6a49e464083310a9a4a96899807ca54309c45e98123030e03f40ff806125414a1e8b1827117a6048c0c380fd03fe018494392a180ee4a763a4881d0ee605b2943c0d901be00dc01c803f16de49ec63c48bd81d6037c387826904de22f28b1c4cf250e32148b18c7925231384644528789c632228b1c27117a6048c046818701fa07fc07680d900c205b43b9881d0eaa1e2c943823f0c3616b4291853b22c62dba943c0d901be078c0f28b9716de014c93dc53b0165495e138870f076a10ec1db8bd30246061c07e81ff00c2078492b823f24c3440c3c75257845609c40fc870f076a10ec1db8bd30246061c0ff806102da1dcc40e874924ae3224267861b01da03643118c8509c216b429d8c78a4af061c07e923580c201f2435c4450e1e0aa41da843b084a)) (q (ReplayFast.packedGroup 6 0x19a45438a45152a0bc46278bcb18761c640e181bf0852312c1128bad1287061c91b4669a4a6111c90e8c3a883b000492980ed01d605a436280cb111e1c44115846504e207fc03087130cd2111c20e8bd3013607940fc8327128519a6884870f06d6291454a86b924d6323a20ec0ed088e323c20e85530ab2157490c441d84e20004929910903fe018482841698456000492987110e2619a40b480cb08ca223c20e82c9064943ae0c3924691df46e465385551965107636582710002494c88481ff00c210740c38191227e3124477831121d544fe645822517651076365822b04e20004929910903fe0184958928d227e089404d803903f2107418988ef17a62ecc8b181e5249523be3878447131623bc1b586b917c5107613882250002494c0ff8061179630ec5d681e5088e048c20e8429246d4ac6030803d00ea1d3440c87af06d2303c1888c3aa27f0004929827103fe0364030928d044a4ac45d48c0d178a2d8489f8c07080a1072958c2c900014a663b080d2a1d700048758225251b30641628c72a20b40b464050eb830e2ea41628bb0931f001403c498b888e10144c74669800243ac36582710002494c88481ff00c205a4065888f01a619a43b0881d0f56303c4c5488fa5520ccc61d466981a641443b0881d0f56303c61d8311181905a690d800080134324069400184e207fc07680eb00c200240b48223042e19a436286cb111e00045e38be7184630c4398808d01fa034c3b0881d0f5644146078c1ea20b4b0c334400181d619a40b482170012037c030870f0002441460080fd2586318422392bb04d209bc1868c4aa20b223c07680eb0cd21b2432a8169042e09c40ff80df00c21c343879105178603f48b6928d061a00cc1348521011202445ed528da2122f2c945c26f011145b638685570ab645b2882c88f01da03ac33486c90caa1b140b4821703fe0184386808d220a4a0494480890aae156c945528981fe04045f586dd17f94a0607580df0e1e09a413792b8a20b03f40468001111e03b407586690d8a1b2c0ff806125864a0488280d3088e4326864836ca50303b407586c901be1c3c2ab855b2366111c95d826904de0c348c651b38cbe315a882c2710cd24a240468169042e1a9407680eb0d8a4a0444781ff00c246cc8825289a5862f32940d28f17d5441607680eb0cd21b1436586c92586197c36c8c5718ba188426c8590917b101452e4001911e03b407586690d9219540b482170446002400081ff00c2164c5f888bd1916023407e808921831c342ab855b1902421463e488f81da03ac33486c502d2088c06f870f21820cf419883371876223c62950c181da03ac33486c502d2088c06f870f18460ce41998c1d183e223e1c083088cd305a411186690d6f1adc19f834118451ade619833d191d19a63348169042e088c004827103fe03ac06f80610e1e1adc6198be31806323c66190bd011a034c3b0881d0e92223c627830d04e6306c8c181911981223e1388be3011a07fc03090bd01a61d8c40f87a30f0203b406c80df0e1a101413782f9061e43040e281c90022000c2f58cb3210a14742908ca70a4611cc8e08c9b17061354816911d19791ade334816904460024138870d0d6e30c46458be1111e312c20291050ab215748bbd177195d44164478c4b04de09c45f0808d03fe03b406f80610e1a034c3b18765103e20643d187d905fe1a4465790850a42329423484730cae41ee9408c98911f09c45f0808d03fe03b407580e501be0184386870f061a00cc13482730a423064657803d0ab2022406986550cae1d84652881d10d71d2495a47c38e3230ea3adc65708d51ade0b482230e322c82114c70d0e1e08a45f846ab8d22298a334c169042e088c004827101d61c3438780fd01fe03d40808bc317e230046018beb16be2ff4931902d17d208a65fd84050d2217ac5314169801202f2044d0e3055d00260008225044e2ecc10d8ba700122ec422382e5175d00260008225175605a41388ba5011a089c5d9833d04362e9c07e86f70dd60f5c0ff80ed01d601843868009055e195411486c9175e2f0432b8bb7210a2ee42ac80d30ec21d8c40e881f0eaa1e8c0448bad080a1a4417f422982d209c45d2808d174e03f45d981ff00c21c441ac846511764aec5e086b7257905a607580df0e1e09a4137830d175900260308001044a089c5d98271174a2eac10d8ba701fa0024046833d0dee1bac1eb81ff01da03ac388879f0f2e1fe440e87690f5605a493c846506da22ec36586ab0d8a2f020b4c2250002086c5d380fd04e22e940468bab044e2ecc19e81ff00c21e7c3fc876901a61e6c40c87a50eba03b40758089175a09bc20282ff0d7249745e0408984e208945d2808d04362e9c07e80eb01be1c3c1849263061e19a45ac4009811a0cf40ff80ed01d6037c386870f111e1e7c3cb879b0ff2207440c87690f561f0c069842d080a2eb4186830900660c3c290836517722ebc2ac854d2511000637b86eb02d20004044875b001210641eb928d076e41ec0b4910510d608a292bc70d0ab215749454229883209c4387822918e6318422c82b124ae27ca946c00101121d6c00483b702d21bdc375841907ae41ec19e806101fe4a644359105251a330a882c3b7220a41ea946c08d067a1c3c9588c4b080a4a3450052b183fe03b407580df0e1a) (ReplayFast.packedGroup 6 0x4a3417992b523de1c3c035928d05e64ad41aa8001087e478c2f5870d0e264ac404c856d0a3a148407886c508e60e3487a854885e701ac94685eb038606fc0e0808d00c21c342ad92e912ce15dc2b391ef220a320407a803901321474290852308d2028c3ac87571032207c39b8763002a0bcc06949678bd601ac94692e90e1a1c4c95880990ada1474290846908e6152404d8967065a0d5496d910492cf1c4c2f592b101321c342b6851d0a4211cc2a4846900d6000436280f10d920434054867712ce32148f190f492cf06fc26c92db05ea259a958cc8106aa4ac2974c06b00021c34974856723d6310c61d80990a3a0d5436285a38b4603c2974c06b00021c3438992e9013215b428e92e30a4230ec239835523c61524078810d21e94ba66218c81069a4ac68f18c6aa51b17ac0e0808d00021c4c3878405251a4ac404b9229069e0c24186826904e64b8c64e92e10ac64b9e36280f10dba4b96087832aa5c71c3c04b834f061a00cc386856d0a414b860308c9d195630ac2b881010aa20cf496fc6c925bb1954044528d880a17ac0df81c1011a0004030870d0ab608a490c85770232159c8f58c432442026428e80f5007203c429180a3065a496a90cc55b0bd60234000870d0e2609c404c856d0a3a1484019846908e61524946810b25b603c41a78c4684e301843878c431956025c914834f020209c2114c55b0bd60234030870d243215dc2b391eb18862fa491080990a3a03f401c852323820cb419982290d8947ae2b3834f23d548662ad85eb011a000438687130e1e486404c856d0a3a1484019846908e6152404d928d25b648841a7830ca5b7023488ec10109b24472946c70f065a0ccc078830d021a30d290cc0610e1e2fec6218cab01fa025c914834f04e30c3426c8c2b04e60cf460a816981a600f4946400181d603b4138816901fe03d40808001179a2d6c5ee902d2146486296cc6c52546315c36e8c9e8003000410d821701794b5e5c0902d19714a265c1902d197944166458c8516de17ac882522198962d9462385eb205a310a114cc350dba311a000c16901fe03f40008beb045243845f6422982d203f407a8b5f02022ff48168bfb0002494c5f4928918061a44386870f17e208a4202846d14c62fcc27f853b14a908a60b480fd01ea2d7c0808bfd205a2fec000925317d24a24601869101fe2fac060827122122fc41148405180208945d3812324420b0c5f2522180c200f4136922105fd4a260b480fd01da03ac94486c4a5ab2f04647812325a710140e552d1994e2fdc477855303ca46da967cbb3177229cc28652cda1c230da965d253186d108638c8420a5931dac06952c7977e17ac5dc52c5978215645dc52c1a4a630fc95192b6a57b4af419c833b18fa4a8c64752bda4a630ec61f92a323714aee3d288190eee487295cc8190e6d4ade8c68559189d4a7e8dc929ea1771c3485d52b58e1a31f464590850bd63202958d18d0bd6312a94fcc3b0676323a949c0d3251b1d8440e874900f149ee291851ca44b060c0b6521d80c2061c0b6416980020b3c0b4521b80c244fa90cc00124a609c48eac0bb23d22f8a286c6910a19472e06c80df24f546e619c929ea27f44fc06951718bfe458e25691478dd61bd42f2513f8ec220743a48061217b00fc26a8078a0f714846214a87a1c231ca4a9c1e512a529ce19c84050022004c0e5850505fd05a60b4800105a631420b4c001243605a22afc061228d10768da84bc82d300040658b21083a000492980cb111e05a4138910903fe0184388870f20f6157c0698a870eca2f0c5f484651032101452187d90d2229ca2afc5590abd2a1e10d81690002032c929888f083a41ec138910903fe01840698761103a1eac38c8c4b18e60b145438c18a0f709c40009253221207fc0308c03189e086c66190bd01a61d8440e87ab25262a1e1888364883b000492980cb111e05a4138910903fe03b406f80610e1a2c8420e8be3180649ac10b821b1782330c09190bd01a61d8c3b2881f10321e043ec81cb0bd632cc8428521194e11a423984b709aa326a20ec06104e200040b480cb24a6223c590910903fe107454386910abe034c3b288190fb229ca54ac46908e6489425b4a738abe03b406f80610e1a1c6435a8a7304362fec842852117ee11a423984b909aa2fca539c0ed01be01843868caf210a1484652846908e641ea2afc70d24ae157c5394a8797d2086c38c8c4a883b44240ff80bb0c160ed420e8be922e2085c334d1d5175910760ff80d901be1c342028719083a19a43d1881f0ec6034c92b8a738aba086c8bb4a27a10a32ba334c70f05fa0d7c538868914e510762ac80d30ec6207c3c087a30fc20bfc17e8013001e0c3c1898509038a148c0f080b7162105a600080ed01d605a436280cb083a111c8aa441d82d2000407680eb0d8a032c388822b08ca10743349253111e09c488481ff00c21c34389870f150e289c5f18c4f24d6262c51d8a43064e43348628503197a40b46594a2784e20004929910903fe01845134a8784e20004929910903fe01846478a278d664332334c00124a619a461d8311144d19a61af80ed01d61b14000925304e21c3c3348a43117649ac15f91ca8cd303b407586c50002494c3548c4f06224a4a20ec7110456000407680eb02d21b14065846524a609c4386870f083a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b241a78c4884e3310c8f58270a61f15cc92f52d7824644e61db84ee950f330c543833b0aba0234030826f1933195c044455f9932023410584050abd326607a810125ad157e661833b19321c348428ca50aba026403080d30ec220743aa913918c2157c9868cb9205a158497f8b80a61b1c44389870f0aee1b3437486b514e144e638690851932330c652855d06760184069876510321f641678cc3194a15740309139186132663869085194a135426c8c99205232e2985c66d2613195c53652638686498a543cc31150e032a8dfc0010e1e0d1c8df843ea60f0bfc00781c48387070c595530590321f648c753038cae12fa27fd2eb014213fc980c1bd00294bfe18992fea3cf0264030870d09b2479c353858d0a4612dc234851ea5ff49ec97552fd807a01e297dd11d222a2ff297ccc7d087e114463352f780021c3c909cc23242610fa97ac3b50885447604c870d22394bce23992f1821a152288ec5610236447429052ef85ca31da976c44307921792909c4511841323e0dd8c8e83871bac38681c3210a484a85ec061194e42f464d52eb80720292435c6570abd070e2f5886b25de17ac0e192da90d7070c2f58cb3252a0834046800100c21c3c4358c4306761c646408443076a259c069876510321ddc3cd92ed25d5259e07e80ff12ce2fea976d2ed01954ad62b1873c90d7070c2f58cb3252a083404692f1256a21aa978c0ff01ea316c9318b76a5df47e464052ed8792445496390eb17f54bae19d80010e1e30ac38c8c8108860ed4974486b80c21c3c04b9229061a30ac012803304d209cc19f8c1501a600f43b08089103a19544358360a5d3018486852db8e3232ca95ac0e901c6070c2f58cb3252a0834046800100c21c3c914830d185600bc1348273067e3054069803d0ec21d9440e88190e921e6c03a82ad02fe0ed40be8443258e0edc64052b190161e922d1c0990ada1c3429080270b461b120e1c1c3165541e61b6907921a14a362a6806108de4a32949c061251b136425c5219a1a21e5c86791e3903a19543d591050d8146fe2288c72a35f0c3c8df513f80c21c3c914830d186209cc19e81691831430e32a82298db21afa0e1c2290aee070c1a7835306920cb407780e10bd60834046870d227e421428e902d0a5a148423491e325161b6403086bf0caa46bc8618c26a35f01842ad91af24314a2e07f80f516cd486603087d90f3612e426a846b1849478e2f5820d011a0184910918d187a03d401c855b243144fe1a7835306920cb407780611886316c61580ff0db2430e13786bf0caa1824044422983860d5419680ef01c217ac3868229256a3204642852108d24b6a114c1c306a60d2419680ef01c217ac106808d00c21c341148b27210a1474290852308d211cc86186550d7e1b2c8f18c5d193e325407f855b227d486626a9292a3c7083404680610202154496d80d319221d8426f881d21eb1fa42c650c3841a02348618c5d193e325407f855b09aa157a861c20d011a0184080855125b64a2c613422983860d3c07385eb041a08a21c6c70d0719070e0e191d68cc300043878443076a316c330832f185608bc13790c317f5263e1bd845110d9070e0e185eb0dd61bd42b8856d256217924b3d11518b5070e8f681c2871b026429080270b450bce3878097061a009494641c3a1ea0bcc19c91e30bd608340e1808d00c24b1c65581230202154406987610ec61d9440e881f10321d243f487810f461f643cd81c5071a1b2432a9219193a4a8c61583b704de0ad21c6ccab0202038c06e8571193a13644c7896705f10bce2f5820d011a1c34179838d013215b40138520a3c717ac0e180010e261c3c03591e30ace1b1436e928d0b46310c62d92e701e2024c5bb83270626219a973cc5b1886106438887130e1e04640878bfb08ca4b965bb832725c30c4c4c545a38e1a02642d1851ca51b1c4c387809706120c34078827325c9478e03581c3071a0ce487a85eb041a02340308cab02021544069876510321f643cd91e30d92195490c8c9d254611ac61552198aa2479e03084d90979478e04685eb1956040410680610aa2034c3b288190fb21d8c40f87a30f021d8440e87e90e92038c06e8571193a13644c782f912ce071483dc011096d263e030898e92cf0784389830f12ce02c405b80570a81259e655855116ee027c301858a871b17ac106808d05e64b8c114d18d243208a2179c70f1956310c2a8809724520c34138826925c1070e0e081bf03860bcc4b3907b01ce0d541c68c8aa0f72efc000870f20f6322c221843f076a11144a18c01221631ca882c6cb06d941ee3878405071a312c01280210619259e0df81c1011a01844b3907b0aee478c196834906aa0d3c8828c3b2182314c07a80390626496c050511d804e03c283dc967011a1c34389907b013215b428e852108d211cc2a4809b23c60cb41aa9105223a4ad28f1d07b21eb15b48eb507b92ce17ac17981c3037e000438792c719020d54221843f076a11144a18bfb221631aa4b3c5eb0e1a1c3c202928d004a008401380e701d20c3483d42f38386070403582f3071a322c1aa91e318e50e3604680010e261c3c2028c4b012e48a41a7830925c60c346188caf04d209cc19e8c19007a0e3465c856725cd0e3603081010a9a022406986550ec61b2440f85710e66479c65242f380d6) (q (ReplayFast.packedGroup 6 0x315c8188bf708ca4cfe2238a4295e31b14364859f0cbe327a4cbc70d0002152c30c861b0416018425685550a9e23bc35e8cab206247b45fd8cad0692064462d844700fa2504121458f96260ce410581c3011a018406987630eca207c40c87810f461f843bb8af10b1e142464e85d51772048c4cb816c8b1f2bc45898339011a082c03080d30eca20643bb81c3164e4cf499092fd0b1e4b5c64e85d517714cf60309331024605b40c58cc0a5bf0d1492e458f8e1a070c0008b270c32186c5898339011a082c03080d30eca20643cd87770ec6207c3d18761103a1fa420284190bfe1c4438792fd04de0bfc28092d726624b7c99986bf0d96163c99c90310b3e119451b933b884a434299cc9b117754cce03092dca5bf0d2496f5331994e17545e052d78416023496b52df964e106400086f70dd61c3c96f8ca700de175498083d717820edc44652df80c24b7a593c56f0ae6329a578cb1306720234105806101a61d8c40f87e10f461e045788509164d4c0e0308b11800e01e2284c4050672082c046870f14e61a4428482ff11620bf4291800f04da0c3c0e281e1013e2c4458b805501712bc60e18af1260632cc994c57326414c0e5898339011a082c03080d30eca20643ec8763103e1e8c3c08a7326620d4c9814af1a6522c4c19c808d041601840698763103e1e8c20293331856316c1378af105f14cce5898339011a082c03080d30eca20643ec8763103e1e8c3c082ed0832070c5398c2521e646a41ab84b7097e136c32a86bf0db232da998cb1306720234105806101a61d9440c87d90ec6207c3d18781038629cc61291a8a653070c994930f19654ca65898339011a082c03080d30eca20643ec8763103e1e8c3c081c314e630948d4834926074c9c25b51a980c243cc25b84bf09b619543648cc0a1e715942b98cbc984b01849814b138416070c046870d0e1e2c4c27d8099210a15ac28e85210a4600cc2398c2512b64b8c186830b06860c3c8d490bb18ae32442a9803f236e43cc99851a98e1a42142ae854f19364a2485e803f249202924adc0990e1a15ac29084730002186428e84fb083206d4388918d187a15742a784d5189e311c81685a32062166c5b281f906922fa423281e5186a111c4ad4c258e1a15ac04c852108e611a40138033210a1064030870f235248a4971830d0d6e0d0c06987610eca207440c87490fb242f46129333184d309603084b7097e135432b8c24a3531c34000856b0c32186c04c852108e611a428e852309f601848c68c3d235213543ea87d9103a20643f487650b16034c623832d0b4646e2589c20b03860004386931126522c4c2ae88ef0aa6156495b806f0baa32ac04b9229258a40c439a83b717f6485462d834326012c4e99483410416070c046806101a61d9440c87d90eee2c4c9298c43265e4cde61f85d5175a048c0b6818b18914cbe929846f23514c0e26c84b6a35301848d484b696274ca41a0820b03864c4c27f93030386082c1a0808d00c2034c3b288190eee2c4c97ec061184e17545d5812302da062c6174b13812e0d0403080d30eca20643cd87770ec220743d584190dee1bac387932f01ce4ccc2ea83d7266a4bf4185830f06ca0da430586a705660edc58952fd8eca20643cd8761103a1d24030803304d209cc15782ad0caa0edc8548ba9099e4bf299ac06124f2317c5d7818b02e14cce04b876510321e6c3b0881d0f561d241a0800100c21c3c62b9331061e0c2c017826904e60ab460883b5076e460c5db817f02f94cc61a0870d06ca0da422386cd17ee40c464f532f812e000438687110e261c3c184830d004a09cc1958b250ade186407882f3021618f2981c341011a082c03080d30eca20643cd87d9095a2d846158361055e004c25f4b61811a0184069876510321f642378b61260612da996c0970ec220743a480610e1e0c341398c05007a01e4981c4db185d2d86237806101a61d9440c87d9260513fe04b808d00c2034c0e180010e1e0d0c18c926306120c34187802504d22d8498084ff19394c0638687110ade1864078811b022e18f227fc763103e1ccc3b0881d0eaa02340308c1116e600f427f4b61811a01840698763103e1ccc3b0881d0eaa2d8401e8c1518562d8c2379300982b018464c4b618ec6207c3998761103a1d540468061182a2d84237803926034c04050531386820234105806101a61d9440c87d9188630749958c3f0baa4c4a995c061231d4ca60e1931108321c3437b86eb0e1e313c6598097245230cc99488ef0a9a140c2ea8cbd07ae2f04818860b02460edc6018a01037e250a994cc4f012e48a461984190d6e082c046806101a61d9440c87d9264a329c2ea92d717814c962379325264f136c660532580c212da991c76510321e6c3b0881d0e92313c04b92291866106435b800100c21c3c8b9834304d6460c18682ad02fe009401783b5076e05f45e053118ae64c44990c35311414c462b9820b261e4c5c988931b0baa1ecc60e8c49175a4c7e0c5931d876e4a5a98dd319193a30fc2a691eb193d4c662aa854f188647ac655531786660cf460f53118ae6082c046806101a61d9440c87d90f364c4498a8c3f21720d3c90453158ae6082c04685d50f663074989d2d717591ece1a787b2a17301843878c27187e025c1a790b8a62315cc030827108de12fc25b865509b6) (ReplayFast.packedGroup 6 0x18497b846908de4d141b086bd09794d163869343813214829a0c70f065a0cec19f86b7087e30746168451012e046c97cc86d01e14bde2ae8061096e12fc26d8657185d484e0de84ff24be323c2ae870d0386000430c861b011a018426c92f70a2e484c32b92f918460cec88a80d304022f9a909c06109fe070c38680010c32186c0de84ad24be323c26c92f70a2e157437586f30cda023490991a0a5f312b4386870f06c2195c04c8521183a00cc91e51a18aba4684822c4bd208a164228bc55d095a1c343b08765103a20643f487d90b1612dc25e852308d2145c1b052f789b206f425684ff24be323c2ae86eb0de619b438681c30002186430d808d00c211bc25b87d50fb2207440c87e90eca16448ca92138382034c196833f25ed465636586af14dd13fe0de81c30ade15cc27f8c7d008a0004077870f037a070c2b792f909ff06f40e185730aca13fc6428045000203bc38781bd0386159427f8c85087e114463744ff837a070c2b9921309fe032c59044ff838615cc2b287110e26484c37481bd191e13fc19d84d90ad615bc2a5808d036a018437986eb0e1e19b48ca86912656034c0e08a6f0d5e29c28cac06118b60d848ca532b8eca20643ec92f589b201849445213859e484a966c0d30eca20643ec84d9251311bc25b5213837a070c27f856b01de000438792892426320421f845118d5484e0e185730dd615bc379866d037a323c07780010e1e1a44536865724254a260de81c30ae6323c27f833b0ad6152c077808d0002018438781c101a61d9440c87d90f364bdc1378657251a0ad497a8c8089ff070c2b981bd09fe4a2492980cb18754a260e185730aca1c4438984ff0dd213640de8c8f0ad615bc2a580ef01c606d437986eb0e1e19b452a8309061e2d840e08a6f234f195c9868c1e94df1c3c8d08a6e96c33094046806116c2316c3669050984b0cd419f8c1e94ab01840388c35183a195c8d344ff837a13fc92992cd187513fe0de81c30ae6323c2b5856f0aca152c07780e3011a000403086f30dd619b46128a5514a613fc9318c3b183a445419f932b234646d227fc1bd16de13fc88a820116bd294e389809b0a4e15145294a558e1e310c1b08c810612468421f838514dd294e3878a550d6a294a612c1bd0a9603bc04680010e1e07040df8c25115a13fc9318c3b087e114461b44ff837a070c2b98c8f0ad6152c5b284ff16c530960de81c30ae6323c2b5854b188630ac27fc33f09fd22b601c846f0a4e028c3ac88190fb230920dec1c300021c3437b86eb0e1e10640de80f301fa03fc07a8101195a325c2029185012622b452592a3236e4a248188bfb17ee2f9c2ea925f07ae2e9c601930b876e4bc63488a00a513292c20c85ff0dee1bac3878cab13624ce461683d7076e497c50086911979292e2b2856f193d22b60e181bd01fa03d40809185012603fc6568c97080a03cc00080710e1a1bcc375870f095a22b4951925f208e4a24336902d0a3a30b429a86570b1e13e452552a380da0d1407848ad838615ac45651858e1a2dec8188b5ea08f12b438686f30dd61c3c92f866d196e40c45fd8c0317ce1a449844cb7995632f434884fc995b1c345f5903118b9325e3868b1320622fa49318b5e96272dec9318c4695e3313c9318b82915b06f408080f501fe070c2b2857321e632ac62e8b7b24c6311c2028691059e13f2284c7810f461f8428444fd895a1bcc375870f261630b20dec4fd037a22b24a9c553264242ea456c70d210a2c920dec1bd038613f42b58b13080a0ce42ae854f115a4c84397c0990e1a15ac290847308d200c401380010c32147420282ed08321c44389870f24be1cbc81690310b3e166c193846512a6163c526899106be28d24a9c1b503f21c3c62a8b6717d613544a9472f867202340008061185a3254137803f09aa01e43a4881d0e5e1e5c00a90d10242048c1da8b9f177605f40cc8c6e915b026438681c30ad6148423980010c32147404681b50e1e326c8239289197a1354818859b180607e44a941bd8e1a070c00084fd0ad6186430d80990a4211cc234851d0a46421458983390416023403080d30ec21d9440e88190eaa1fa43ec8777115a324401f81bd25fa245462b8af1236e0c4c0524af189be162a48ac0990e1a148423980270a3a1c4c1a2911d25e203c20dec4fd01321c340e1856b0a4211cc84280010c321474291846916260ce4046820b00c2034c3b0881d0fd21d9440c87d9115a324401f8763103e1ccc3aa861b04de00540de91851946138c2c548ad80c212dc2c7c4db09aa325a27ecb13080a082c0e1808d00020184386858f0a96186430d899709fa327403785d5177232b4091818b02da1dcc3bb881d10321e2c3c181c5115a22c46598553195640c45fd824303ca111c5bb8c5b01260d1498048b186a64a8a456cbb906724c7461544fd83862c4c2c789970e1a00042a586190c36101419c820b011a01c438785590a9a13f42818a55115a22c448a8af111de4cf465e85d50ee61de4818859f0b4220744068c0321a629c4078878b0f4e0d1412182fd06be318a578c35315e12456387870d0002152c30c84190dee1bac48a925f11de4cc461985d5076e0f5c5004915883217fc38686f70dd61c4438793410baa0f5c3058a4308ca096481889152672062c65b534188321c34388870f193e))) (q (ReplayFast.packedGroup 6 0x44fc2718719197d46163b1881f0f461e04105808d21764c8c5399184a4a330c48d0c719186544fe38690850ec6207c3f090e7230a1c64105854b01de038c0dc808d227d46163b1881f0fc21e04105854b01ba038c0dc808d21764c8c28384050a46149429381c919362e0c0f08057016544fe89f8caf0a1a312a873c761103a1d24981504788b2097281fcca50e32329a45ec20b0a9603bc071808d0e1e15b42b88c9d184e0cf406987610ec6207440f87550f021e8c3f087df0a0e001c53987eb987e498c1848b73061e02923efc33d01ba038c04685230a4a149c6488b7324c6015c61f925101690cd604680610a9e136419a925f0d6e1fac645820d0fbd1fae19a925f0d6e13642a7808d00c2082c3efc0d30eca20643ec841c8ebf30749318b6289ff15dc388863b03721c343878cc318064c8c31088bc883b12b425b84bd08d211bc9a2836119650cd626c854f011a018419a8c8b1846083427f8c8f0d6e195c20e44ff81de153c0dc808d00c215b4640846f09fe4a3436dc6550db61b0227fc7d70fb2207c40c87e10eca141c0698527066e0e365b7926318750cd62a784ad0aee0234030820b066a1adc2ba80d30eca20643ec8763103e1e043b0881d0fd21d2410580dd01c613642a781b9011a0004030870d096e12f423480070022147c03b81cb038e148c0bf840503c2162c991861b0466195c12f8be6866b15b410580ef01c613642a7808d00c21c3c0e180d306720cf41388c1d08de498c18484b716c60c3c3ef85270ebe4baa0e1c0610ec61d9440f88190f021f6425b81bd841606e4046801108de072c20282708373000438781c3037a06e407980fd01fe03d408084bb195a46141a39115087e024c5fe84510aca4be20dcc4ff071a0cd40dc83511142032a0dcc335071a494c0dc84ff037a1c3463e8c53210a22c444792170fd50cd61c683350e1a070c00084ff0c3206f40da80710e1e0d1427e904721c2110c1e4903f0236434c0d892a3012621140fc81bf1079411e1ac84ff03720e3419a834525b2000448a81bd242e439a1c6c38d208e468494351f58f16090a8d0d047066a06e40e1800109fe06f40da86f70dd61c3c27e8c95068e046c21f844308a221b41e980f10baa05dc0498bf719462dcc0fc819103ca20f2823c38d0d4a06e40de870d18fa411c8429216871b0cd40dc81c309fe06f4647925f071a24f46168c5d0662145a49ecc8f06aa0004387843f0e1a1c4481891f4871b070c0de84ff0e1a000430c833524be06e430d808d00e2308c63e8c8518a6322425d90850baa1ecc818887322b208046408bb318761fac281812304de48743b98779103a20343c587a7047e06fc17f433589fe06f41c69321191e154c49e80cb18a60cd43f5493d89fe070c38680010c320e342bb8711068a24f40de84ff03720e349908c8f0aa6439e95e87ea871b15dc0e1800109fe06f41c68c8f0aa6411c64a8044a08f1adc3f54c958e1a1864388893da22a18f23f5c1b9038606f404680610f6b31f42ea8bb31912048c104818b220d0e360dc84ff24be0e3419686c90cbe46cc1988c26871b06f427f925f03721c3428b8c7d071a42142a68c808a2f0004030870f06aa10fc22186c50d9211141da86cb0caa197c8d990e7184d0e360dc81c3037a02340308c7d0baa2ecc64482090316138c95241b9838613fc0de808d00c206e428b838d2642323c065855d18a6322425d833509b608040c880d30ec21d9440e88190e921f6403b8007096d0e3628b81b909fe06f40e1808d00c20e34647855d25ee30943ec88190eca034c100804509771c343f5438d8a2e06e4386800109fe06f48d390470aaa12ec26d84d50d7a322404c852106aa11cc362838d192912ee27f81b90a2e469c823855503861c340008619037a06d438984bb01c20d541a78c8518a6320461d902d206214745b7832703f22fc42cd81e5062624f225dd1a70002018438786c50d921b2c32a86d9190a31748d0843f097611143da51a7865a1b1436c8c2d06623172823c5170372000427f81bd00c21c3c82384db19120d5421f86c50d92111436586550db2468462e84bf0f6b1f7c1b687c90f694686234846f268a32aa823c51709fe023403090471623034c3b08765103a20643a487d9162212da823c1bd03861c3410091d706aa1fae642903117e1145e0dc870d0386000427f86190c3606f404680610a9e136428b9253208e323c0658c3b18a60cec36685910fd61fbc40c87c90fb21dac25e80d303824c32823c353208d145e26c854f03721c340e1800109fe186430d81bd011a01849a48c8f184a46840e080d32656145a8d0c6eb095a1bcc33691a723414d2626c854f00c2411c1968355069e30ec611826f268e12dc234846f268a32029a3c7d50fba20743fc87e90f3e164415786cb0caa1afa0dcc2cf03714d060da870f040246945f892fb8792110a909d2530dd61c3c37a8c3b08860f242f050478a9e1b1436486cb208b195482241b989fe06f40e1808d0002018492f8c8f0aba484c9a092f70fb220643b280d3040206e427e8bfb17e225661a392fa89fb1c348189115190906e60de84ff24be323c2ae808d0002484c9a0806103864bdc3ec88190eca034c0dc81c104021f5440e8755036a1c3438784fb208e325c04d80390146140427e8959206207e297bc55d095a) (q (ReplayFast.packedGroup 6 0x1c3437986eb095a497c0dd866d0cae31bc46a811b01e128963da870f066a0d1c000843f222a06e438687110aee325431d8a2517ce30c43108ae311a2263c3628ae50d5206ea512d115144a1c3c1a38001087e10645538c8f07161b123dac335222a1ed45138201144a15945fe4a278f6a0cd43878347000210fc2288a2718ce158c6374a83800a01d23dac0e3066a1c3c1a38001087e1144436911515061ed41008a2526022fda3daca83066a1ed40dd80e30e1e0d1c000843f08a230843878347000210fc228886d154e4c046334aa7982215dc00083470e1e110c1da91150e2218ec55391be982300041a3870f087e114488a8bec954f0234030833f03721c343108ae30d6a0bda541c33500020d1c387843f08a24454513820117d9289e3da833503761c3c1a38001087e11446108001066a0d1c3878443076a0234030833f0cae0bda3dac001066a0d1c387843f08a2159c3da8c6e85ef0bdc06947b5866a44542b98a250ae21c3c1a38001087e11443da8c66944b08341008c008f6b0cd43878347000210fc2288c210ae60cd43878347000210fc22887b518e51f5e19b90d08f6b0cd42b6870f068e000421f8451011a1ed419b86db18d611bc946870f068e000421f8451037202343eb881f0fc2141c2938c3724c62daa3dac4d900020d1c3878443076a018406987610eca207440c87e90fb21e6c3da929300260ad23dac6a5222a0d1c32a86c1251e1b2c91c4335866a2c82210c70d012e4afc46d441d8692428a19ac3350372000438686f70dd6082c20e854b0842186492f861b0f6a21ac84285d507ae4b141548a270e6a0edc35c8a24944f01c43868cbd267a3304818877322b2300c40e91f490d71c342a580010c3206e40da88ef193e026428e902d205240c42cd81f919224b4465184e112c91ed6386854b000218640dc81b50e1e12b42ae88ef197a026428e911d2052166c1a1858f24d62922210c70d08424a54661855d0ab2289c81f44218a96497a20ec20b066a023403084210f6a497c35b80d30eca20643ec8777083a4bdc97e8421066a1ed4105808d00c200040dc925f0d6e034c3b288190fb21ddc20e92f70ec220743c587490e1a186430d85ff00e21bdc37592d7267240c443585d507ae2e9c86982a9048521ae5fb8ca3032208fc8c181e103ca304418f8b72883b018499e932708391ed60dc870d0de61bac38780e301de15942b785730ad643cc5258c2d195619b432b8aeb14c21a4420f86a926262a0c5768385061110863da925f24a20cd43da925f0d6e06e4386870f10d612b48428aa7250e10142108a62a50f01bc0008b2d8e3232e4625811b208d2a9e105808d00c2034c3b1881f0fc21e8c3c081b90e1a1c3c65e93232176046c202826f14e6141c45381c905f2148c04f81e1061e02dc5c1486b8372000438686f30dd61c3c336903f165a195c4698aeb14c2101438c86a918964d3457647b5866a1ed435b886b207e158c65c8719197921ae37986eb095a19b4928820b011a0184069876510321e6c07780e303721c3438787df0cae298420284290e32312c55382b48fbf4ad465e47b581de082c19a808d00c215b42b38571195630b464f846f067a034c3b288190fb21b6c25f433590d61f7c61183350372023400080610e1a4a1c30c925f0c361adc64787b50e1a1bcc37584ad09b21fac32b866d0faa2bac40e86a90fd21642943c1b9011a15bc2b9856b18fa323c640865708de4a3495290e78fae41ee40f87e08fbf1f7c435c54b0a9e154c2a6925f21751f7e10583350aee06e4046800100c21c3438887df0c32497c35b80d30ec61d9440f88190f021e8c3f087d90eee1fac435933d25fa01bc84285d525ae4b3c31e9313022e411e04b834301e121ae386800124be0234105806101a61d9440c87d90fd61d8c40f87e10ec220743f487490c32186c6538ca309c6162c291886b193a22f604c851c90d706e404693030a4e14345b99263187d1fae03084d908391f7e1058335011a01842b785730ad61adc069876510321f643ef8c2725ea30aa3efc08d041601840698763103e1f843d18761103a1d542b5856f01de038c0dc870f10d613645938c9d0fbe142c2838691000e1faa435c08d041601840698763103e1f843d18761103a1d242b9856f0ad606e44358c9d0fbe4c0c283486b811a082c03080d30eca20643ec8763103e1e040dc886b080a41ec0e5486b811a082c03080d310d64c8a19ac1b9011a01843868335117a44fc8238c8b184631f4106806f210a320492f86b7191e034c3b08763103a207c3a487e1254a11a40099303099e439a89fc70d0aa215348bb5047917a0cd492f86b7207e49443869085011a082c03080d30ec6207c3f081b9208e138c9a7913f250e33029a7c4cf00de0234105806108d2004c873d2dd0999411e38690850ec6207c3f087810ec220743a4820b0372023403090e7269e10140e481cb03c2000c03b817f208e4a1e2869286a08f000427f904718ed4d3e3869085227f1d8c40f87e10372023489f9322a08f045c823534d86860e1a9a5c06101a61d8440e874900f2001404443878e1e025c184838701e14c3608b825e917b22f459052a58a1a141c61d852724c62dba943c719195d44fe38c8caf1896141c9318527170122f619a8061037222f42a5808d04161adc0699185207e) (ReplayFast.packedGroup 6 0x1b49298345036e152c249886d25824b6448a8c8f0ab213f408d80f10d72236a48ad29503720004386870f0d56101443588a7260121b6249854b068a12b42aa84fd223a107447744fd922a32aa249c54b0a9e154c2a690bb1162245464e41b7866a0d1400081b70926082c9a0911509fa2892249c1b7066a0d14929806d06b206e404681b500020184386870f092621b488a843f088611141da83c9154e4b640dd8ae30676034c3b288190eee2a1c08d911d01e2024c46d81f90d2221645fd81e516ed2b8e0008c4717d22eb408d8187024603c491b809303ca2d92553c08d00c21af43ef833b01a61d9440c8777150e158c8c24a8780c22ff48758bba90db124c0db8335068a494c036835903720234000806114964b6495e80d30eca20643bb8aa7164221b45434aa7990a323c08d911d243603c2436c70d0e1e21b2543c7c3189d292e52585750fbe22b4513c7190d5522b6642856318f91f7e2ba8cbd0ac6329a35ecc470ac630fa2bac5670ae2327a249c1b7066a0d1404680010e1e12b42498419088643841da8575144e06ec3ef812324260cec277457589260cd400083450e1e110c1e481b724a606e404680610aea06ec8b88a870aca15ac6238cab06761af23efc493066a00041a2870f08860f240db9253037202340308bbb175a447419d8bb90d7b034c8ac907b0ec515d625686eb0dea15d2249c1b7066a0d1492981b9011a0004030849324ba4a7c06987630eca207c40c87e10fb21f7c45691f50abe245457186bd08de45648d448ad811a018419a9253068a06dc249925d253e034c03681b900021c343878aa710db1014453871901e2046c65e4493836e0cd4929808d00c2124c27f929f01a621b46428565191521b63b1881f0fc206dc27f833524a606e40468ae50abe15942b590f322b232aa27fc5730ace32e2249c1b7066a0d1492981b9011a00040308493253e034c3b1881f0fc213fc3efcc3b190a323c88e9159190113fe2ff81b70e321f7a249c567165106de19a834500da06e404680010e1a1c3c24984ff041608249a09115022e28945d980f10baa024c04c88a718fa2dbc64081b7115913fe2498577066a0d1492980010e1a1c4438784ff222a110c1da83c921464c840dd886d247318f430c486d811a0184625886d0676457a851d23909fe0cd400083450e1e110c1e483b5087e438488a8419092615dc92981b90e1a1c442ff90a30c76323c45886c517ee263c31088d0a47313fc19a8001068a1c3c22183c90dd646fe37a84ad0bc113fe2498335068a01b40dc808d0002018438691bf257a034c3b288190eee13fc9908b21191e322c63e90852602486e2108c8096430d14929806d03720004386870f0d564cf448a88d5080a298c45386912602327246ac061266d1aae386870f194a312c6619085080a1aac65744ff811a01842498335068a46fc95e80d311aa13fc59051bf89260cd492981b9011a000403084d9237e4a7c0698763103e1f848fa8c3b191e456448a8c80a3eb1d9440c87d90ec6207c3c08335037202340008061122a12dc571801125a5157e0dc808d1986312c2af9159195d46fe96f833489ff124c19a834524a601b40dc81b500021c3438784ff022e03c4453871924d513fe2ff871909fd235619a834524ba124e19a834524a6000438784930832445422190e126820ed41e488d51946428c0dd5185976e43ac5fb486d80c221b460050a3811a018461b833b01a61d9440c87771762491c0c38bec994715c463348d589260cd400083450e1e110c1e483b5083244549a09253011a018426c88d5037645c4543856b19460cec069876510321f643bb90a2a2b311bc28650a3896e004423781731771328e19a90e125952a1e5438c4a91ab1bd4249833500020d14387844307921bac25685758ae61792249c4930aea082c512856f18f915d6590833524a6235494f808d00c2034c24981b90e1a1c3c8c287190aea101453186910d6a29843328ca50ad632722bacc4b0ade30fa249c3350926082c2ba4493866a494c46a929f0372023403080d309261d8c40f87e11946322c647856b190211bc9524ca3866a494c46a929f011a01840698763103e1e043b0881d0e92124c26c81b915ca101464ac1cb000601e2572d253189615ac571c76510321f64929932f1885124e46a8335092615d61658c648927023403080d30ec6207c3c08761103a1d242bb84ad0bfe15d426c80e303721c343878aa7080a486c52481c903961c6464d81e1023a000c090847300ee2e8c28f817f00b6124c0af4aa78e324c8a46ac5730ae2289446a8b24944b082c1068c8a91ab02340308a2501a62354553833918c92a9e19a925311aa30da512c8d50ada13640e18c6491ab0b2c19a486da1d62efa3dac76510321f643b1881f0f024a3494981bd19010cd600086f70dd61c3c19a8347087e110c22883d30f6a152c436925f068e06ec94a855d0ab226c488e88ef0baa32ba436c54b0aee153c64a913e8f6b0cd43878347000210fc228886d03721c343da8a2511aa30b408d911d083a03c461581bb012e236c3488c1c91ab0cd40dc87b5144a2a9c0dd870f068e000421f845110da1c3446a8c6718de421408d8c6b01e2025c46d8691186d2a9e3878347000210fc2288a27883a31ba46aca250f6a0cd43878347000210fc228886d0372)))) (q (q (ReplayFast.packedGroup 6 0x12f2592c08d00c2034c3b288190f3606e486682ad076a0aa2591c08d00c2034c3b1881f0fc21e8c3c08761103a1d242bb81b70e221c4c43986e902d206e40da870d0e1e1aac38c8a5fa176313c9358a7316c229942c1850694ab1bcc3758ca70cda2c421b0c577036e1c4438988730dd205a40dc808d00c2314c62b8c6314aa082c1a080972452034c60f876510321ddc1b085d5266921ce0b480010e1e297c1aa844310e64c841de8ca290e706dc48a8b230a2e21cc19887b3184d2c8e000870f06aa110c1da808d00c215cc2b88c27194a0cc410690a701a62ed461f491598ae15c43d988b10a2e245461a4a5f82d2297c99085711649297e0b48a5f041608245128c7d162f17545d94a5f82d2070c61281b9011a01843868a5f18fa308c84287b30662320461d80d304de1d8c999881f0d921afc3c087e101c2036c3659051061e0c4c1888b6f181a015405a80b10a46078428582f10391297e0e181b9011a0184386870f0666034c3b08763103a207c3a487810f4641142028b610396137c00782f90622297c58b865116454116046806102d2070c19980d30eca20643cd8c25192a30fc19a806f0cbe133c26f84cd08e230f264ac34f0f661b2432a90b8984b06e404680610e1e038c07785730ae228946138c7d067a034c3b08765103a20643d5879b184a195436086cb20a20db418782a906120ed48688c3e984b309c030846b2171070e0db8b1c82d315dc0db81b90e1a1bcc37587110e2612b40e186e902d2032c86b866d16222a1c60f86570fd71aa457541698aee06dc388871303861ba40b484d903720004030870d0fd6494c52a8c250416289464786190d9a2c4430d9044984b070c3f59253253e06e40db85770e221c4c3748a5502d2136404680610e1a034c3b08763103a207c3f487e1184a323c61d86cd22b223742c6927b190130960e187eb24a64a7c046806101a61d8c40f87810ec220743f48749037206dc2bb87110e261ba452a816909b20004612840516c130963868c4f0d9a164438c861b0c32312a3f5c577036e1c4438981c30dd205a425681b9011a018437986eb0d6e19b43f580d30416323c5888c528fd71d9440c87d90fd52c463668a868f6b314c33bcc6306c31c6463041c382d213640dc870d03860d5436286c90cee19bc55241c382d24c84000870d0386082c51286190c364d220e1c4d9036e023403081c325522c420e1c1b703860d8498b833118450d860e1816909b2023403080d3066a4b8c1a792090f690cd6046806101a61d9440c879b0ec6207c3c08761103a1eac3a481b9183a30ec9a580790caa000c00286bf03960ab4365841b06d9070e0db8c53186a4b8c19a41698aee06dc0dc870d0e221c4c0b492530386032c3748a5506c2082c5128c8f187615ac36684bd99021a445774361837206dc0b492530386032c2bb87110e261ba452a929f09b20234030870d01a61d843b18765103a207c40c87490f021f641b08b61080a323c3668aef0d6a12f25b0c1b9011a018464a4a558e1a1c3c92a8c6314c6124e3548a6486c315dc38887130dd21c3461d8c35189e1b3457787190d6a312c946856b1885070e0b480ef00021c3c2b981c3144a4bec8a741c38ae605a407784ad00021bac38786f525da15b40db808d00c20d8495480d30eca20643ec84d900c2070c9448c8086c315b40b4925309b2124a0b4c4d9095a15dc0db81b90de61bac388871302d21ba43368b2106c2082c6478a870d9a29546294a878e1a2bbc35a8aec94ab018460f8a870cae433a1b0c1b702d201140db816916422954176808d00c2034c25686eb0de619b42bb87110e261ba426c8c2516c230c46118c330ad61014995836114dd309617681b716422d848d08c2296c3023403080d30ec6207c3c08761103a1d240dc81b5269601e432b8003191e49ac0e54b218d6e309486b4a558e2606dc07780e30e1e06d42bb84d902d22954184830d04e60cac1878033011a018406987610eca207440c87490fd21f6459090a316c24c9465950a389b212b4386851f0a4614d42c686cd2179295625686eb0de619b438887130dd229546274b21983e448c631826b182905a607784d9036e0004030870f0ae605a4066820d144a30c4630843f088611141da836f2432312a1b7c0ef01c61c3c186830904d20c3c8984169836e0dbc1768169154f21cc48ac337183d05a61b7800101de1c3c0b48443076a15b4046806101a61d9440c879b122a4ba46154915811a0184966436f8e1e03bc0008169087e11142b680e309b206dc0468061122a0c341848273061e2a9c59083311856301401e80790e921d3440e88190faa1ebc946836f165319549004b2181de06dc0308c5b224611bc01e8ae580f22b8e3a4881d0faa12da553c0ef01c61c3c26c8001087e111448a8309061e0184069876510321e6c8668a87800203bc3878443076a038c8c08c1e922b018461a8c1d0662034c9a591e30ec121b63458a4882d315b407780e309b206dc04680610e1e2454436830d04e60cd46118c53181a0cc40b4433589b206dc0468061262e0cd248ac56d01ba03bc07184d9036e023403092a901a61d843da881d0caa1fa436086cb0b1a070c2918c8118a6149c292905116de46bc63c486d8ada124e0db808d00c230d461d8333066b070c06941b7837200043868359066a) (q (ReplayFast.packedGroup 6 0x47b45cf8b7b182e4c8402c80dd01610cd61a99253188e06f62b388a0800f05a413881c303720234030870d037a1adc06987610ec61d9440e881f10321d243d587810f461f843cd8335000e13ac6428c7d1846323c8428c8108d6143432a846d0f8740cc63c44eb837205a41768a4b0d6e09c4046870d0e1e101453181cb001e0be418991b709d61ce639c8c3289d705a4138808d037210140e58003023a1c3c38688a500020184868846b00ea0ed44a9817f02fa4b52003c33502d209c40468061037a1adc0698761103a1d240e181b7037200043868007190a31f44568c23187642141798c8101b613ac8198c79007e4a4403c44eb812e034c3b1881f0fc21c3c32a808909d609a4009830b0a0e0c3c29190510d9616ba003c33502d209c40468061037a1adc069876510321ddc0038c3325fa1f0a003c33502d209c40468061037a1adc0698761103a1eac0e181b7037221b443980970eb6195400389538e1a1c3c35a86af16c2298a003c1c3011a01840698761103a1d2485d8ca7000e40cc03c8c9b09c23302439c335037a06e4627918d09f64c4c513486d8e221c4c62386e9197a1d6c32a86af150d1d6e04b80d30ec220743d5870f05ee02241da826905520c2c278c30f06c90cd60b48271011a01840de86b701a61d9440c879b0ec6207c3d187810ec220743a481c3036e06e4256833509e221b42028c230eb6323a436c6eb0de619b40dc808d0e1a1c3c53188a703960724530800f0242078435a82f9174642f4187831300b62e0c3f5c10f016113c637581bd0de612b433686b702d209c40e181b9011a0184386870f09e2308c61d8c8f012e195c575808904d21aa42bac30b061e4142278c169037a09c404680610d6e034c3b288190fb213c46198c1d0aea4bda3e1c719186115d6077932c89e306e40db8169037a0cd437586f3095a19b4138808d00c21adc069876510321e6c3b0881d0f56070c000870f0aea1f0c04b82f301b613c4365905106da0c3c154830b076a09a415644f18dd61bcc256866d03721c3427886570fd62a1a278c1b9036e05a419a84ad011a01840698763103e1f843b0881d0e921c3485e9029196611bc27889528f8712b4386870f189e452432b842914c115d60dc81b702d206f419a8271011a018435b80d30ec6207c3f081c30e1e038c07785650aea0c3443683088aeb313c3e1855e866b1bac37984ad0cda1c343888713185a1ba465e86570fd62bb20dec16904e206dc04681bd0aea0cd4954887314aa308c137933304512956046806101a61d8c40f87a30f0205a42ba81c303721c343878405114e072c0e4800f03c20be4187831306222954524c06101a61d9440c879b0ec220743d590d126661094911487382d209c40468061036e0cd495480d30eca20643cd8761103a1eac0de8575038606e46168c8504de434499983b50d7e0aa4882433582d209c40de8575066a31f43d98c3a866b21cc0b48271037a15d40e1808d00c20ccc069876510321e6c64a918d183a0cd426786d9011a01840698763103e1f840b4857503721b1435f80db266616bc00990fa84e3082c10084bb144906f60de8271036e4aa40e181b9011a0184386870f01a61d8c40f87810f4629246118405114e072c0e4800f03c20be41878313062229565b18607180929263b288190f36159c03090c308d509c60db92a9038605a40dc870d0dee1bac388870f185a3214137820b080a2c941888c1705be0f3c23082a9147506f60e18169036e06e404680610e1a21cc2b391eb234e30ec10580d3066a1d8c26784d5103e30f43c087e10db240a40de86c504e2036c4a9c5070a4616ba439c1c302d21c3c6168c47190a0cf404b834f061a0c24105886d84d20c3c59244bd8e9201f20b4c1b703721c3437b86eb0e1e05a42a580d10a9e154c2a6913f2176254c28b84bd210a17546408c2b10e64c4225ec4bd0aa6153c2a690bb227e152c0dc870d0e1e31f464e80990a424b8c4ad8473080a324426f886c897b154c2a7854d217644fc2a581b90e1a1bdc375870f0d8a0d3c8c684bd210a17546408c2b10e70f5c5dc8405076e27ea25ec54d0a9e154c85d854b0d8a0d3c8c686bf03721c343878c7d080a29942be867d14910d8638690fc82d306dc43980450aee06dc388871310e61ba40b481b9011a0184386870f06c22954929929f097a082c069876510321ddc52f86cd0e322994355840511a9297e4398a5524a64a7c0468061037205a42bb81b70e221c4c3748361097a082c0698763103e1f843d187810ec220743a481b50e1a1c3c52f4a5586c215dc0db87110e2621cc374816903722954588820b04122c5c5124b1190e61adc1b08577036e1c4438986e902d206e404680610e1e2c8c6478c23097a1b3458880970caa4144044830f24212c8e43986b7011a01840698761103a1eac1b08577036e1c4438986e903721c343878b230d9a29945b0c41f06d92c8e591809710e61adc046806101a61d8440e874902d20d8485d8c33000e01e42718cc0800f023403080d30ec6207c3f08781037200dc0038003000a00e428381c7164a2e0c29181e1061e02e2591c8730d6e023403080d30eca20643bb8763103e1f843d187810e1a06e40b48577036e1c4438986e906c229548428b2325fa4cf498985d525ae4b3a25ec70d191e31f461d86cd210a) (ReplayFast.packedGroup 6 0x308c647870d0de61bac3368c7d0cae2baa179c001000e03cc387870d037206dc20288a7114a040400480ff01ea03041a980f10dee1bac17943538e1e1c3453186f30dd6158c3368a610d6a4bba0dbc00701fe040400480fd036e070e65687b4836f001c07a838d059e001c07a875f01fa040464b800915e200040dc81b7038640fc0378b2c85e70ddc90382b083871c3437986eb095a195c33688d3165906de00081b9000e03fc07a81010012030438686f30dd6158c336903f0cae2bac35486e5150d030638686f30dd61c3c62e8c85197a2c4c202871914c632e434886b519562984842856b09fa19b2004c007020203fc07981b900021c34388870f036e159c20e80092516314c0498405114a03c41a98c1f01820ac44fd846124f20fe4488817d024a317c0c78b90818300040db8567083a001c08080ff0012314c202870f03721c34079928b012622940788353183e03f45f580bf0182023403086f70dd60ed41eb83cf21a20f840ce84eb0f3d06de00380d1820203fc62e82e518dd001e0db80d1000e01120b4c06120f1001e00380d10a960d548eb40d1800e06dc0dc870d0e221c3c0e180d1252a09c41798169080a298c35c8cc320621194601836f888e28ea0b4c00701a24a540b4870d242e323c64590850aba21aa068c42101a20d4c8f640d18842070c00380cf01a205a403080710e1a124c1b790c11846322c63e84bb206217545d990d3024648743b98779103a20343a4879d00ea11ac01f86550f850dbe249842106de070c0db81b90e1a1bdc37587110e1e1014277903108ca0ac451d83d7088e17545fb44ef89de1c3c38681b903861014452842106de001c0db80010e2230c428589fb05620edc2308bbf07f224440be8125197e063c5d0450b880a1c3c0dc870d1862033c068808d0002018437b86eb076a0f3c86883e107ce1e7c51d87f9088e1e1c60081c9023213fe0f0825c89df06e40db8169000e152c0e1836f0842124c20284ef05da1c34389870f236e40b41898327132913be0e184050e1e06e438680070c0a29742ab87310bfe0bb40db871125ce13bc158846107da26fa277c1b9019e0344046800100c21bdc3758711076a0f5c1e790d102ee0f843cf863909d71fe412e878703c20722249c42106de070c003854b02d206e40da80010e1a15542ad84931916320430c84bb2062026481690290a3a166c0fc8b6f0b1e07944b24493800e156c2aa8169036e06e420284930e5e265a249c2ed0e1a1c4c3878caf205a0c9c5c0846d86262652210c1c3000e152c0b481b90e1a1bdc375870f190a4c842028c2d0842327c8428cab0aae4ce44d883b707ae27ea210c0070a964c840b485550ab632ac3978cb886df001c2a58169036e000462e836f06a64b642d1855518b50dbe0db8c5302d231740e1800703721c3437b86eb0e220dbc62b83610aae318481885d508ca0f5c158c2a905610dbe0038169036e15542ad8c5b0e5e31820e1c00702d206dc0dc870d0dee1bac38881c3252a09c417983350aba156495b809724520dbc818886b08ca495c84285d507ae32041e0c44705610dbe3869176866b1c3437b86eb0e22323c6278cc3012e48a481884651806330422381910562246c1f383ce85e7001c94a81690e1a32f465c855d0ab221ac8428caa84e345fc63141c3800e06f461d81c3231a13ec2ab93111895070e2ad931912b6312a0dec54b25c61ecc98d400998ba30d41a782f2800f06dc003800900890046030836e8013001c0e1816900021c3c1aa844300220cbc0de82710ace1b2415f800706aa06dc0b480010e1e110c0e18011065e06f413885670d8a1b2c21f84450d4a10640468061127a30c4106800884e30ed40468c2d07922eec091820909dd06f60e18011065e0004003870f06aa110c1da843f088a05a4046806121a21e7c3cb87f9103a1da43d580d306da083436584ff0d8900460038355038605a48f780010e1e110c1da843f088a01846238097245243741868c2d061e09a41989130800f070c0b481b703720234030870d04e2001c929888f01a61d8c40f87810f461f840de833509260f046428c8f18fa421464084210d22143428580110026148c0e382fb03c20c3c1898b6f021e02da1e0ca4b111e09c4046870d0e1e101453188a7039607241e0800f0242048c0f082f9061e0c4c18891b708da4b3c38c86910d56175464e4493866a06f40b48271011a01840e181b7000e494c44780d30ec6207c3f08761103a1d540dc870d09263214647915919020264816856125fe2dba249c335037a05a4138808d00c2070c0db800724a6223c069876510321f643b1881f0f461e040dc870d0e1e101453188a703960724008800f0242078417c830f06260c441e0846d0d6a12fa236cba31706306c02c87ea87831c3c3868a630e221c4c374849319790cd60de816904e2023403081c3036e001c929888f01a61d9440c8777187630dc19a8c4f037223545134335800e494c0b48c47187606f46278271011a01840e181b7111e034c3b1881f0fc206e4386871107820aa4158846520620cd21e0d253011a0ed41e08668866b1c642af41bd82d209c40468061038606dc0039253111e034c3b1881f0f461e041a9833508da06f4642446d86a605a40dc808d0e1a1c3c20288a703960724007812103c20be418783130622))) (q (q (ReplayFast.packedGroup 6 0x3fc03081b901a602243b087650caa207440c86bf0f561e6c365836d0abf1094156450da552223c61a437981a230b45dd8b9f03061d0a1a0c0770ae60d048bc86eb0dea476a1a0c0070ae606e42b380d10ae2152c0308bcd17b62f745eb833301224b3203bc00701760004030870d0e1e01dc1a08bd30b26323c04a81df23fe00c40938b9703060de4047833b0d223204842852118fa152c2b0856b01a2321464584d90422431a1bcc34103860d0c61d434180ee0004386871306821434929834509fa0de424985770132147429092f3254514361a0800700021c34387850d0abe0264842852117ae00c40ef455f8a1a01dc35b8341000e02ec00080610e1a1c3c2af809522f2443c0ef84fd03c2047409383430d7a1cc43488c2b17722e741db803b030605bc3b9881d0eda04f2398d17918862eb4107859c8d7b01845e08c4f1866083c1db90f10e5d1676386870f012a00040ef8127023a45e400380bb00c202442ac8691183a2e3c5d68183076e05ac3bc880d0ece034c07e80f517d244b45b2455f800e00043878bd7092601bc04b834306120dfc078450d80ee1adc1a0800700020184386870f0a1a13ec04c8521006600c423490ad17c62f1c3a9855d097e1f743fc879f247a001c030846b1795143625680770d6e1bac37a850d22f21782286c4ad11de001c0308be3178e2f6c249865708de0c6425f8bc50fba09ac3fc879f055d13f6386870f0a19124e00391d486830b3c1a04421975a250c5f44379800e02ec0008bdd17c644748f44341800e0d0421081b901de038c03b80bb00021c3438786b706f21f7c249917903be00bc08e8127061a1af434884fd210a447464f44fd8b3a03442b18c9c89272f742b18bd6884303bc071800701760004386870f0aca43cc2b58bdd1956077c348802f061a311a1bcc6eb095a0d04077800700021bd41bc911d09250de600381b900ee1adc07780e301760004386870f06f245e40ef802f023a049c186859d01fa03d4210855f0d222fec8968b768843108462543798a9603bc071800701761c3c5f18bc717b647a40489263061a2d6c13480f518290d06167800706820de40dc80770d6e13f21bcc0ef01d2038c00380bb00022c9c980856b06f21a4464e44fd8202152c07780e300020184386870f09fa45e40ef802f023a049c186859d09f642148c68c27176e2e6c04783b70306455a2cec54b000e02ec030859d011e034c3b288190eee1cbc3488c2b1772168c5ce472f80c22f045d185a3186516762a580ef01c6018403882f3183a2eb404883b701a6456c58344fd8202152c07780e3000e02ec030870d0e1e2f5c5f1908523d22f6c18c9263061202445e28b5b061e034c01e8527237a02921a0c07706820b3c38780ef01c61c3400081df005e0c34093811d22f2001c05d859d0ad613f4355c20f17822ee4292c691175913f68dc81010a96001c05d80610a4a13f404780d30eca20643bb873900c2195c5e08ba30b470edc57b45258202152c07780e300c200246598c2b05e62ee45ce826f011e14922ced17922c5157e601912d170514961db818320d913f662786571839108638c8c4e868304042a58007017601845f183410842494c88491e90ad606e406987610eca207440c87e90fb2479a210c00717c60d0426c81010a9602ec5e38657084247a4060c56b01811086003806124c616745ad40c1800e26d203bc00700021c343878349071a03440608bd3190a025488781df0046049c21080070b262f4c386870f012a00040ef8127172e060c8ff80610a9615b42b88c8118fa11bc03b40c1a4be0e3400386eb0dea15cc2b884fd0182124e2498bdc89fb001c2b981b90ae2152c071838d01a20d240308379011e0ce40698761103a1d2427e40c1800e15cc2b8856d0dd61bd40608bdb092745e42f240c18926494c00385730372152c07480e3071a03441a4800100c21c3438780c122f2077c017811d024e149432a928d00121f6c19c880d175a2e3c3bc92248a4b1bdc37582c105960f42060c49324a6001c2b981b90a960374071838d01a20d245e583390182002429185250a4e19545ea8b5b0d82015c1c080b48927001c2b981b90ada152c071838d01a20d24000870d0e1e157c61582f317b60cf404784928abf001c2b981b90a96038c1a480010e1a1c3c2af81df005e0c342d183390cd30cf460e45a388de024426c838d01a2018488d455f800e15cc0dc854b071a03441a48bc7067a1b6c004450d812a443c0ef8023024e108621080f08a1748945cf44fd800e0004030870d0e1e2f5c8bc81df176e049c5cd84ef807613ae0c18074892745e40ef8bb9023a44e2210c10d022e07f203bc4d915c601da20ed11f0e910e362b3841c8387001c000870d0e1e2f4c61d809503850de600380010e1a1c3c5eb81c3187d0bce00380010e1a1c3c5ed8c430387462c0ef41b9841e084c5df917917c1030604884d900c2002406986550ec21b0440e86cb21e900260308091236a4a32003c001000e03cc07e80ff02020024060928b17d631740498045036f0d542b3910b25f10306004800701fa3042004c007020203fc07e800903860b3c0db80010372001c07f80f50202002406080fd01e61c341798b6f191e024c8168c810d2223641a9856301e20dc41bc837713522bbc542844d0f9e1f4440b86d286a7) (ReplayFast.packedGroup 6 0x22603b800d0832001c5e68bdb178e02242ab85590a9a2f8449e8bdc8113001c5ed8091001a0004030870f01a6429c3b28493179620641aa879b0fce110a03bc00d000e000437b86eb0e1e0d1c21f844308a20d6c1e9400d800e0004030870d0e1e01dc0068bd318a6164c04a917903be1ce40178031023a049c0448c81210a148428f8c7d01de152c2b685610ad6148c0e1830d253e323c645808f04220cd40694089800e00342c98bd30e1a1c3c04a800103be049c5cb818300ee1ce48ff80bb012202246119253187614343488c8f01824aac1089329191503062a58555116231f2044c091000e00342c98bd30e1a1c3c04a800103be049c5cb8183221e078403b873923fe1d0c3a5881f0eae0224108820319162fc425d912d16de149c051408980ee0034003859317a61c3438780950002077c0938b9703061ce43a18749103a1dcc08e806102d9003603b80070002018438680890132421400692530a1a0aa406080bf019e08140dc856b0c324d1428e843d08d211cc2919179179a2f5c5f18bc30b1e18bc25b8bdd0faa410c17b40c18e1a421404c800700021bac38786f5018208a45eb40c18e1a421404c80010dd61c3c37a82b3018a030219ac0610ec21d9440e88190fd21ddc17b850b17750bde26c86cd0b190306003806101810ace003806122f203065e6910917c603fc2ae80d30eca20643ec80c1152a4d12154c56d264100363868089210a001c030800d017e033c0dc856b268a10f4234847322f22f545eb858f007e2b92006c077262e1c340449085013213ec00380010e1e00341b08bd7184e03fc8bc81df024e1ed2006c07701121c34842809900021bac38786f5001a08a68bc80c583be00c4290856b0bc9003698b80bd09f6001c0308be3179a2f1c3a9855d01fe03049a2847317aa13549a590cf001a0aba05ec70d210a001c00080610ada4b8c9a2803108e642b45ea8bcd17ae2f1c8848bcb007e135407f80790e9220743b0879701a611ac2a7865504522f72044c007017602f40449253092645e435580bd0112494c249870d0e1e025400081df024e01dc39c9179000e02ec8dc80c500c20aa485d8bb9173a310c01d8183011e443435c80d2855302f4044925309261c3438780950002077c09380770e7245e400380bb068246e403080710e22024421582a901a6155c2ac85030a9a2e8c6618cbd030640c42328c030356111c48d42a9800e02ec929842b00c21d8440e874905521a442778b8e85531d8440e874900c213bc5d14089818a02f403b800700021c3438887130e1e1adc17b809522f2443c0ef81270112083c10281b9175e2f045db8bb9174e15bc30c9031225a09443748bbb0a8a2d645de86cd0a4e48fc493408980ee02f406286b705ee1c3438780950002077c093873922f21f0c05e86b700ee031417b91790dee1bac1eb800701760de4176808904e2155c2ac85030a9a0cd465e408993760244386870f012a00040ef8127023a1ce48bc806101a61d843b2881d10321d243bb872f095a02249418bab09d62e32044c09100c2034c3b288190f361d8440e87ab0eaa0c3c00380bb06d2433435382a901120acc280800504d60edc0528ba9063a2d62256c061175e2e442d18c1e86f31c3438780950002077c093811d22f2167435e42f7800e2f8c2498bcd17b62f5c5e380910ab20bdc10781b90baa2e9217bc0ff012e001c05d80610e1e034c3b288190f360de45d283b705ee0ab435382690ae90de600385d5135d031605e8077000e02ec0629253092645e439c86ab2372124c386870f012a00040ef8127023a45e425688ef000e02ec03083790122034c3b288190eee10ac2928691244a2e8a292c061244a2e3a215c52517810de60308c4317722e740478183220d0d0662d8c350d22318a062c077017a1adc06286eb22f246fa062c4ad0dd61bcc33688ef000e1c34388871317c62f6c5e38657018a08140dc8bc320621ba42158a6e818b195c0488007179a03fc030808904d6483c5e240bd86824c84398834100ee001c000870d0e1e1ecc04a9179221e077c0f081270fbe0d3c05e80c5041e084c10281b9175e2e145d68ba7007644b48188bbd16b24ce491f831309c6492a05ec07706821cc43d9809522f2000439c870d0e1e077c09387df069e047498b8061017a1f6c60e8bab171a30ac047818302da1dcc3bc881d101a1d243b3837901a51f6e1a0870d000201dc39887b3012a45e439c870f03be008c0938031262e1f6c35f91690f691f6e1a0870d000202f403b87310f6602548bc87390e1e077c09387df069e047498b80610caa1f6c235808f04de1e7c99987f90ea21dec1bc8bb90fc30edc0b943798dee1bac1eb8077000e02ec38687110a9a140c1bc82b12062119205ec07706821cc43d9917901791f7e364865f08791ed65db87b517351f6e5c787b517591ece98b8007179a2f6c5eb8bc701fe1ecc2ea8ba517be083c98f47b3800e2f5c3d98bcb04de02445e680ff03722f848b68a488e6312b4398917908791f0e6158bb9173a1ed61db8183252d1ce600080fd01fe45d494547318682001c5ed932108de155403b8007179a0ccc07f8bc723ae0d3c5e5826f0e622f7c38680010c32186c003806109b612dc3ea9347103a2f743a4903100fa06445e14731800e2f1c8eb834f179609bc2aa80910666)) (q (ReplayFast.packedGroup 6 0xc3401283870d89034623780430a4e03ec052801525721d62060c001169602760008b3b169a2ce4597833d0086149c07d8077a4b60292038c6f30dd61c3c038807723aa082c1048a251902308c61d8c8f17661754348866d18fa0d4c32b81c114d901de03b8bd3261e06e203bd30f144901c6884800100ee03048ea80d100221bdc37583d700e21c3c202809d18562ee4659806504de048c1db8a010d6a4abc15a409d8dee1bac1eb8071080a05a4089809d0e1e076c6198bab0e6a30bc348850900c6048c305881f1842290c3ba845902da06245f341db876e0b8c5d841bb8bd64b1c1db8c30813b1014386870f111622344fd8a010a0610ac3488505024630cc13792d702e61de43bb880d10321cec3d38783002a0be40e28037013a0c3c0f080b1170506de4a3842512a105a6000870f16762ccc9858b5281a303048ea807700e2000459e8c3b183a2eb40328123076e05cc3bc880d0f3a0b6460380c784d60ab2060c34900ee45bc37586f5261e179203bc0770182031c8ea40c999861c4406440cd86ee03c2064c63b019232f2063c2e7018d0326386870f080a1c6452e86211805031e000870d0de61bac3878b3b16862d2c5a984050d22298c81c85d50cda4c245a340c580022c3a060d25f017b15cc2b8873c8113000459b8105169901de0008b3d05c630da038c07106720cdc61140718cd230ea008c2e7168500362f58c72800f0be4007826f039630ac2f58c3080031c3c000800d00e2001c1a8843f088611141da83c9002201dc88a91a5017a15ac27e40778022001c062800c8023003400380010e1e0d4422183bd087e494c388801100ee119c896912705de001c006807701960004008809506a201b4887870f087e1c4422183bd08ce094c0788573079201c45d7821118c101de008800d000e0004387835108860f241da843f088a494c88a84fd018e02f42b981ba8023003400380010e1e0d4422183c924a601c48a893290925001e00680010e1a1c3c0448099000e45e40ef80310a4203bc2b5843f088608bc22283b50179001e044809900ee01c405f80cd001a001c000870d0e1e2f1c5e680c117960d3421f8443061a11141da803300221482060c077000e2f345e38089001a011403880bf019a0034000870f06aa15b421f84430d8a11141da86cb02d1022600680010e1a1c3c044809503be00bc8bd808900ee00340608044818f01c400380bb23461a448e740c1801a477c000910f22f201dc03880bf019a1064386870f0d4a0d5421f8443045e11141da91a303fa453405e8573127a186436285170c361b2c9a48169185902f6386870f012a00040ef811d221e07848bc8071017a250c1088c00817b2e9c1038bbe811301dc03880bf019a0034003800100c21c3c5e38bcd0112025c86e834d061a0c3c21f844304d2437a044c00717b601c405f80cd001a0004387849317960d5421f8443088a0ed40b480c90d961e7c36286c10ff2159c2b886550fba2f749468bd680e3003403880bd01120304062c2a9019503060068071017a0224000870f06a2110c1e483b5087e111492980990e1a4454060910f03be0bdc27e81e1023a15b4210833b037503060008071001a02f41148088817b003400080fd020203144ac8738811301c404c80010e1a1c3c03b808903be00c429080ef0a9615b459080c0811301c403b800d000e2f1c5e68331017a0112038c00d000e02ec000870d0e1e02249298351087e110c22283b5079201c40688967018a025488781df0e72078408e9115071a108434881ba80e3003404480010e1e0d4422183c9077a10fc929871105660bcc04a910f23be078403880cb08ce44b41299127036e076c06382efa3e6030a063c0c7001a001c05d8b91186a2d9c48a8c5d0076060c17784d92495076e5d7832f175901c6386870f05e6025400081df023a443c0f0800d23be110c1da843f088a001c05d80710e22445427e81db247610840fe833b05ea0bbc0dd891111fa0e342b980af070a18ec487891723ba244a179c70f001a000421f80070176124c5e5832f05ea0bbc5e682f30d8a263c1c2886685e71bac37a91f68567003404480010e1e0d4422183bd087e01b4030870d0e220acc04a910f03be477c08e82f708ce094c078854b066a034c047809105e50cd600680010e1e0d4422183bd076a01843b288190eee0cd4926816a866b0034000870f06a2110c1de800706c50bde386870f012a00040ef811d221e078400691df06a2110c1e483b5087e1114929806d00c2445427e81db084203742a5808f2226034c5c4803b22190ace0068089000208a6387835108860ef40038bce8113003437b86eb011203148bc87390387491493b845107a5031607f80fd001a001c9168bc281130034000870d0dee1bac3878089065a10fc2218445076a031404a9179221e077c11783d303c200bc08e8451061a2a9c21040c58e1e0034000832d087e001c5e3833123ca2f32044c00d00021c343878089012a077c017917b00ee003402280c50a961c343878089012a00040ef811d221e0784006917900ee0d54364843f088608bc22283b50842145c2aa866117710316006808923f20306386870f012a00040ef811d005e443c0f09179001a018421f8443045e0c3422283b503b6108404780d30ec21d9440e88190f161ddc11e816b174d) (ReplayFast.packedGroup 6 0x9bc1de835b09262d7c18980f913320be428191168927124c202835b03f21c4c38784470206262c5218951062625e42808503170e014451b92d70a8e2d640cb902a892700043878b3725c22cba1dec40500021c3c59f8beb16ce079449d8315095a30221b7c20b011a1c3461a8b6517d2079407c844706c309044b0895d0f22140c902409b80ca1c440388465262e082c046870f02d20acc04d840505ee0d842f58c01088e040c521850301a61d8c40f87810f46001c1888c1905ba31ca17bc38718c1026e026809b022a01a438884650aee4c5c105808d0dee1bac61a8be91896488408183c10aae0d8c06983b507ae1d940cf8819010e1e6c27687ec85671c4c387832703f20acc20282f706b617ac60092e117010d6e386870f14762654223831316bd0bde386870f17d62d9c63081e50bd6255a159c70d186a2d945f48c4b03ca111c2f5895c82d30004386870f167a2cfc59b9039080a0dba04ec0710e1a1c4c0b482b3183a101404e82f70ae618641ad84ef064a0b74610435b983e307461687130e1e0c9c2a28b630a4e0c4c4c942f785ee30c204ec2b3183a10140388c1f0e1a1c44387846517ce111c51d85eb013a30c2159c07102d24c5c105808d0e1a1c4c03282b306b615cc30c83bd0926101413784ef061e0c9425d82f905ba1ea43fc876918de13ce2a689a689df0134049811100d21c4c8dd80b504a2150427a808689771c4c19284ad85ba3142249d3170416023461a8c471892041c24943bd8ae61c3430c861b0bfe019498b87130e1e0c9c2a284ad080a0ef462e8b7b062626644ca850113250ef6032820b011a153425d8b6716fe041c06992d70eca2d6440c83bd135512ee2a6840502220194034820b011a1c3c07d852701a64b5c4c9876106260c5440e8baf18121fa40cd80510b16133c04344ada62e082c0468c3516ca311c62480f90927153406993150eca30fc40c83bd88de135c88c435b80ca4c5c105835b077a101413782f71972153424942f786b60134049811100d21bac38986f50bd60d8c0d382dd010e0c9417b80b4892704440468c61020e034c3b1881f0f021e8c17c8421861e46ec8f881e117420f2609081c4877b312c1c3c5eb06c30ba41b1435b8e1a1c4c38783270a8a0d6c202837906c2317465c83130bd626521bcc713064e1c343878b67170217ac4ca897905ba0d8e37b86eb0e220f3c23082b086c31c3438785271326294418985eb18c10d6e38983270e1a1bdc375870f186a2d946258c470bd6149c4cf8a5112f210a416e83cf14350ace0388169262e1c3438884650566027419ac10900ca082c04682f3080a09bc1a98763103e1e043d182f9061e46ec19a81e10392071409192c686a70cec62e8bfd1972040c93e433b8a9a034c083810517d50cd6026810901261bac38986f5237602d487c82f78a8213a42ed42f38e2218ec3868c3517d2312c62382ef888e17ac3108a8085671c4403884650e1a1c4c2a281f9013a1c4c193870d0e221c3c31d82ef080a0acc2f5895714a2297451d8995013e08dc5af42ef8e2218ec61a8b6517d2312c6238527088e188453c4169a62e082c046800116762d3459e8b3f00ca041c2a6840504de034c3b1881f0f021e8c17c830f06260c445978b39012601540b491f102162cc4058812103ff07840e24169880a1c3438882a9013b15cc91c40718dd61c3c37a807101be03ac06c80ed03fe02745e98bdb178e0244032833d258647545f1831924c60c242ac8bc516b60c3c021816900ee03dc5068bc30bfe085c2ef416980022cd429185290a4e2f545ee84f3070216ba04ec09d02d103061418034813b02740008b4b05c631aa04ec2ef0d6e01c437b86eb01820f5c179821b013a0c6493181f905ce0234000870d16762ccc5a98b3716722cbc03283b70ab2010c0f280f7129a4704280894a813b1bdc37580c107ae0bbc04e42f58d2249ca179c2ef05ce0702064c5eb0e320322177d2c300e10ace3878b81180232e40f2852712a90aa6388863b00021c34387903916a22d3459b862114b908be386870f140227ec28089f682d30004008409d85ce0272060c6eb00e203b492f86f70e22085c11281c105c60f3c231800d056102f620292f0813b000459e840502d101c690580010022023405e870f00e2025c1a1830d004a0c2418792630632082c06080d105ce000404e8b4a81a3046c2b180f0813b00045a985591676019404e40c18416023405e86b70e1e01c404b8343061a009493186f70dd623bc06083d7055208a40688c2b177232ac5bb80fb25ad034638992630a8a025c18c83430e1e0c24187830d004a0234105822f0dd61bcc336919904d20bb406882b305de0b8c61042ef876e2eec5ac842914a50ace93182ed05660bcc3af82ef18590ace38682b314450bce32b8c9f16e60bbe29386b5143d0ace5168501143903460468bc1197a2bc48b98ca702460342154c08d041603048a3422f91de46640008b4b013a08a40e040c18dd602f4379866d11de46643878071012e0d0c186802f004a0c24187926306320bb437b87130e7a08a42a280c102260b8c07883cf02fa065c0cd861103f62e1c63b822f0ebe30bc6168be70c4625b42938c6a845f319c5f68c6f18e2195c31189728453046c0edc56501e107060008b5303731c645a840bd80e202f438780970686)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc3462e8c5704d2041464c40c980ca082c0468b6701ee034c3b288190fb24b5c8c88bae8137025c389870f224a0c22006c71100e2119400393170416023437986eb0e260d5c006809b013a01a40648093021203c42a585650ade1ba48cc866d0566101411a84f30ec6207c3d182ef04de142461942ef85f20bfc188869105c2306a159cc4f17d2311c22382398d9a2a42064c071000e1c44232800d0e261c3c1938b1b0472026c388807108ca4c5c38680c90aca186430d835a819301c4003871108ca003458d809b0e1a48e41378065080a4c5c105808d0a9615bc064881f0ec60cec11accb7193d0326202808d0f46142417c831317050276000870f16a62cf459b8691080a4cfa04dc071000e1c44232809d02d2032404d823481930acc0b49317066a0324618400da62e1bdc375870f0682307c61a925504e2318c4558a430e321094284860b18c2207c1eb87990baa452c62b40078002001c00681bd96960ba46354007800e0d3c8ec400d8e2601c40038097069e1c3c184830d04e60cac177810b004a0bb498b820b011a06f407885670ae615c48cc82f305ee0ba4006836285ef1c3c1a7809706120c3c0008b3b207243dc3ad8b2920a10bce00082f7167d0bbe003870f069e025c184830f05da01c498b820b011a0bbc6158c5b17f601942238103037a4332177c071000e0d3c8ec8713012e0d3c3878309061a09cc1958269004a0c3c17693170416023400081bd05de15cc078810906de2cfa177c71108ca4c5c105808d0e1a0bcc1b7810901e2159c2b8863b23320d4c6168be705de30c21a9c08d04164c5c1a9876510321e6c3b0881d0f560abc32a86c10d960e1c6008103181d0dbe0008b3b166e4504032844721990bce000870d0e221c3c59f8beb18c204242f580f10ace18ec62e86211502107c52e4007800e03b407591d684732f9c9708b62846b0e1c618409d8e2201c42328c1d01360bca003c071262e082c04680010e1a1c4c04e8b4b1856310c032826f080a08d411c80070ae6186481884ef064a0b74635400780022d2c02684051856019462d9317041602346578007103e1d8c1ae8cab06de0de60d38c6a86df0444034917c86bb041c2a880d2800f00045a58111011a1e043d18007061e46ec8f881e107922e7211ccc4318b600045a5870d0e261c3c1938b77062603e44ca82f90f46207c3b180d30c1232bc8188cab0a8a153c4c98c9d0af214ac4c884e9192508d6621840500022d2c0348c5b0d4a4c5c105870d0e2211945fd844702060304084804d037617fc2b986190c3618f42bb84f7010e05fc1218791101a1ec42da8c0e83771c343878a3b0e2232bc3018639147903066218c5b0e261c3c972409d80e21c3404e80c12062046411a823906ba0314034804d03760d8c0d3917c8377013420281190e1a40c498b820b0bd630c4032836f103e1e643e08379267601a420281190e1a40c4105870f14864a8428081bb146e066c8e4808686f301a408c870d20621bac38886f508c2069c87f436f811a1e043d18421000d0d762028071262e082c046870d0e261c3c193835d06f20c4c07c899510ca26642f585031862034c137927086bb0004386870f207211b45974239880a0464386903100021c4c38786f5167e318403485eb06c6229c0d382dd064a30244ca831516ce013405a80872142295a11ac1190e1a40c498b820b00022cf461a8c1d189601a403285570bd60d8c0d38235009a45f211ac001167a069c3869031189604640468b6501f2034c3b087630ece207440f880d0eaa1e043fa823504be186c306423581f202340f081c705ba000c4bc80a0818302742b38071262e082c04680010e1a1c44387846501822cec60e8c1f17ce01a408a8405088e040c44f8a431476140428185eb146e034c61887610c32207430d859b0f16090412181e303ca05fc5c68b6300a6021a060c71100e2119404e8567262e082c046870d00ca026c30c861b06b6043c1b7840504de08d411c80c109262ffc25683bd09760d7417c87a510321e6c2af44fd85ba0c9225dc5670e1e290c2808a370a76167c2cd8bf30d7e28d4269865f17ed12b637b86eb0e1e155428184ad17ed0ef6137840500ca082c04680d325ae1d8c3b28ba7103e20642ea87810f461f641de8bf6892701942b3870f088e040c52185010a0628dc2cf92dd0d7d08e6000870d0e1e2cdc5a79141088e290c51d85010a0628dc96b853b0b362ccc5a28a350baa134c5a3423580e20274032809b262e1c4423285670e1a186430d835b06de1014087809300021c4c59f8beb18be01a402680c10976124c27e8239046a314493a8baf033e021c16e859b064a02d227ec5670e1e290c2808a370a76167c2cd8c550d7e28d426991b289771bdc375870f0aaa140c62b84ad948617541eb860a8927000459f826f080a0194105808d01a64b5c3b18765175e207c40c85d50f021e8c3ec8c57077b29cc17c84b7061e133c87c91ba86df1c342b386190c361c44232931700021c3c59e8c3517d23124223810301820dbc52185010a0628dc98a853b0b3630fc61e84d314690306026806901261bdc37986eb0dea0d8c15883d702f205dc2ea902b09060b74060436f8416023437b86eb037e09043c8880d0ece034c281931b238a17541eb435b80ca082c04687130e1e0c9c0fc836f080a) (q (ReplayFast.packedGroup 6 0x282205ec06300ca2eaa04ec1b5017645e404a80010e1e2cec5a58b3716660cf410283b701122d4c3488b3d06860c3401790ad044206e2044c09100ca00043878349071a2d34044854d01a61d9440c879b013a0ad4134826f061a2cf204ec3490db5001e0008007013a2cd41688bce813b001c00080c1000e0b540e08405037602740039253000208e413880bd058a2d0205ec001167e1c34389870f16720c9405e427180024ca481c423980022cfc5a5870d0e221c4c5a982f320621ba411c41c1800e494c89441bb800e0b3400082cb1681027604e9155000d03065a182d118c9027638880c108ca001c929870f013a316c5fd8c43088e101452181bb265232cc35486b5148a19e45204169820603dc5b3409d800e0304388846505aa494c0008b3f02d24ca404e40c1800e0004138800700020704060800724a6442416682a885df13142f042a98416494c94f80010e1e2d4c59e85590d2210144558509103e1d8c06980890dca00049298b3d080a1a44388870f14e2465416582bf08c60bd2060c007068a03042b9925c8183001c00080c104e30b345a141c1859a2d2a060c00701820b340e041bda22e0bfa060c00724a60e3416680c0834f15c445840c180022cf420282a880e3025c8114007800e2f3c00082e91669001e003800d98ca000483b4007811a01c4000870d04164c5c003800d0182086c81881a7169630ac62d8cb3195601942a981070d9a034c3b0881d0f561fa40de8379022201a412e826521b2186c17b41bda30e316a0d3cb1f00e2001c00680c104361c3481881bd04e203242ac87110e261ba498b820b011a000438782ef05f22cec8598c2d00d204440d386cd04ba099486c861b010e133c2c887ef0f921dac279841f11650be6046820b00e24c5c003800d0e1a030481887110e261ba4138855901920bbc17480650ab21c3481880010dee1bac38790f7169a034c366876510321f6417c83d716660edc20f8a0285f300043869031169a01942ac85d5168e11bc32b84b909ae2d3a064c0c918a108be20f822e85eb1c3c20282f484e309c463b42f7810e133c2c841bd8e221c348189317041602342228461037a156406482ef85d2000459d90f7169a019406986cd219108e6000870f167a2d342028691133508d62b7866c837b11143869031043600045a98c63186632f408882dd0a9a041c60d8239046a2e0c18783112376313c12a82ef0c31030600081bd01820034003807100020bdc38c8b5105d231ca17bd3170416000437b86eb16a630cc661811100ca4a542f583630562069c16e83b507ae306c10b826b04ca0ab430d879f0ff21fdc30642f3800206e2138c00105d22d4a11ccc1b01f20c5c11a40c980020ba459f40c18e2201c4230800705d2070205ec311132900360038071262e082c04686f70dd61c443878465001a037c07580bd1856316c6598bfb00ca111c08192db195e08941eb8bb911760edc4f984050d721aa462192ad06d502f600680eb01be1c440388465000e000438780c1044a02f418480c9166e0ba45f640c9861e1bdc37583d705624c5c105808d163a111c08188bb0a06032458c42359866032603290cc817b1bdc37583d70e22119498b870f019208d45f38be918062e9c1db80bc846b0ac4105808d088e040c45d85030856018c0698767101a1f1411a869125ae307211ac20b1866313c1db92a081931c3c1a0925524e503060388007046a19da006c71100e21194003931704160234000870d001a2d2c6158c5b19662fec03284470206030404b92db195e032411c86190c7a0bcc3c8880d0ece1ec406986b3181d08e62a583348193316c5fd8103011a1c345bb81f90136079407789610c321ae430d920c8183316c5fd844700022d2c0348cb30e221194389870f06ae310c06084050126042452181bb01e21aa42b286e914890036388807108ca001c00680c9046a09c411c8bed000246c211cc097262e082c04680010e1a1c44223810305ee30cc59d87350472186431e82f30f2220343b380d300c646642ea8baa847330cc37986eb0e221c4c2b2856f0dd230b4336823885ef040c223809704160234386871100ca0bdc2ac80d30ec220743c582f9066a1864179863c866b019404b870f01de0c2418790cc85f3082c046810300ca1564069876510321f6400092d7166617548c78b4685ef01940818447012e082c04680010e1a1c445a982ef0c3218f4179878f0f22206440687770ece034c2aa933102461f82179c61b021201340348241048607840bf80b30b36021a177c065012e1c3c07790f306120c3c86242718bfe4c5c105808d0e1a07e404d80ef0c32186c1388be71806495c5af806501f2034c96b8765174e20642ea87d9231e2fda138c20b011a111c08182ef16c6079442b827085df082c046806504e207945c1855925ae034c5ac8765260a26aa138c70d06c108d60388007038209c411a925084e30e1c60042358e22119411a810300ca4c5c105808d19864a542f580d306c60f043b283b510321e6c16e82ad04d6306a11ac719165503263889317041602343868c1f17d609c463180650e32318406482350c3218f417782f30baa2ebc93c812325650bce37586f518ae178432b9193233e0aca177c0970e1e09a4135830b063a3022159c065055d08d60328beb012e1c3c07785650ade) (ReplayFast.packedGroup 6 0x1f60e58e0d00a6082407f826f011a0cc403281e103e63b6411c918300ea01f40ef8f0f007e133c08780a91f923f6426c8fcf08e219442534239824608243a4881d0ee648720efc0ff00fa133c0ef82fb0f46207c3b1878d0f5a034c11f83690a96186c2bd86cb0b663f620efc0ff00ea00fc7e4807d01260c3c05a853b1fb2138c7ed41cb824608240ddc0ff00ca4a743a141a7837625ec17d86550f4a1e8c40c881f0e9a1d8c3d6807500fa034c1b4803f0966069a0ddc18701fe0194049830f06223c3c02a80b1021e3f640b68fdb0ee6138c40e84bc82cb00cc01882a7104605920dcd10305f5031604d80c51e4a3c846958e891c7a023c202820b024605a400881b9038a06ec75f92bb011e0ccc17f826d05be3bf20ddc1e100c20ccc08581350f4a20643bb81de826b023c04982ff05fa09b418781351df906e607f8061080a023c19987830f0a2064406874d0f4e0bfc17e8005061e06e48cd8ebe837301848f884eb1bf905a60dd820b01fe01842028333248e1dcc40e874900c2023c8b587f90f522a0c17f40c58136024c032833d018a00441db8e291c8a33c4720808d041603fc202826f05fe1e943d187a91032207c3fc874d0f2a1e6c3b1878d0f5a1e1c15780d30caa152c0b485e9037239b40e58e2f088e303c1b286cb0d660c3c1888e6f1c6a1b1c02a80db01d602c430c81e10e81072e07f820b0216086c0e58445047209740bf81a30e8637aa11cc08d03c207cc0e281211bd5072e07f833d06ca0c3c8f88deb1cd6063c3a141b981fe034c1ae855b1cd239848198e5d007e01e42708e6a82d303fc04681cb03920474001812103c201d46f5817f00a605741d48e3506220a12062c33d00ca03146818e951d1e38a407f808f04de083c90a90d1252e39f43cd8183103237c43d291f1061e0bea04dc1b902d2026c7928f211a563a2471e8db50666023c202820b02460c4c17e87a510321ddc03081df82da06ee0c58f4281370edc04d8e2882d306e40b481b9011a082c0628f251e4234ac71e8db5066610140308123062606ec17e40c584160234032833d018a3d44722840504de048c0e1c2ff037747343d240c5867a019404680c5080a09bc17f87a510321e6c86840c5867a082c0628e4083733cbc7bd8ea11eb2357c72c8dcf00ca0cc4046826f01fe0824091803906260bec4bd87a50f461ea432a8819103e1fe439b874d0ec61eb43ae801500f2034c1b480a5090a12bc0d3c57d1f923f3c8198fd882d33a2474a8da31d1e019419e808b06261662064c09d05fd031669b80ff252e02f60c58f68817718642df85fc813b2d5c3c2409b84160234032833d076e39146788e411b3203fc202826f00720c4c17f87a50f461ea440c881f0ff21d343b187ad0eba01d403c80d306d20d9405080a50462133c2a586cb0afa148c7178e69023216ba008cf29076e393a006c0070dee1bac006917903850036003800d14ce08e2006c2e703820b8c1da800d000e1c3c1a38451087e089c000870d20720f6c4ee400d801a001c387834708a210fc113911524da469404880110632498c86e830f05c6000459a8b3720722ce459781230086079407b80a1038e02263aa881d0efd0046003870f068e114421f80df222a49b48d282e300022cec59e83370d2202245a9400d800e49b400082e31665001e04e8c6b001a026c0038215221e07b48968091036a1bdc3759179013a0f4405d87110022118413882b10a06140405e92530a1a2ec4031820f018a0b1c4bc8c0b17262dac02380f900ed031600880c8817b001c0da86f70dd645e404e83d101761c44008846101361c3410a912d0e261bd40dc81bb232e151204dc09d18ca001c008809d038202440da86f70dd645e41e880bb0e22118415885030136494c163850d017a14346288bed041e018c08184472286433205ec09122f22e9c5d782a9088e069a04dc007013a00440e082e10135027617480c481371c442329179017a1bdc37583d7018a02440da80bb262e0ac428185050a020aa410781df01d6036404d8beb17ce2f941db928125361e7c3fc87690e7e034c07c92a7023e027204dc20f262e45e405e809b23fa0b14081844701a643343b0830f103a26ec8dd878b03c20b2a04dc16901360b44223897921990b465b38c09186a0c54021807683bf45e405e931705520254386870f03be047409382d117ce2f945c483b704d6011c1568015243e1e7a168c70d0e1e02540ef8127221e0784107931722f202f41628103088e034c8668761061e20744dd878b059708f40c08b8b06222e3a162c0bd183e2e44604927904d6429406042a9a2f22e9c5d78ba9040a040c22390cd061e0c444dd8bac84e3024410a910f03da0784896917900021c3459f8b33151e2cbc598833300c6083c020827101421d5c40f876309e6034c5a6855720622d42138c001061e0c4c4dd8b3c834f494c03388b9176e069c21540c1823e06040b540118002004416582cd1681027602380148023001c8bc80010dee1bac1eb809d002245e40da80bb042a44b404a870d0e1e077c017822f018208e617381c08183116417180c0845f1c3c91e41bb83760ac20dcc1b9176107060008b4081830ac4000871316762d2c5998b3d076e140434880c116a60e342a2409d8002004400382e7013906ee28080c083730edc61040c1845e))) (q (ReplayFast.packedGroup 6 0x63c7b4419b80fa0044109819b03fe0d5c6818e7d068a37c41adc1991d350d5e137806502fe023c199806b0416101417a82ff0f4a1e8c40c881f0f361d8c3c687ad06ae06647dd8ed11aa203f42238243181e11ac069857f0c3e1ac42da4357841601940bf808f0666337c6fc80ff088e090c60780d308d615fc35886050b6907fe1998d2b1d123afc07f820b080a111c0ef8dfd03323ca20cdc06b03fe0194137819b1a0639f41a28df1024a05f474d82251d6a03640928053088e081407f808f0666024c1a781e106ae207c3d182fb061e0c4405a8e850752058c1ad80d30ec220743c5835286b716dc2a88eb10a7617221abc78d06a708f40c88eb2869f0364029809302ba42fc05983a904810d16223820501fe09bc032808f0666024c0c687430e921d3440e88190ec21e843c787af01a60bec121823d181e0c3c188857f03c23a143038eb0833709bc032808f066601ac105840505fe1e943d187a91032207c3fc874d0f361d8c3d6878705ea066c092817d044a0d1407f80d308d619541a784471de20d742ad8eed1dd240cc7778ee5007e138403c434f8caa03b4075820b06660d941b686bb061e1b2c85f86c703c2403430481c8868b0894092805304160ccc6898d7f02060d740698d7b0ab618246b981c90ba207840af91cb0b910bd6199808f04de101417f87a3103e1d8c3d288190f361d3439b820b00ca048406481e31a2603fc01d80d308d6005403c854b0caa11a425884cf099a3ba20cdc333011e09bc20282ff0f46207c3d687630f4a20643cd820b00ca01ac66f8df901fe111c069846b181e152c32a86cb0d62388436380db01d6066c0be41ff811e0ccc0358d2b1d123afc07f820b080a111c0ef8dfd024a05f406c82251e8a0bd440f87810f460bfc09a800f03fd0bd603087630f1a034c302824303223d0a0efc18d03c6077c11e4213811e0ccc03e801105ea09bc109817f033a06541a088190f4a0bfc2028e9a86831d346a88e07067703fc3a1421384de085c199806b02fa006c018811d024a0b446818df101fe00ec109833b1d35084e1378065011e084c75a85d51d563acc26d80790e9220743cb87a121a2109c17f433b9a0600ec07f826f011e0ccc03582f905f60c4419ac2df1d090c6629e903c85f309bc032808f0f4a1e8c40c881f0e6e1d343cd8763002a01e423580d30962133c32a854b099a3aaa168c10b012603240f082d085eb01f40088d2b1d120bd417bc19d1e510bd610b806b02fa049417a8dfc85e700ec07f8061042e023c22282f304b90bd601d811d0036101410580ff00c2023c17182f383c207143c188190e9a01d40c78f4285c7042c04982d1816602c412f81a704b9066e08e801b080a023c199809305fe03243d181e1103e02c43d684f080fb01f40cd42cb811a047409281c503ce38020cdc2e91ee501f6008807d0336067a120c6a10649067e1748f5483370ccc047826f033609040cf8da31cfa0c4c162c2fb0f46207c3d681c2833f09bc199819f1b923b44158c0f90626079414242a985520c4c6e44271823a0494064827103ca078c6c942719b52079c6fc419f84de067c189831105ba36aa0cfc19f0666023c20282ff0f46207c3d687a510321e540e18da901f20a140f38271009e37e2142c08f080a0bfc3d487f90eba032400180a083870ccc0e1427183c236a40f38df9024a05741d48ebd00860a12120c27104de023c03283330416101417f87a30f52207c3fc87630f1a1e1c15880c90392047409082e9066601ac7038ed1032e040c223824102fa034c11286011f790ac608481e123760c3c17482a98f46207c3d683331da2070e081844706c9066e137808f066601ac0888217033605f408e812f024a105c0e182a91b4637c407c831300820abe17d87a30f52207c3fc87ad0eba0d94050844509fd0aa61378333080a03240f09059055237240f38e0685530b741f6832313060c4c1888daa838701ac0cd821702fa006c08e802904de0ccc0e181e1019209c61748e9a8193023c1058405019207120e1c11120b2414c8dd80b30e561a8427e846080fb0ccc7908e890416101403e8ebf088e040c202833303863ca20efc08f0f221e34406881f0f4e1e0498341c3811e0b7477e826d0622226417f407d811e01ac10b819b02fa00bc014801b023a04bc0928dfd00fa36d407c83130082079c0dcd23305f901f6035819b0222021c03e905920a646ec05981a78e56407a03ec4cf0222023c0f081c50f061e1440c880d0fa61e9c17f82fd00260014136830f1dfa02d416e8523075a0a9c24a84871e65004603e8011018f0ba47cf401180223a547928f511c8a023410584050246019419e826f076e070a062c3331e423a2471e8db5011e082c2028063024603e418982fd0f461ea440f87f90ec61eb43c380d3038a07840f281e71d7e37f408881a120de0d94222825d04363d141ae855b1e8213b479c40118666026c0088e8f1c82082c1db8f5502460194957806505ba031c78040118666004471483b704de023c03290d10f3620643d282fb062202a674282dd1d350046137808f0666101417f87a510321e6c032833321a20ba4008409b85d23ca203ec09b018a3cbc7bd8ea11eb2357c72c807d03163f6a03ec123041203fc137808d066201940e58e0d00fa02a40d38ed88153042c8a2830f0371) (q (ReplayFast.packedGroup 6 0x1c0548e41252e05fc0c18dff00a607cc171834f073a1c241eb40c9801e026c0038011019231fc1378331076a12c43cc879d11ae131417f82fb080a0c446818e7d1d0a03fc1a284470a0e08146f88e2906b605a40f0835282d3049402a848502ba0ea40b2c709079d03261378331076a05946af84b10f3243bc46b875105f60c3c8f88e0d01920cea0b2c3b504de0cc4258879921de235c3a882ff05f610141878d0323e237c419d818f1d65026e007800700220ed404d81359ef63a547a88339080a09bc063c2ff018b1e945b882ac81530f3437883d48137067c0078331000e00441da826f09621e6446b82ff05f60c4406384050151003e0038011076a3a247978f211e4a101419c820b001e36d41bc831301f20bf43d287a711ae49bc405915d24fe1eb43ae84bb088a111c75f8f290346026c69580390a0a02840f080c51c7a085c12e81191e820da42c18078818b048c0b9409b9b6a03e479083131d12031416e90591dfa07841368284801f3a24797820b1e420ce42028f25000e00441da8093013634ac07f81691c7a01ac1798ebf088e10b40ef87c11bfa235c029812505fe0bf4134800f04da0c3c01a87c71dfa078409a80b9021e05941d48f2885e73a240b48e3d05ee3a240b48e3d042e082c202852905e607cc6fe42f39d12101410581691c7a085c179852982160ce412e8135088a1e9c93f842c85e73a24090810b02d238f41058339080a078417987c683bf08040ef411d865e0472142c3390509059600f81648a4b022c8b34077811601da290c06f20d100262aa800880cf019c867451f840644f228ec5dd0bbd146e23c906a8a3302448ac4517867a4b5a286c06f2151142e38790888183080c06040d180de0342284c2032439141e10192148a0b022c9754503866e25ea27fc70d20b901e6030807880eb018403a407b80c201ea0e2c08d03890ab603282ac814b022c05242fb811e0bea0e3c08d038d12e603384b88143022c05044b780ce12da25fc067097d0ad603282b482e7018c0b9416d80c605b20b7c06302dd05c6031817082d7018c0b544fd8122141a051c08b01450bfe04782fe85fb023c17e44f79036200a279c81b0f6d13c640d877c89df20643b844ed903a4a62275c7d10f9d13a63ff87fc899b205440444c5901a1e4200ac81f002912f640f8792802b1ccc00a41c381fa01840e144bb880a082c19c842c896b018410080ff031a00ec0f181c2896301943eb44af8246018c89b44ad843246aa24ac7010e15124e04b908a890f025c846448580b2421a236c119209511ae04c85188173024c05c40b5812602d2234c0990a3510ae04c851e858301b4160430d812e0c32182c09706090c1e04b83068613025c1844427812e4082185c09706151046387841088471c342fc44218e1a17ea20bc70d0bf9104e38685f6881f01bc266417d80d605f2043c069010d02ce04980b28163024c05840b7812602da1e4c70f082d0f063878412877b1c3c207438d812a406a0ecc09503b1075e04a81d683bb02540ee400d89f60032117c097045d0e1e0cc926686df01b480b436b80022d421abc001169d0d060008b4c85f300045a542f580022d1a165c001167d0b160008b3c8563000459b42a980022cca138c001166107260008b2e8373000459a419b80022d0a008c01118fd047644c82fa81a71d2c40f876f027503260c78fda80fb1a7438b4011802201ac03e819b01923a546a28f251ea236fc046820b00c20cf4202826f01ea0bfc3d187a9103e1fe43b1878d0f0e034c1658f73023a3b1c0f2836b039238040cc817d044a0dbc7c9411d80d6085c0ce817c81930ccc08e80c91d12368c7478e7d01160c4c13782c48193082c0dc8065019234dc6db8ec301fe00e422381e506c2070e927807481930194105808d066601ac202826f05ea0d5c13882ff02fa1e943d187a901b203b440c881f0ff21d343b187ad0eba0ac407f80d30552070c1a080c9000601d417c8386868303fc032808d03c20d041c380390626079403c92eb06d2133c29185790d9616bc77643879b5206446f0434180ca460c03a8037007205741d48daa838737e46c9831303850ac61998d130562334a17cc313050906e604683331e4234ac75f8db5080a03fc0f28039062606e208ec11d188104e61358f0105be3d5208ec2d1042e0ccc035808f023a37c47448d031b4600ec032826f01fe0c4c17d87a50f461ea440c881f0ff21d343cd87ad0eba0cec8688365014205fc09c842302fa00c417c411d811e0b4410b833300d6082c202837904de0bfc3d28819023a05f40bf819d06810476199808f080a09bc17f87a3103e1d8c3d288190f361d3439b8065041600c408e80c9070e03fc069846b0a9619541c681e70076005403c84b5099e13346eb438d8caa152c6c98039002a01e425a84cf099a38521c3ccdf03ce334a1bcc08f1b6a37f4189812103ce0bf404e81c485a3085c035819521d9066e03e801103363a546a28f251ea20234105840500c20cf413782ff0f461ea440f87f90ec61e343c38f7305a23b1c07e80d306d638040cc836b1c02049407e808d00d605f4112834f1f2607840e4836f8c0208fc0c88f9086d7023409081e303890b460358217033a05f400d811d05a1066e0cd8c4086c706647aa436183223da21aec53b0b5d084e0ce8f5483ff) (ReplayFast.packedGroup 6 0x1d240e584ed01ce0de2001c2e905f2003c0018f211d1e34dc07f80d31bfe0e1c7208209024604e47618173030e026c8c14139843204e2069ce8f024200ec0cf8ec303c60634069419f9d1e04840978e410412060c0dd412f88a60674097413b8f4a08f48ae83b5095d000e5ec8239021e04ec614800f033e154c1c380030322061c7354003870e014c100810f04da000c18780b50a7615fc136810306a60b7c78940038206043c1378065065e023c17d842d0f4a235c365880b22ba496403a92350a96000c01f84cf0b5e14ec2848e5c827704ec290423997b208e408583351852003c262819e86a700fc1a944c5840203cc2bc43b98066129a19ac11d1cf908e619a817f185209bc03282e9001e106409d81030472340c75883b91be2014c1c38e291d66080c27186230abe48d4187874f016213149424239866a04ec614800f033e05fc2798387047113ce0bf8524827705fc61482e9023a340c73e826d034606747428df11c52156c02a803b0676047c187874b01621f8c0f0813a866b30a4174800f083214842c58d03077237c41c38e29030e09b419a43b984de0cbc0c6803b067609b43a4874b1d0a44bc8c487e300aa0ab417d82ff061e02c420481e10f7a04ec279811f0771162e2908c29001e067c10081030af309bc0328553070e08e40c38e690af215fe16f8e348af30cbc0478311007a0bec21687a511ae202c92c857d00f108e616f826d02063c6471a8239246a138c78d455f865e023c17d842d0f4a235c40592590afa48d22a9c525031a064470f452585be1492290cc2905d20be4007811d1a0639f410c845304ba04e40f08df1025e00ec7148183023e034e069833a86f315441bc82271f250de62a5855301e20d547ca432182860a3401a423d84021e9c262823d088a10ea008c0110ed9067e1748b48823b2fe408e83791852003c0cf80db023203fc137832f064214847dc8dc9062600e417d842d0f4a49bc405875d00f2160c28245218abe086407f826f065e114c1c381cb0eaa1d2429083130072141421680790b0632a22afc26f065e15e46e483130abe462417d4579843209bc19784530396157c6c9818f1bc1157e3a4875501fe0c4c01c8505014210b403c81e70b063872190c0ff04de0cbc190821901fe0cbc22981cb0e9201d491a80391bbe138c6f041cb84de44bc8c482ad05fe0ed42018438833f04741bc80ff185209bc197800f033e072c0bf81a30643372418980390641072e10c826f055e072c6e483870a4336640c58de0839709bc10c82af04da36ac16f8dc8838b1744290419f823a0de461481c502fe067c0bf819d0ab60c4c6c981cb1b31156e137832f0a060bec32a87a51016156a0e2cc2904de0de40078219055e04740e28dc8855f03fc197808f062600e415741c58432114c0fd825c833f09bc1978dc91c0e0c4c19d92b105f5047608e8ed1023a003c1bc819f038a37e41c38e2f03163bba0e2c18f1ddd067e08e83791da209b416f8ebc813b071404e82fe823b0de407f8c2904de023c00782190216067c0bf855f0af247c40f9830f04ba111408e45799c0e063c7dd4575a0be0a9a2afc17f02160864229825d03e604bc2af8183031e39aa2afcdeb0316387a294c57107ab11c4207419f833e31a42948055021603fc137832f034606742af879921de235c3a882fb067648d41ea830f1c3e138c05a853b1c39157e085826f065e21bc32a855b0e921d2c8c487e305f60c3c05881e10abe048401d813a8abf44842428dea8ab703fc19d923507aa387c27184db1c3a40cc70a452984da3c2c13681a3033a37ec0e58e34833f067c63443d581fe0cec03a803f1c2109b607f832f062209b20cfc10b043209bc197845304ba07cc292819f0e9244bc8c482ad07aa0bfa0cfc10b04ba07cc07f8001067648d40cf8e1d09c6387a292c5250622304a292c0ff04de0cbc13682fb1bf61e94405833a825f0efc097419f833e40f413244bb880603bc21c44b5844612c6092817c890b0824091816c885b0cbc8b082fa86f30de45a443d5880642c21e6c4b1127e12ba1bcc2e918d10d8e4058074838708040f1803b03850d8623884a686b711c4254435382460d3e03a83458e924484284426d84da00f4190c2fb256201d218cc04304da0bf6050923105f50bde8ae816c85e7046412f42e389d6112a109c47708ea1bfa0efc055064214fc05a419f8642067c47f835f123d067e02a8321016a1a6449a416986aa110209cc1a3033d04be8e3812f082a10ea063c07501371d24008d12102d9003e0038011001e026c74a8f511ef609bc19c8405076a031a09ac4e90c49032607c8043062e149204dc09b1881031608c85ac8137003c13783310136001c00883b5018a368c18982fb0f4a2dc425840c584de0cc406282ff05f610141898dce8137003c0038011076a04d404d800f000e00441da80c91d1e3d6469b820b02723b0c2238507096a39046ff836306c205a20b9c2df1e0105a61da85071c823d64223833102e60ab4002826b02d2070a0b9c3b50a0e39047ac844701fe1e7487784c50ea208f48c1816983c205a4780413981fe0cc40b98213066203fc0b983b5000e04e40ef42858b660c642d741df842e067c6ff8331055a43bc3a881ff03bd067e029819e83bf03fc19d80751bfe00dc0cfc1f305c505ce7ac820b076a)))) (q (q (ReplayFast.packedGroup 6 0x10e43c1819d07fe21823c1c7830f4a21823d3c1bf1d2d1e96049809516da2f44467888903ce054c5ca478381c6038406f80d5092a1c8c390878d0c32098c36287a50f06216442d885f10ba180c3548fe68f0706fc3c147a58132025c04a8e8d1d423a8c7528e791d4e187c34888e08f0722dc46888dd11b61aa411b8ee0833b06740cc87828f371dcc3cd87968f3b0ffc24a479b8ee61e6c392879c8f371dcc06f802902fa1e6c3ce47a3812e02545e447a18d360c9a3cfc4cd0f7d1e76214889c8f370ff424a47978852107c44847958c7e1bfa3bcc093012a1de23c9c29506511e0e04980950f031e0c3c08df503ce36923c1c7831cf11e462d985448f1b026404a878b8b7e105a3c3c093012a1e2416881fa8ee71dcc42a878705a21e26049809503f11e1e3b988550eff024c04a81fa8ee71dfc3b988b50f0b1c04392870a8eff1dfc45a47839bda07a46cf478183c607946c7477f8052037c1ff817c8efb180c45347739146223406f80e108721dcc451888d01be038421c8093012a0b4421287799d2e37140f38e028ee7024c3b984250eef37140f28eca8ee702542128e968ee3015c05a476f8e220a0613f82810dfd1dae37f828108290a162388284897f15642378657097d155e048855709d91da607c8103198d1d9e1f78765829e0eca3b1c7612012188477747618c3a188c778475f843e10340eb475d822e086c078475b9f5a137c7df47579c12137c702475580a2021a3a9c5c10ba611f437f474380d61d0a3a7c63b082917be44b85ee8e9b060c0c78e468e8701bc2f14741865e0cc46d8473f81b6099239ec1e702791cee1b187588e7349240504737812e0d340784735868e1102399c063220d1cc695892428e5f0c4c38cc26f24851b9e02e80348dc3191438386fe8db7037406d86c48c1b15a430646cd8406457c0b846bd881a121a35dc7f3099a1aa434946b985e21aa47ae46b7885e0e641de46278c4e119a359c5732081182e12c860a8c4f031c31e44e98c4e13a441546b186fa119a355c3f507591a960a583ac8cef0a541d5466982a60fbc1d646618e4a1c5a0b3c12703ad05860b3801b02c119562dc90a08c770d3422046258b721722306c479081d182e31e863908ce031c23146098e1a1c5a255c7210e2d128e251801f0955181e08780b48c0b1bec32946018b72172a2fec393082917ee15083b08bf30e4c1d845f78e1217921e8c70907a1177614e83b28ba31cac31a45b58e4e1c5a2d2c7270b4a18f22d1c5b70b95167624d86528b371c240bb83d08b33095423145938e1205dc2ef459183aa108a2c7c7290716119a2c6c7290e2d162e3218641006915fe2dc84128af307542afc5bf0845156e0ac83b08aa720943c4452b84e60c1a292c37d08c114861a6840d23f5140e049810b01e113ce02b80b2898b22f447593428973040407a80ff1b81107625c841d00f1076e10d811903b512ee2578f8b09c23dfa257c4d509b63e12256c04d0165121630a85bf082510b610e812d03ad101610e83cd833205f20b5c20f076e05aa1e5c5bf0c1e104a1c3c1b302f90de6093821503da075a1a9c0ef0b5d0ce605781f8866b192437f431988fa11ec37f41bd811e0ce420281bc85fb117438b42fb8ac6103a16ec5b70b91072e0f981ca855f09ac8c18869055909b61c883aa800709b4001428589ce103a136c2e518d108a60cc815c83ff08940be41cb832a09720e1c6e70dc21c5a0cfc0f502e700e403a413b81de16b209cc43f025f110408ec3990829034e21980f0818f0d1c1138228817b1a6438b4037844e00da04ec15f02ce04a41d5407b8b6e4282032c213095100fe1e583c50dfd00de1aa90568007000c634400f928208fa001cc590006003c6148331006e040c0328e8f1b4609bc18982fb0f4a202c01f8df1070e38a41748d030072061c03a403f820607a4020803e80cb01ec620833104de2dd401c806480f701ec1748d36813714ac051407b813601ec04e818905d235f204dc09b00f602761748cd319e201041c38cde813709bc19882e9024608040818cd30626079417d809d080604ea03dc26f066201941748cd280cb040c0f2803f86260bf201bcc290662000c00780371d1e368c73e826f062603e410c82fb0f4a49bc405875d007e340c01c807500f21414216817f0b060abc08c8eb0807f0b742568e8503c20c6201bc003001e04746db82e91a6e00dc05e8e41070e07fc6ff403785d234dc01c80f900ea1d2c86580371c820e1c6ff81e701420c5c0b94037807201d43a491210909000e00782e905f2000c7928e951ea2351403d8ec701a6026c7c780d301fa0804046803700ea1d2c3f1803f1c8a0e1c700812103c604f201fc123018d00de087833704de019401b803f1f0214ec05a830f05f6140c3d288d70caa202c92c9033246a12cc7c340d3831a061c70083871c89026e07e82010126026c7228223070e380401d80fd0402023419b81c300ea11143a480d301b6072a04dc123018e00f416f8f0680f73a547a8812f02723914700818300760234104819f02460cdc13783cd076a09b404d807a84db114c10c84cf04da078404e84bb047109b6142805704d908e60dd8238850b042c059853b04db3e442708f80847b158c2d6423982160a120ddc6e30dbe1c5a0cfc453021608640498f8f01a7040419b806500ea) (q (ReplayFast.packedGroup 6 0x186c1b5457b8c36203407480e500de01ac46685e30c321ea4300436b8136203400587a9099e0dac07480d700d215ec6c144fd84d600f407e818700ea1d2c25e8288826b0b947cb40c985660ed440c409b8f32136c2c484fd0016133c40680e901ae01b404d85b31e8e0b7c78e803d04d60b947cb80ff066203244288075055e0fe41f38749103244bc15940c980da3d1c198806b1ce2039406b817f030e3bcc12f826503c207cc22280c91bc5026e3cc84db0016203433c88ed013604d438d409b89b6133c1b5806d0cae026c7a347998b1220343cc87a98bce23344288153110d1e6600584cf06d603a406b806f0fe63fea371c70510291b362c682648b1316240378b988b13002c26d836b099e1fd471145098f521c5a27ec00b099e0dac07480d709fa1fcc70444fd89fa002c267836b01d2035c2848fbf0af716cc04dc7a901351426037800b099e0dac07480e501ae136c2708fb11f6a3ea42d985ad0f5214b437180bb0fa20de227ec06b09fa179c72981871da913f6406806b00d206c442844bf89aa3eaa04dc6e30e2d002e03780690136002c6a784e31f650ad615a8e7b03ce369a15ac1e903c636820b8c67f094d002e13784df09c6026c2bd85810b12161c267800b02fe0ad4411836b101a039406b806f00da01ac013801704be09940f6845b08a612fc38b8171094e396c7988fc70a2e3aa225fc7170d3a1a5c46542b5801609bc271809b00de01ac15a81831cc90ad604d826f09c601bc70c41718d3223ca005c26f09be138c04d85810b12133c0378027002e002c09182b502e212a47f642b581d201ac034882503561804831417182e2137c271806f1fd905c6271865100de01b40358069002e399479e8e1903563c5c01d811f04d6460c3a4874b2242432c25e816d02d60a1c1048fd3061e3abc22987dd04ce376c0f080a282472034428400b84de137c271809b0af61624267880d10a201bc013801703463fb4775800b056a12a2005c06b00de3994101806d1e7a00943288f17007a460c13587490e96448425e850902e20a1c0058123076e0c3c28f8eaf1fa60cdc35e8f66856b01bc0368f3d00d6399407380e5102a1c2436683f908823f4a137c09b101a01bc034826f0bce188c46688511a22068c2d1426f813601a40378d768137161c04d880d11e5026e2c485810af6135c26c885d0e521b5c04d826f056a01b40348d2e856b16fc2f48069097e17d46c582b51af912fe07380e500de01ac0348d8d0bca195c384870508821fbc44a42b588de12fc87384fc84df16242bd84d709b2217439486d70136157c07280e700da01ac0348cf51a5e202468387090a2e11046b1409b81d20394036806b00d2017c01386191a6233dc6c6833f013634240468209259249949a184bf1afd026e07480e50c3201a40368d311b1a195c037806b01361fbc13785e50e121c1444a426f80de01b403586ef0df21bf433683d71129026e01180e5215601a40368d311b1a195c19f80e901ce009c20684411a7a0ed413782b50f32026c9a18d7e90bb217403484d109b2135c6b7485f88de13f242ec4cf10b20dac38b46cd80be0edc19e88330d990dae07480e500d21c3430c836a90b3009c00b86990c9e129a20ec8571a9d004e42c8892800b004c002841c90b7137c0c18e4a90b3161c44d485789b2137c7d44855804e005c32784a890571a7c38b482580de01a46c484d92001208e037806b09b239940c38eea903f1c0440a481d80de01b403484d709c634a240dc06f00d2362c32b8d7690330394037806b1ce23fec1db86571fba05a4808480981d20394037806b1012186240ac06f00d616dc2f0480d8e8603a4072806f00d6186438088098b7e17823fec7fd00d601a4401cd55031233aa3ffc18119d51ff60348d0c8ff31fe40c3818d1bcd1fe66f981831c551fde0c38ed68f5303a406b87a88feb035c07487f3837616ca3f7c06b00d233dc1db8d64826b04d441547df884a1c7c3d5c4490c0b13ac41645198d3e0a8417fc6050755083634184a881f703a406b87aa813741ec46b86910a320bfc2f484032155019e03382b2811303ec10681e70bd6026c04487de8fdb09ac19f82b2809b013408480868fd7418420747e98ae2103a3f3c0dd01b61b223f0c53508e611aa3efc12103ce071a2f9c5f32155018e031821110e11f7608581ef01611f6e2e084810dfd0ad619b82b48a23144424247d9815e1a842a247d783f207f409390aa8fab15b424084688fa7029c0fc47d18e1e1c5a3e7c5b70e121bfa3e4c70307d21c2a3e3c7090bbd1f161ee909c8f871aec2f647c183f207dc02980b48f7f1c242ed47bd872e051c1d845ed8c0617b23dbc42508951ed602b80b88f631ec43d147b38126025c34f82a106511ec6049809706fa0a5419147a5852a0eca3d1c7a30f4a22d23d1c7a50f6223c43b988df10ea024c04a82f10f4606fc430888902b207ea3d8c7a5119d1eae36c85b28f531b7c2d947a58e4a10e424a479b84b2119a042c08503611e1e80e871c8f071a5c38b443987f610e23bbc093012a1dda177c70505dd1de607080df0132110c003477784aa07e23b9c099012a16e420b443987da22220cec43901c2037c3c3879b088600a406f817d033a1e144308093012a1de474b82d10eed06761fe819d10c110e63cd87870ee600a406f817d01c2) (ReplayFast.packedGroup 6 0x3efa04dcfb300ef138c7d8400d8f52003404d84d909b6041403b82e51f7d01de26784d509b601dc000817303eb05a438b417385ca3eb2082c00d01361ea403b810509b6135400084cf01d2039c06b806d00d6017c012871702d23fdc72f8f37095e18bc0dd852f01fe0cc477385af1fe6080c29186a10a7a15541838dd505f23d82082c4db09aa136400084cf0e823fd204dc1f50f52003403b8001099e01bc0358027002e026c08284e109c63fac7d88e6305be062c31e8f1503461c5c172864f1f12129c350853f107e0c5c6ec410580de00042678ffb09be1d047f6409b80d601bc04d8e650f520034082862f1dd601b479e8fb305be13f478b409b8f52003403b8001099e01bc270809b1f520dac159859f0fdd05c60b885ae82d303a406b853910b216ba04dc00d013600040dd409b801a13843d481050c5e01dc04d84cf00de0ab4771816905ca12ea0b4c06f00d6396c101818701fa01b479880d701d216bc0008507076a0edc7e38169088a090c38b878f0a7a202c0b98dd282d301bc0368f310662035c07485af0a46000407380e500be00940b48ff10e2e14bc350853d1fd20c1c6e985591ebe0be601c82f8855b035c26780e90b5e1ea40068077000214e438b403d81fe01bc0368efb1b6600f418b873b0a09041603b8001099e03a406b806f200213842718fef0af63ff203bc06f00ee033c08282ad0c5a0b947c642ad80de0b947c484e31f15033e26c84db019e18b409a8fbe819f3f0c1728f9880ef1c9c26780e901ae01b4035805f01fe033c26c84d509b60ab42be8fc31fee403c73a82df0c6616bc78f8ef70a4614ec01e820300ee37922bec72b01ce039403586310c5a3bcc7388507076a0edc2208fdc855b3d2c3168f46819f01bc0368105019e3cfc316835c820b3ecc7da84e30c5a3ec2067c0cf0662041407f806f055a0b7c78b42ad8316138c156820f26390ab6391872b01ce039403782ad08820f9c42840cf8662041407f87230e56039c072806f019e15f43ee818b09c60abc1da83b708820ab22bec3311072147a082c06f00d6399473384e30c5a398a067c33101fe1c8c39580cf020a1da42be88c08ed31cac07380e500de1da43ee818b263a0abc15687fd876a11023eed0010c623baa3b4c06f00d638b43188e668afb0cc407f872b01ce0394037806b088e0ab422083b50a0e0abc0c88e64855b3f443168fd4820b01bc2718ca0801b1ea4267806f00d601a43a1832f001a16241568d7706ba35d467784dd1ad20b7c68f826b0e821cac39387230c620b946888d43031204144288769088e1f742be88be8ed301a403780e701ca35741f38440855b16240348743065e133c3b48d8309a2153c6b782df1a461d0403680691a5e09ac0358cf501ce039402f872b0e4618c41728d171a92080c08283310fba358c22083b5055a2dc441c91ac8fbb0cc4101805f076e111c156883521c51da62c480690e860cbc26780e701ca01ac26b84d319e635b43a0872b0e4618c41728d151a8e062442888c1088e0f9c2208d608e830dac38b88590c9e1f722c4c06f00d2353c6aa84d71aa500363d4874300d601a4316862f001a06c43fe849510a1003600680d7099e03a42c485ae8567035c1594589865e06ea21ec0d7099e0ace07485af004e005c0b8404b802e181c021c69b0e2d00363d487430c5e0cbc267806b00d2003416f804319ea345c6918d6f0406012c1728d49020610f481d4077866209ac18b8077014a12cc3ac8b71056510f603680691a5e0cc40378d770a46039c02f80250a5e1a8429e8d7d060e335c2aa843c80871ea43a1800d05be18bc316832f01ce01bc0358069004a010c6778d1103120b946a187170d4214f41838cd1102a20fc1f98862808718bc267806b00d2134c6768d0f04060b946a08103207601a40368d270662347429180e700be009429786a10a7a35ac1838ccf0aaa20540218076887b205403b432f80de01ac21e400d8a7214ec29685230f521d0c317862d01360b7c2c487d1065e40ec034800d05950cbe222835906562064034876901ce01bc035805f004a0c144188741065e208c68f8ce71a46342c6908203103a1554888482380864594052481d8312080c121432f80da01a4198832f1a491d06034876900de01b4035805f19a2331c6698cc50e82080c2aa90cc9033039c0348025061e0c1440a8cc90622332a2c4c5390a5a1ea43a185892075205618983171a351fbe24d87dd8dc6207c347458981ce0394387843f000d15ee0dd87170a7216ba17cc31300ed0036074806d00d2009c9a2800d05f114be07480d70dbe14bc2d7435d80de01b479e881d1e7509c678b84e31e2907d62bd806f00d233740fa8e1709c638620fac06900de15ec66e8e1b099e1ea470c84e11c1e01a40378cdd00d637a470c818b0c5e06ac6fb8271004e005c2d1860f094a0d7429d8def03ea16246c847a981361e6640688e28af715ec26787990f5201a413887f48f53136c26c8e228f33133c2bd84d509b613643cc435d81d2039406b802303b207f40dd835c8f3338942d18e2300d209c4316836b1c2516260f2883a8af701a4672857b101a338c26b84d319c2162466d457b813601a467280690af6135c2698ce119b6238c2c4c06904e2133c2d1862d06d515ee0348ce286d7215438b409b80d2186c04d857b19c6))) (q (q (ReplayFast.packedGroup 6 0x6146aa4023801601ac0348ceb09b6394a00ac6cd0b65003e0b98069001e002c00a82f91aa9005603481c1099e03a406b87f3087a148c0068069001e133c0e08011199a01040358ceb023e0244686820300920bdc3ac401182d203a406b853b0b5a16d42d7400f801e03f407f80f50016136403481c1099e00447ba8dbb027a3b12008c00f01ea002c26a84db099e03a406b81730dca16bc6e6853b1f59003e006803b00ea05cc007801100d20704267802280231d24890874b001a00ec00584db026e133c036806b00d2017c0d4882f002a3b547298f2b01420304101811f1f7615542378010802b003403587492242002c26c8ed31ca2080c08f816c8023005415584ec801f002c26a84db1f59002e008806f001e002c03482f5099e026c011c0910fe9003e0058011001a133c07480d700de01ac013801705ca003c01e874d1f16138c7c4817100de01a417a813d1b7a03d401d852300461d2c03a402381ea01bc0358e4300da3c8c01d80232196028c05282df03c2079c7828e93062a08fc7a782af0ebe0edc7bc403d899e003c005800d002200ec037806905ea077c0c1803d027a0d7419d874b097a0b7c138826b0511028601380170a5a40a430084a4807b077c0c1803b099e01bc01e835d06761d2c25e82df04e202846ec84e31bb502861358317050d00f607480d7004e005c0b8852d0a46060c07f803b00de01a417a80750e921d2c89090cb05be00f419880a103d206ec23640a180de009405180a503ce14bc187831301423a0c35e8efe83d301bc02f8ddd1bae08442ab41df81fe00ec037806905ea133c0358e6509c6063c73180750e961d448659153027a365c0ef8523014a0c5c16f8e3283bf01ac037806d1c760cc407480d7004e005c2d784a70d9619441b483171c6504f60748238814301bc0358e331e1a047c0b5400f802201bc00580a1001d03de1af844e81430284048c62f0e85012e1f6887a801f003c27184e11fd5003e7f684df1ff5002e005806f17e9002e008806f00d6012c04880f70016080c73184e31cc9002e008800d031a01bc036806b00163cec7318f89023e099a005c011001a063407e803b0016003a07bc091002203f4006803b00de01ac07b800b05ca04f4726400b8c36002a07bc04b00220034035806f1cc6047c0c680fd00760d3a048c04b002200340c680fd01ca035c037806d00d6008c00b81e103d2078c0488f3b1cc6376475682030162075c187840301ee0c7c18d8f151eca460c13583370e6103de01180e503ae100c035806f1cc601b479d8f89047e0cec98e87491fa246243af87191ec9024600681e903c200440c680fd00de035c036806b00be005c26f81df01ee393471d8d971cb602cc0588535061e0b947308e43047e02442a6833b0e921d442769153045a0d9207bc02303c20394006801109be077c0eb81e900de035c036801704123c9c6d98f31016602c417285350a7e3c8c79c80910a9a0ab407b840d1df63cb4199851e855b0b948e14209801a047c0f0801109be077c0f4818d00de08246e382e51b7a099e1a2833a8413012c008800d04120b940b9420984ce08fc06b8017016602c435080e50046076410184df031a03f4037806905ea14d42fa8f7f1fde1c5c28386210aa24c741da82091f8e0ab441b4267847e0394011820303ae138c0c680fd00de099c104854d1ff1099e04780911ec6103498e8fce847f01bc0118331067a0cdc7bc875f1e9d0826101818d01fa00ec02f913a83bf078c0f0818d01fa01bc06b806d00d6017c00b82b51d0e3a647138ea90166080c29a8eab05ca02442a68e9306760cc4899413d84061562025c1df040601ac03782071cce0044006818d00d20bd409b84cf014240ec09e81ab009607f441d41df83be028607480d7099e16cc03780690141077e008800d031a03f401d81df06c61e3a0efc61b002200340c680fd047e04f6037800d002204f40f484cf03be05a46e984e11bb5077e037806905ea40ec3a1413d83c6078407280d70046005c059853b0a6204f41e581d8827b01bc75484e11d5d00460378069001a353c0088d7680171884005404983d2012207bc0d7002e0c7405840a185ea06ea024c0f70145011e3188742802301a4037806b19de061409b80e500461cf40088cd1008e34040ec81ef017d011e034806f00d633bc0c281370e7a004466882f501ae005c02380b301620124350806f00d6178c38b845b0c62099a024c06900de01ac6778185026e34440d581e31075011e034806f00d633bc0c2811f041205b43ba87e322560044668813701d2078409e81c70092011c6b48d1f0fc235cc2f58d79014202fe0d585a3108d028606b81df00d201bc17a80e901ca1c5c3188618802301a4037806b19de047c0508d010412004432c40a1808201a4037806b19de047c0368d2901ca008c0ec90ab03c204f43b684ef22421d640b5816d1aba02fc20680a10a7a34d239ec06f00d618042f1860f0e772034466465980821cf2044c0490111162637c85cc8a7b0c4c18a8d4305ae347a025c71501d2035c29e804b0b5d15ee1db85068ab3061c007c00f00e914be18b80a48a0b1abc32c44fd8d5e12ee212871c895f1bf437885e485f3136c2698d4c801b0034159c5ff0e850ab607380e50e561102121d1d3059505ce03785890137026c26d810589b2) (ReplayFast.packedGroup 6 0x7f40fb877103a2035c01a459f8b3e3f7c3118ede8b3f187c30e8eda8afb3b747ee86211fc515661cf83a100690bd684288bd05ea17922abc1f703f6042c132454f8936153623984688a7b1c3c1cf86430dfd14be28087c2819f1c2406745238a020ff228fc697095514263d5871c8a0f03ac113909089ff1a743e844ef86be1b4202fc70f006a0e7c02f44ed88e610aa267c17d0bc912f634d87d0893f1c3c24f443d8d1210f2259c7070c8e1bfa256c053021a02c2254c41508220d3418344a589360b7224fc3990f9d124e2dc85c90c02113e239844b80b6129a21ec67f13d5109e38286fe881b1c1c02f436580ba01642e642398d6a08e41b240498d360122202c44107790ff61b290e50d6a1c6a1f1c307077904be0ec812f07810f361c58460876b1c1c1e943878b7e1efa1b5c0eb04b90da6382879486cb1ad4349405580aa02ca1b1c35906490d7608780b2869f1204324434b88f215a423442e385c620b21a2c299064904be0ec812e867714b42b085c90b7616e49a140c98192178a199c237046224b2190c0990d5a17242e58473028a00d2081c099006a057408141e983d2257a18ec0ed08810c6e04c85cb024e00d423985c885f3126c2e442f78016231a17ac0ed02f90b5e10f843e856b170401a42ab93e20aac4f142b38b6604640fc420d8e4e0832157c7050bb50ab637c86ed0bb509c637e827085571f0c4ef41f586fa07d2154c6a90d6a2aea144c6a90d6a2bd2143c035074209e62e186fe84e31bc42ed40e78eb63552012c02501ce0c32137c0eb04c909ae20f8a6a84cf0df4195423f81422af211cc4cd045b20a438e4211893e083e1518652841b167c31a42098d5e1c72024c3850091080e14c865283eb0a6419541e9846624720f3c27906960c320efc37f0655072e410871c837b1c0439641ab844a0e1a0c0c29b064105ce10581bc801304040044171884a1c7a0b7c12d080905b61f685dc8003000427f416b8e1a1c3c0ee803121d203b49a1821f000d05a61c983bc8137088404d413d8e46125209ac14b0f8904ce1fe878482470d2c213411f8e1e1de2083c6790d16103a081c4730b99001632b800481f7075421040f983aa108c37e841481d3036c06e8307006611a2072c1d500d9033e1cc83ce81931efc16840c1824a006c01885a3095102fe1c9841080cf043c05b4005800a019a052c5730147089c30c40a18d5e1aa455c403d807200f204dc1330be5024608484ac80db16e4211406b8442059a02fc6ff0426012e323803480931ca437440478cbe1fa2020c279092500f607a873900e9008e10b810b0395004e3938042802304941dd83cc801f1afc07786c0801b015c058400b81d2035c036806b00d2133c006800b001e004c154802309b600ec26a84d91c7e397c738801105ca366c72380f5007a16b407d85231cee195c16f8e370a5e48bc3f6403d80d6004c005800d0046136c26780690552136473884d51cbe05a4159903b1ce9008e0358069026e133c67a84d709a633cc676816900461d0c0358069055240ea013c7050d1d005e0f780b2802b04dc2d14013802a002c00984d909b6005c0368f47001a003c159900f004e18f409a806d1e8e060c08f80ff06760cc43a49121225e0b7c0b58f1d1fba0abc13584530191009e00584d909b615f40674017801a004c0c1813700d601a405f8091002b0acc00587990026136c006818309b2047c007813700da01ac034880d10a206ac115862b100213ac00a8f4707f223041728f9706761d24890816b0895005626780010fe9004e00681370046002c00984d309ae01a400a8d6d001a061409b84cf007a009c00b85a3041900f60348341026e01bc03588510356178c2d1863106d500560068013026e005404880238b461cea00ac185026e133c037806b00d206ac2f1832f024618b40fa81370b9e211a009c00d001604dc0358069002600540d580230966213c37188468047004c034800d026e01ac00a81ab105e345c007820300da01a4697811f05ca352419881030e6500562678069001600546c184d11ade00f40068137004500f60728069001a003c08f8013001600546c1854f0096358c01e80e70ffa003c005801500d2360c006811f0026153c01e804901ca035c131804104ca011c02f9157042209bc1f38892808f01b40348d2f0662011a024c0690091012e03480e501ae00f4131804100da34bc02f833d076e083c8ab8049820e011e1728d488083022c0468cd703de341a01ec06d00d234bc02f845908a635246b18331020e0edc1079157105e0f8c419401580d20d5c26780e901ae02442d980150e52142200ac4cf01d2035c0068013012216b429185b300da01a4697811f001e039413181e1002a335c020803d0eea1dec86590ef014603e46a486dd1b16206c16b87ed1a4500f6034806d1a5e039c072816b02de1ff46b1401580d20d5c267813c802701a4007800b001a039406b817f0302345c0098d6f09a2360c00a809104c9005609b85cf0095004e034800d0302345c0bf806d1a5e0d5c0078137099e039406b80151b0600f4132845b08a6358c1db8717099e01b4035885510b2172c00986ef0dfa0f5a01ec4cf00d2003409b81811a2e008e01185a310a9008e0348357008e1c5a00ac06906ae02440b480e901ca035c00a400f801a01a400780230306)) (q (ReplayFast.packedGroup 6 0x26420b483182f220be2f087df0bbd20960bc83d28f2b1e1c3ca482382ee164c410c6fd07a1207e37880e88a3f025404b80df01c204e428f481da22a001a3a5d12b0e95206e20f89069033089c21f44858826105c242822101e11de62508778902f1dfc0a685f486cf0d9c003426f81b609ba40ac2152155203e2e08482901b0e643b4454f8e12153a1bac32906560dd418647cd854a1f32404c1fd03f2050c40447ff8c1e157a3fcc7f91a1a1ffc66c42cb8a0208e2061c2cb0186072213cc70504f1202604a80349003025404b84148fdf02643f747fd844e10423fdc7fb1ea6370c18a8f088ff71fec18883171b711fee6d683131e051cc60a5826483a7074c39847418e2e49040fc442181761082162c0d90e81030e86e80c306260b12139c27306151fd61c983ac8fe718643df412d843a04b40be47f188c61fa610f90aa865f0cbc0fc81fd012a1fa409391df00b6001c3f7c47300691fb6215864108e6194a2cbc5970dd11e663cc89868fd300cc017870d2156440407687e3a68a001a3f0c3550d911f7e2b7840e8fbb144c2a047d18dc6105a0e7c1cf08451f36812878f0f991d4638387870dfd1d363a8874c8f9b050c1d647c5883e27d23d5c4710f1d1ea606d80d9087d1e664e182f113dd1e5638482788f23050c01a478f872a0e5c01a477989221de23c3c39b0f0d1e36076840e8f0f0e7401a477b8aca16b23bcc1590ef118062dc841703e21802399c7330aad1d365238429142d082e495874d15a500267df8fbb1e563e8c7d98d551f8a3a7c19f8657041600223bcc7bd07620e5401a4775942a1ad4509477182b20eca3b6c7090b860e7437f476b8d5a00d40a285ca8ed31c2484f475f82ee02a23adc14b0765111e7d18f77088e3b523acca390852282a3a8c425083e28123a7c17b0bed04a6094812b0dfd1cfe06e80ed04c91cee10c843e8e67086c0fb47318b8e108a218c9d30b022732069c43101a51bbe16d83aa8dcb0fec09e408582ee0f9c04244c58a8a1314287905a8d9b11c4355c5e103fe176a33ac24703da18ea337c2d10bc118a629c863c8be7036c06c84408bdf0adc1e9458f87da163a2f6c4ab075517762e087db090516860dd863c8b2b0fa409e457985920f4a22ac42505c612ea06bc5a10b2a03c2050c0d708aa0284579445581ae02844f580a101ae0e4c22a81590762142c0ea8ae9036a0eb42bc83ed151915e62bc83db145515e630185ef02e10bd633782f486f71ca41bd84668a0f1c1437f804b8c8a012a27fc1d5082113a624685cc879b1ca41e644ab851a0a6c01a44558142035c56d43fd8e121b3207dc5c10dc1028605080d715a203ec4f043f78f0e203a1d0c35f0f550286050814987f61e12056c4e90e3d028606b80ad014211540a489d113ce180c280852f07fa279433a89e88293052422a83f70f962b0c1d08ad715b224a42808687047617b455087f10b021fec314445593b61f2c5664149938a1f2c53e40a181ae1c3c0a480a113d21f2c56c40a181ae1154050909713ad028622a80d713ce035c05684550bea27144c280d713b61aa4301880d0e02275c03d85b705ba168c0a28157091a017c39880a088ab035c1fb87cb14fa0e864d1892915ae0d7c11d86a90da2205c27580f682931a6425540cf86be1f7a056c1d5015a1c043c685790b7e185c30a841708aa0d2c234839307320e8400f84730dde033c16e80db02c602d40fc81950bc102b60ea87010f1a15e42df8617082e203428984550732156405686ef02921cfc0fc44558e1e1dac254445387d61c2a0a4c149015a07ea07dc39302b21aaa074c5df0bc215bc30c40d78e66035c0ea85f3072602fc39d850b0952419401980e909fe115407d40e981ae0e4c0ea850b017e10541a69065095203a42bc86e50a0e110207dc1d50bb903a60ea870f0866114c3e080dd01d202ec07d474d8bce2a8a3a4c7450f991d0607685ac8e7b0e4c85746bd87de1a92337c56b1179035e34186bd072642bc06b454f8b821bfa06bc6830a9e1a0c06b8ad301ae1a0c5678adf0cde1404562466f8c061f0c1fe8add0cde2b8239dc155054a0ec239cc05703f51b4e35484ba8c77105431d841081430d7c36986d10b0e0282399c6830d791cc6407901d0e351c6638a84668ddf110484846e58b7e1c2429e46e38ad611a236ec2ed0d291b361f3909e8d6f0fe40d940cf83ee07ec08580b480831adc020842f019d1b0624786528d7f42142ed46bd81ae276232cc2d1206917ce37d8643095117762bc85bf0f1a185c2ee86f10e121d3a2eec70f0dfe20242ac454f89fe19fc396450781be141a291c0930132035407187908a3f025401083c0855715641de428f8b661502072c643051e194a06bc2dd0936124425082ab01ca0e4c1fb8159075a1dfc1d883f10526142c2ee85f3039a035c13240e585ba126c24b870f0556147c2d5849101ca10ac25085b7212e207c380853d0be6148c442888310f2210443b887d0c5a179c280900285571f2c16e80e50555148e440887f0be503962dc80e503aa105c2b5854e85570b7424d8523055518b62c285871391148e16e849b0cde278c4ea89ef13be27b430185228c571a9c34a461d843207da155c9ef13be275428082aa878310441e080970ab1186e04a8097078117d606a80df04ca1e222f9c559006a074425445dd8efe) (ReplayFast.packedGroup 6 0x11cc29a84a689a71aec47684db09ae134c6b646bb8d7625b427084dd1ae925b67f584e31ad11aee35d8fec883b10747d8496782ae05140254965844a12524b0c23702c5257624c85cc8c4f27bc34189e68b331cac313859892b715cc36249598b6e176a4abc5a30b6e19642e446bb8d763fea1a2c69f06fa0d1208cc1190b5e18d24aac95516161ad458649558d521abc58445258a4a352a3a1c7050bc11b3e0b2817c8cb71ad432d41cf8c2e073a1fbc3f70d9d023e047919c881b16e43b9870d0b46183c3ff83cb0d26049c3a184730a9a147431b82d1085a03241cc840d0c19196631a86590c71045e08b826492a7178409286aa8aa70bac220c35105810f7e10f844084db0f7c13641eb837e08c420d81eb0aa6102223bc3ab0de21c2a112c5b70b46172402d84a7006211dc23984710bb617841128199238e05f400880070f9d25461f58494921b0e2423347ab904e1eec20441dd8ad62432037c06f0f55075e0eb81dd0442104a4a6c01d005e057a1b5c0db06d5252e0aa81430095251e08580b69287015c032426381aa037c1314769856e1da215ac12b05691e7e30886370ac6178a203c6950f3e101a4a0c3f50ced24fe3908494927b162c15089069277049c0ec435d80a60d7249ac10b125b014c059492b87be4272489c78f0fc61bfa040c705057e427c3af8177101a1bf437b86fb0bbe17843d4856f044e13240788751068e020448982ea834f1bac0d3492980660c2a493cd3f1eea137c7b8491f87e61d6a48ec6990b690a7e0aa829e923705542fc49178f1e0ec248ac49d0b990f7642a805910b10ebe1c883dd029e0eba2cdc39107ba166a489c05900a206ba488c39107ba1da2487c295040922be350832a87b30e4442a83d9115e1182486c47326850a7e14f85f8889b0d7c22687490da12086018801f02b917de38a8460831f20842fb4185844242aa0c1c183030a379c0c78cea830b062c0c28cd88b331cac2cc46bb91da137c6bb45f18a021aec2f848e182364122401c80311c117ee1cb81430bf51a9e35386ce92131c3c8fc843e920f1a7c329455d85e2157247fc29f02b60ec22a3c7150a82151c08780b091fb14d4276481b90361094214890c8dab1b5c36a407989b201e2479c52108bd1b0e32f86c291df1944175404788e2011a335c4110619199e333866b0dfd1b9e140830c8203084c3734079820201e22a6c52d0a99011e273804691db23b46b784d91fe923b626884d51b0523ae1d5909d00b2057a135c26b1519238e4718a11085228fa471c425083e27fa470ced51a1a062c71548df941e10a451e48dd8f0e0f4246dc17b0f8d236621c832891ab105410f83bc8497092c31b481b90362422469c41f084a27f2468c619084203c2098c13103ad233608a883a8f8b10943e248cb8b6e109a463c1590efd23060a5877e9123006401582a708721e8241ac69d10691e4e04980970f2520d624d883483eb1a7c0fa4439803200ac460417181c2037c221843882c722440b840218ee60084049802d00520064015815f1012058a460c381054d108638680e301be026404a8420917f024c04b871506511ec62fe87b08f43024c04b87a08a4b3b2c0c38e48823b025c04a811c887310e404980970c361e8c1be85250e2a0c9a2fec097012a17f245dc60d05f6151245cc2950eb5162624d85890b390096194832b004a411a43fc0310b8a105c43f8412841f1a7c250820e916f0ca4086c10d016522ce32182910b3904460888754916319b434748ada4c20db2298c531021e15842d748ab84aa18e2279c53b09e5229e16082ea914b184c31c46b7849e1ada1e6c3ed07990d8e20d901908920bb41b148a3825200d2450c41700d6104a44fc30108290ee600e83b8913b014c05c489b89be3e123cac79500691ff611087fc9133040407e8ec8912f16dc44ac70902ee1782449c7e308e6001a2c9c5b70b251a4e2d1805b0b9115762148406840f1aa434a420587b609b2100c201040e081475244cd8a26120a002c55d000908b611684cd0d25224630287b6823318d408c8638911f0b9c23343a98752119a401c8030322061c729488d911a06440c38e46911b223c674484f911a0644427488f83123522446cd230312339a445c02f02b9221e01684a6910b04a40ae430585020c12243c477094d06e6140848682d705ac0dc4229824a08a2441c0d901da16ba2a6c5610a992206395863c90fb006c43e487f8442075a046c08f011a367243ec031094d21ee01980310746084a2cfc225205d15f62cf857c90f3013c83f4877809a0baa439c69b064921c60698169208e1182211c423082e15ac23980d3078121be0bb81b090db054c1d9486b8f1e00d409f83ac90d3056484e48678df2108c20b84810dc5219637e86f10bbd218e35685c8886f10dc22f4861853a215242ec5c30bc121661ec909c90ab0f6413646bfa0b61afa428c05d0fdd12de0ed85630bb511be3328284838f155423784b68243048410081c6909f061c71b48479e560edc7d147f79caa1fdc6ab484187f206c241fc6fb0dda0f4a305c69f0b12194a108c6a10421167634e859c88a71c0c391845287071cac305437387060dcc078483b809e021a41cc397075911361af844c8307382c6aa81831ca51c7e301871e906f03ac07686c48a13107c2844835812602642a34833812a))))) (q (q (q (ReplayFast.packedGroup 6 0x3e947658e030bd60482047c691011d078e34d8a1b03c516fe0ba87fd0bc5087e49d850a81eb03d410f81670759133e521829b051a29020e9c1cf0b7e074c2674a478b821aaa522c6fd072e1aaa521c3ab076605543c74a418f221e3c1d6452b844e088c2f143df8726419429583df0a1514ae1c990650a560ef20b4c0eb060e05a231ac3950c6905a62198168947f286c192410b82160c9a149c2930d59247e14e891e947b12441ca89fe9477184c4ab4a099156168a098c5b70826105c5048617026128e62d18a030992254a51bc8370885109e25585f887df0fcc387839320ca1fd4146829b027e012c213437b87de10cc069825706f528d6094815e945b170c4184a27853a0812512c37d11c9288e34f9036870f0f2c1a58386903b001c40e80c2818f118c31c80c70c7923a634f88e8943f190432189fe8b63036c07785b091bb1b6c46e4a1d8b6e236a418c7091061286e02a8326942b0bec2a14a138e1e2472508d08f0ed91d4e3a987de8ed7122c3b54a0f85020c92506c5b70bc9282e036856b1141073e2df81ce914316e44504a098e1a16e437f4a078d2600d21e3c6fd078e179218dc693063527fe0ad89fe940b28142e585c9091a22aa502c5bb0d5a22ac24e85ce9287191c37c86451156172a2a0c54112861512501c979094e0b72040c3e70101280648487e2870f183c1c349ff828e00d24fec14500690ebe14d83ae92970fb43fa839321060a3414d81d50e1e0ad421385071296051c09f89f6884f0ad421349fb8b82141a486c25b121927de1c9908307da27d614d850b0fea27ce093815e8f57034c15544ff87f213ca0eac39307da19da07cc1d5072613fc07c82270c751c7e214871f037e1eaa28ec5e30a3a1324306479b8e56489a2ccc3ed0f4913ce395879a84a309543bb8599113106b60a5825103ee13cc0d647c58f8a281c3e28429146927be140830a93d316dc283435381b60d4a4f3c37106fe03c24f2c0dd01da097240ac2df064507ee40a81fa8c0f181c31e49dd90f6129a4e9c113010d27460ac87468c3b087c30e4635929a0ec2066c3890199002e00586348b8f002c2e3454f8016153a143c00b050d264600589908347002c0d148ed801623b24c5c00b1315234600588d09157002c4554999801626624b3c00b12cd16660058598922f002c48b493d801624f215ac00b0569012e005804a8a0f002c283494b8016252a040c00b0101244e00589128203002c0804851801621423a8c00b0ea1162e005858a819b002c06648638016218a155c00b05550dce00583728847002c21144b7801612da438c00b10e121ae005886a890b002c24247ef80161fba404c00b10111f3600587cc81a7002c069476b80161daa3c7c00b0f1d1de6005877881af002c06b478780161e1a1bdc00b06f512ae00584aa8ab3002c2ac43c180160f0202fc00b00bd0c6e005831a8643002c19041038016040a3aec00b0eb91cde00587368707002c1c145038016140a0edc00b03b506060058180806f002c01b40c78016031a4e4c00b204d03c600580f0806b002c01a46ad80161ab24e2c39307e619da3a4c6a1015e0ca22f6c3f320c90a7e09f859081f30a7c07c4591801617b207bc0f70e9213ba07cc00b01f2164418085c6902b20540fe49bf8d3a15224ddc48d0b911e4600581550f2126d6857868e800b0cfc00249b182ba168a474c2a10655239639588e88ab70564472855a8b1b1a642c649af8e4e1e0a235c5e908d5239637e85cc85ef1a7c81e400b85ee002c47242f78d0a1a0c17b43638d3e0d8a457c0af115d211e4238e5293571bf449a44ff872613fa4d4c159134f173437e83ac91870a74175400b8d061a3400588c28fa7094c3e9473980b61ce21c6c5b9071919a60a98669133f1bf42e548b1859222c24cdc0ef08850a1e387853d050d1e5606f85fd087d08b6354822c8a9f153c3ca47c395e62c1458187c315d11d2e19387150c7918d638686ff0b8f171c2e280348b5318f410d8634831b16a4374412182421d2c0c6485383163be2091c12310a60f3a07ac21f081604c2002c0f50009228e06c80ed0b6501a6034804f1145266621d85590c75265e111817c831b00ec07e818d00e9265617083b28aab046c2d941c78aaa439c0e3474787b64272171c2e30411026e04d806b0b9500362a2800d0a81106e20785e48813106c3a38408932716dc2e488970b2611c43ef49918b6e168c44b88ab131f11c42e4494985020c8a46ec5670b65221e00c888691b7184c46d4823887e208a0d1c0e102ee25e42d182dd112e068c238878711b906de4a481b693170a2c14b80349293107c4a448dd8e1244d446e498581c210fa4a4c4291291260e818897b8b6e40d42e4440988361022216c5bf085a104a0f3c2cf03ce0c8a468c37106fe2342216c5bf0abe10b428e49358de2178245cc6f10dee1bf437348ab8282054401a487f8c364242397c3310e5d217e289887e865f1c3c19745558aaa217a44cc72b1155030e89380c290f30fcc45c4873832e21e21c2c0ff1131078e1c288728243078c090451f805a147a046c1f31269022e045808c92f316dc34944f3843a4352087c10f09e512162df848486eb1a6c1ba451f8032147a259c39b096525ce238847b0b9925b62db90970826076200bc10b002d23b602c909a8d770ffc09e405780ae) (q (ReplayFast.packedGroup 6 0x1ba434b8ab704ae078c05b808b02fe1b2c22282d109a6226c1a580bb067e03fc25c806281ff2af44d240498e52119c12b8461043217f41c9837b0fea41940a782d101fe012426382a48093178c2b986150092087a07fc23d0ef6178a079c03918da249c3ab833110b601d2002c72907da1184233821904be0354839800510aa21641ee83910e1210bc1bc8079209e05e42db87cf11da11f443387f280f31c242bc40058e520fb42308467043229cc002844280e70b4441c817c800b0fb4832829d07da4194394846108ce08643fa84b100b20e4c201825f01e6035483980c514e6140c36584450ef20754164828d056a21c44fb86c90a1605a42e4831b0bd20a140028077156d00160398079000a249203cccd71b0635f46bb8527038d01ce07f86b706620db43d787ad1016235c270807900e6067a03ccaaf1bc501ce0398fbf00f23eca270ccd70e5e34ea031ca8906620db48a9806309c2138c7d540639aa613746768d710aa2018a44dc89b159e13842718f82959f351c26e8d409137226c6a443578f96082c1ab411b8c7a18e408d81c30aca16ba566d0850d5600c435f42f585ea00c42154acb8e0a41f44a94ac588e241c255ecabd09ba34cc6a08313199d2ae65628ab909aa137c7e84ac59f96356c26c8fc6958709e44fd8034957b351c66a83131a712aee07684b0941b1bc452b84c9014a2832542c111150928e642a90650885231e463815914712ac63e584a28d6f35247cb84d91f1514c60a586b68567228c2d580310a2614c428790ab056516165608a9d0b0a2ac20b4c393095205a449d4ab99aba13446b04aaf89c613646ed410580ee0412554c3cd051a19e42204aa78bfa1e8a438c3070616036c07580ef10e12a5620e8ab695230c7c90142a994e6117a11fc2a9047d29363c78a4c800b2a4454a818b1c9a36540028e56952b37347d980051f892a46795818b1c712a3e25180e68a9b1c9433d854c95132a2469684e11e692a2627184dd1a4d2a1e5638ae0820b3ecc0828d5487e30fc43928466950b41bc1d942f38dbe40f4179489b91363e5a541c3ab072a153219fc38b0d96111419f4a819a5e3cdc26f8f4681ff34bc79e84d91e8d01d607f836d24c201d24b4c69f12d1204e409845e8a93152445e4a7d8062007c0af4a79813a0eca539c0db14e5204e51d88a3102616ca539c0eb04bd28de34e848f05fd28662b1855492d30ecc0a79065042223a419280b301b61b9a2a9c355146d00ee5578a1912d100e601d803916a915362a9846082571534058815f013a0e5c095908f05b61bfc486c0c308c1215e3aa808702b60eca25fc72b1219107620e8857097e354a51cc48d147116f62de85c90b9612340a38915922a164203bc0771aa6135c6a7407789b601da538c5bd02da19542e44a6d893616aa52cc6fb0905191e37d86450c8e29364ff83ac9347296417889a2915b0bc44d245818b022b2a19fcfc51aaa3ddc7958dcd067e03fc456819e9433293450c871f1551215e42b84d11a9928ee07791d093370eac1d6805920991ffe4cd85b28cab194451e83aa8b3314641508a6d076515361be859903aa0a54533809c8987162c3c387ce870f0e1c32a840d8b460b741e587ff0c1e10342a684c2922f16e43e88473082d1d46370804b0ea11b06457874906861b9a108c2110f660a8428c83ab029e28ea1d8c09701260ca2108c2a10d420ec410886fb0d81084615087b30762245c37d821091b301ec20682dc8bdb1a6c04b809311b20c9a1cfc29d0bd905360a68801073e22aa537c0d501c20e3a1cfc39f0602105446a893a9477123c3c74a39922a0eb23e8c5b90fa201b250fc48f0fb918fe31f88ca8b3b132435545898b1216744fec157028a162a4b8c5890b3a055c0a288350b15259633982990d3e1a1443b494b8de2291247fc6f1148a13043c748f98e0a16dc51c466b87021a6c43b436f86de0baa305c36b0a050f2633583c881cb1a7c14c89070c160394320815713f90a4e14e829290ef0c94195836f10ed186e2ce8835143e1622199c7bd0c36241c37d88fe83d323e419981e9151112de07784b6922b1bf448a429f87260a7a3bcc5fd12950f1e37883c6831b1c9c0c642938ef2231c149495f943a28ea125c613049513a62dd84e8845f1c4c195822f0651108e4198422927b1c044b246c38ae21b0a475c39111d512de07184b690e317f443841b9a1ba06e230dc7b312790aae30d82aa8f9b1f3452148f992be23e411d8970897b1c9c25e4a6d80b602723bcc8c70ef1077e35080ab03bd1ede11887b6880b23542024a6780a6013c0f382ea94af1c1437d8a570f1d29961958a6394be0ca2530c749115e297e1b8830c9417228423480ed02ce282a24cc4990b9129762db85a312f2051c283479581c21e5252bc4c90cd91c1e1c8870707b60afc1e9817901f612aa52ac83b05d5294e14d805b076529464ff84ab0765291e01884c9148d27d62648a44922b0e544ff89150f1d17164fa9064854b0fcc3c782a48b7b0fb437e85bd0ab716ec2c844cd85da0a0a24cc499091627fc35685ca898707b431b44898c8a130c24485c509990a96435802f0b210a4e0ac855b0b9a0a941494a4b8c8a203a14fc3f3053e1fd23b3c29b0ecd2926395922a89ff0df427f4a419c92062c6a54a1b89160b720e8c1d10069048674b8f9f1a96) (ReplayFast.packedGroup 6 0x18740fb84430fd2036c50f80b481a700cc0a580550882230a052c01902da2a9c00283ed00321f34320803102960ddc1c482db215e28dc3788a4500720d2c32984850e2a1fc43e0405580621c142ce401980321a241f6800500aa00643948467049e2a9c55b80a5075a1bf437883970f96082c35580390376039a052c3ed000a1ca4233824f02b2082c2c681bb151d006600280a1000a0fb400c83ad02aa05640a183ab00aa2a9c03c87250e020fc42308065048a094c0f987ff0cc20604045c7db0a861a8a03cc68f13f6133a00cc0050a620e5c37886fd154e00141f684cf0f0a0062031c54d05d61aac332868e80ab0b6c1c583ed000a0eac553875b14860ecc0a187850de21bf400cc1690d5500161f680190dee0eac14a83ed000a1cac00c86f707560eb4548890d00320fb437b86ee8033006442a870907da0e4400280550af213cc42a8709072204f40bc899b0b6e0b743e7905f02021934473405580321c24002872b00aa115c1ec40558032001439583ed00aa21bc384839110aa266c16183d280ab0b7408d86290e2d00661f6800501ea13cc3958467049a01cc12d807900321184052829d052a0a3414d8055075a0ad403182f30116034c308895713ed022e00283ed0e56118409e8a3b156e022c1428104811700141f684f30e56119c12d82dd02be04ac0189071083901561f6800501ea029414d8295053a1cac233825b00f2247402a84f3049a01cc00c84610d9604f422286fd0de20e4c1d3878f155217840dc8443156e168c238835505e6060c045833f134a03cc55e407980f20a5403c80050e560fb455380f509e6119c126807301fe0eb437e86f1072e17841f6813d053a12ac0b4c4c90d1d03fe00280f5154e01e402c83ed09e61cac233824d00e604f414e828d056a1a3c031c70500c503d616d807881a30b742388a0280f300141f68079014b1ec41d586f10dfa0ecc395846715060b44031c0630bc101e603c8377000a0fb41d58a390c26088c432407986ee0fb41d983ab000a12fc3d886f10dfa1cac23182d1049a178407884cb098e01d63ef8864800b0fb40e08004801b1c34389800711261522002c3ed0f0a00142c68075001a289c347407580f20036006858d000900662fe87a10f45003600c80f5000a075400683ed099201d41d983ad072e12aa03ac00d00320fb4031c03b00b20e9c146865d158500ee33282ea803300340b4800507da286400c803b07660eb418f83970072150c23c84aa807700140b4800d14320064031803a8033006404980990bfa1e8c2a187b306b500ee306837706fa12b401d829d05360d6c2a188a301a100ee30683ed075600ec01c8a1480c700342658555001a132c1f6837707120df407884ad0dde1de4002800d09920fb401c8543035e4212006c005001a1ca434c860907da163c1c583cd0432018c3fa80ff00e9018e34c8063014a165c83140ff94761862006c7b1001a00144da86fd0de20e5c3558767054a03fc01dc3ed146e1a3a006c679000a0fb401d828d0536078c1d686fb0f1e1de414a86730e0a0b6c458821f11ba154c36d85f70019087e3bc885f0ce613ec3e141e38e0a0e9c15a8507027e254a01dc7790e0a0fb41d983ab0dfa0e5c33786ab029e176c0f182eb08be0af401d41e386ee0b3c4ad804883ab17f43d186a10a45067e07f861b0d1d05a600283ed0f6216f201dc227088500161f6878500760014513868f00f3289c42a88e70e0d00ee1f6878500f20ddc1c481690076067c16d87b107da0ecc1d586fd0de20e540ea814f10d6131c0788175049221020eac09d003e071e3ef840f1576177a01dc16900f20e241bb87b106b200141f682db0d1e41941d589c90de20e5c35585db0bfe071c11f85e102ea1c6c07888290c2a1d14368803a838f0fb42d58104833f05a400283ed0f6229c4347416980f200141f681690f6213240cf83770ef21c141be85ab05b619cc16786c307660eac55b8a570dfa053c182820b06962a1c8088f6b20061a4456f41af8c2e10b20cfc64711960e5c1ca8a5082d300140b485ab07da19cc2518a9482d31ec41f6864711961c143348a4480f3001403c80f581ea05b434740f581ea03fe14e868e81eb1ec41f683ab05d61bf437883950d1e110407a85f708be053c15282ff08e219ba03cc7b100f200142d583ed01fe0ecc1d6816d0536128c55b878f0992107207fc7b10b5603fc02c83a7051a0ad4283813f159503fe1f682eb0ce61994251808989a62ada03cc00507da19a403c87f502da03fc044868e81ff41cc51d845e81130ecc14d87b1051a0b241d683970df61bc43fa83b30cd2295c2e788510262022422f8a730d8902263c78397132e283203cc669000a0fb403c8395074e0bac04480f588820aa41604089800a01e40ad87b10f1e1bc40a385b70cd2167203cc14702b61ec485789e90d1d0016344838b000901d603182710759018e16885e280931c14025866c8073294c037400587da001401c8855072205dc03c40398e520fb423380050cd2118410c8049088628ec1aa80c50dd21a5c25183ed000a0124394846708c2095c51d80c50432110c1aa86e90d2e2adc1a681e3016e0d4419680f50cd21b2c222806302fe134c44d81af0baa0d2c044803900e9022607f8cd71b0636246be8d6f1a0e0224671408b95122a02031c0c50e52))) (q (ReplayFast.packedGroup 6 0x8601d801901be035412e843b013a00840ce80951006206c422883d0f4e212201dc00d014a00ec14a859903722b6a01dc00d00760eb437880730e461c2a039c01900760ecc14e83ad05361e3c37b800d00ea24740398183126101ce1d683970de21bf421d812d00e606ac355834b0e9a048203ac29d036d00ee0528a7d03fe0a741d5867f0dfa1bc4339803b00ea254a0ffc00d027a07fa10bc86520aa178c2c8827905f507fe0528ada80e7085c03941c98e9a25547d341b98e4611da052c0a5021b267c1d640a5801a00640a3815b039217240868655094e11c40dc82d1014a10ec09e8983156e1d3403b81eb9fba358c26c8fd28373051c0e485c90caa06e20e4c6fd0ab506e60a3800d027a0b7408681b9096207fc4af86370e4e220a086c48d1229003600c8261001a03542fe879500ca0274010819d01c6037c1308619021a14943fb87970efa22a2086c8431096211441e871f109102760ce8093012a1fe440d87811079003600c800d0cee0a543d286f1072a0e4c086809d00a607243858a670e2a298a086c00d0cee0a5437e83930de208ac1ca87a502b627fc13889bb036e19ec385871510ee0dc4086830d065106de027868e814b124c450404f8de227d2006c00d009e0e4c2e2404f801a013c1d983ad05c200640f5829b0f1e0e5c37886fd053a00640e4870b036e2914037847903ae151c05c80a4836f10ec1308803025a06ac0be80d9114602c4471857d0f0225ba027c04f003206dc0f5c6890393082c21d874d1f4506de00c843b04c200ec401881b036e066c341867b03920a6c0af908f0e0204a20e4c3ab013a1bf43788397003e09420dbc20b190d00ee4a68019133612c437883a7148a036401d40a58876098440d878111ed013e02782e1013900ee07581af007605a2006c01904c20034052839320ca1fd41ef829d02da036c42b86890371029605283b3075a269c14d86fd0de20e5c0b5c6cd0f1d02960068689003210ec130814702b602948f080b1217e036c0be83091006206c48088fb123224bc490893705e208dc76040a5801a0064130816b119a02940dd416b828e04dc00c800d0d1209840db829d126205ac0dec2e1100506de0ad800d075606dc3c7806501b2051c0be86f10dfa29140748479114105ae21d8261025a07fc49f806d0e9a15f4534816b125d06de0a38137003210ec13083ab04e21a24498874d100604b40ff806d0afa29a40b5cae714522a2c0f58974814b10ec0cd816b056207240f281b6801b0064006870f072641943fa83df051a0a7414d814713fe03ac3568181137618943518101037a1822006c28505c20a14146829b149a00c4356800d075a02942e6400d80620a3414d86ad053a006421d8261074e0034401825f0e02096a006c03102fa03b445190bf001a27ec3478701063207f2142c3ab0f7a1bf4378839504be2942138c6fd147a172212fc6cd0b91096e40d8937120223ec49c892f12421aa411b844c84a301d4355423d88761f14292892284570a5433c866a843f0194026811301b600e20fec70112a5078e3e28fa283ab18ec07687fd083507164cc878d0a5506e64018930835f03ac06c838e8303076431d416d825a12d42084169871e229a095c6a9160502b642f84210069006600c80050d1a19a4031c68515b500661f680ad075a018c14a8859154e0a6c00c40ff85c213e207ac00f05b60112079c6b5080d039e05185e2815b018c14e8005015a034e3468ada815b018c3d8828d015902d614e8ada815b0fb4002814714362942034c50f0a2a0bd2031c0050d1a0fb400287b10d0a0ecc031815b15b5018e1d58855003323fc002c063003200141f684bf00ca0b9c27940658eaa021c02783b280c71bdc388800507da420c1d682d920de0ea200cc3ed003100e637383228033001400c82e110a9006601c8019000a018c170875a80c71ec4267801f000a2a1404380db01b20e2422f8a3908860a5405040398b1e001483789948033006400287b1215e0a740b689c90de21bec1ca906f00d2018c0cb85e10072194c38a888e80c741bc0278a35010e12441c487190ca5006603187b1052a1e1400c4063800a0b843c28aa700330eac00283b3009e1e3c837906505aa0b9c3478a5708be13241aa852b088500161f6800504a2006400283ed026a216442a806500c60d5a032c0b50cfe0fb4002801910b202d40a1870910d20e441ee8065015a00ac01680d501c619e43f5858d0b5a134c46240ad816a1a2400c8709016a1ca41ec8419000a006409a83ed10d2082c1ee83910e12019405a8859099e163c2e08319045603240dd85ff09a602b454f40b58032218400c800507da21a41c883dd10aa02d43c2870900ca035407185b3005a23242698709059207141e940b580320f741c8800507da21640a1878500f1006600283ed04a20fb400280190dee1af41d683570756018e388806303e60b6c486406385b60fc200cc00507da00640218063054217ec28c87b313921d6c1d58a43014b11c437886aa80871ca402140638f6200640028879003200141f684cf052a19dc1be80330062170437880628033006433f80190e7a2a9c00283ed00321f340528245049e01cc14e90af02da28dc3788865148a07b42b7834b01750296553800507da00643e6801f00622724052845f08ce204c38a80d303fa) (q (ReplayFast.packedGroup 6 0x1bc34185ab00d226a403883ab00ef0b8405640718dfa2962037c01908761d3434789550526247c1058fe480cb19ec32280650ce6128c03882c90ee101a603b868d001a11cc4d4847f003201bc33b82950f4a21e437b86f1043e16ac23f847305ea01a40e781d30962234417581e703e6107411e406f8b5601dc341800d08e626a423f8033003210ec18580b5001a00643e284d305c201ba03bc4730902003400580770d0a01f64d48ada80ef00643a6843b0b5601944aa8fd71fc23f34268858480e3007c018802d009101be1d9875b03f901962d58673156e1c1433682d509a5002e00680190016018e267803d918217d2005c00d001611c44d4803d0d12048201ec00b0992003a01dc09908f2133a005c0190876002c01d8007007a1a64032403d80c6006421d803b000e003400581e10e5a407c38b807d00e2003c36d874d011601bc463853f0a722b8403b817f0d4a052c3ad83970efe07ec2678489156e0b8457985871eb63df46e88d61062600f203bc00d003217d4267847500a901be006806f0d4a052c37e86fb0efe120c267406f801a00642fa8a4b099d00ee005803b0d120034005803b00de1a9437b86d480df003400c800b0132133c23989a90e9a00ec34586990876082c64480658dae1c5a01dc00d0032026426785130062003c36d883700ca19ec00c843b0e9a1cb401d871680cb42ac29b81f90e6207ea01dc6f703360b841d5400b80161a24031800a8043036c06e86c680170034005891f0d4a1bf484a8ada801701bc00c800d0876002c003803b0f961a2c36c867f0416128c55b84d300ee01941d983ab01b603640a186fd0de20c140be802081170d241c7403b80761a14044c00d01071f2c56d403b803200343e5820b0b5600ec04186db00c9020e00c843b0e9a07aa005c00b0d12018e33d800e80170034005875b0296247c04c84cf08e615b403b80830d16018a041c5ad018a020c0d9406f929619da005c7d50ada003404c84cf1296002c1d5829d08e601bc382800f0db201de07f8ab705c2134a005c01f0066026400588bc80df11fc23980770e021c3417a40638b6219f4363402180421b642d5403b8876078a010c01909a6013454282e705aa0b8422388470ff62622006c02107261c3c2fe800d053e00ec18c847b00de00c44e2801907be03ac0c085d3082500ee03780210bfa003414f80310726006401d83cb0b7e060201dc021001a0e7c84980d3004217f4006814f053e00ec1cf9093138a0064031870115b501be01d80210bfa003414f8031138a0e4c00c851307be03ac0c040638bfa1fd401982b507261c3c3ed82130bb6151c1ef80db0e2e02c434c9049011500ee006803b0d1a018a01dc06f011200841c9870f0bfa003414f831908f200c41cf80190cc604f434780e9049600ea044c00d013a1a24010839f2126128c83282e101d2022204ec06f027a0084006839f0bfa0fbc347406f813a01ba074c70f037501be006802100de1a34832839f0bfa0a7c1c9870f05c203a4380831881d316ac84984a3015b134c55040778e021772037c00d00c700841cf909315b500962128a20804300340318021029e0a54108869f030619dc1ca86f10dee1bf452f89688043003403182950cee0e5400c843b029e05ac344868d037200940ef86a1015a1e4c15281b7001e238c01080190cee1e94350879311c60e5437886fd052a10ec0d0806f032e0b9c120830d01d603a2037c6a10de21bf403780768343003c00c8fe503fe06840cb82e705aa211c223877483ff1bc437e806f0bb617842cf81ea80df01bc30684c7051d01de2ed85e10b3e01da0dbc67b02d500960068063052a05ac33b83950f4a053c23b871503060c3406d80eb01de24b401241ab9ace3f3426f8fe0830722dc192416b801a018c14a886d15b505a6048836e80c7018c04ec6890cfe02720afc74d001e3232031c0190876018c341874d0ce6003c4aa8c8c80c7018c09e809d801a027456d40a58eb2107c21289f880c7029403186830032238c21d815f04e602d20afc8e308760eac37e86f70de227bc05a414f85361d9205acc3913462b5a031c0a5016a018a05cc955152612ec51740ad815a217c014886a80c702e405280628173029405c81218cfe2b6a05cc3ab072a00341d9814f014a006421d874d15b62b841858aa3017219cc51b8adf12aa003c4358f5d021b21d417888b4817316ac05c8ac71e2237447ad8315134903565638584814b003404ec153021901d65208fa280e708cc1188a8a801b01cc006868501a501ce0068073051a0a6c04e85fd00e90276356849880eb0034039829d051a006417085b70932035406f819d04ba200c4264073801a00641d587bd0dfa1bc41ca807500e6172424c80d501be22fc12e863d09ca1aaa03fc92f046e248203ac3ab072a1bf4006801900e6172424c80d501be038412e85a50cfa13d40b44073a0ca00341d583b302b61bc437e88ff01be06743b980e8801b0034032807f00e60034032807f01aa0b841d587bd0dfa1bc40b585c880e70b8453c4021847e3e9a006c00d027a00841c987f502da419414d85fd0e1e003400c807302be29f4093863b08221ff410c82170c6d01ce01083930cee1c3c006801900e61c9c1ef836b0b4101ce01087f50bfa4194146829b0d5a27fc4dd829d11f21a3a01dc3cb0301) (ReplayFast.packedGroup 6 0x14c0128079142602cc3f3818c80f301c414a85f9001a1a6c1c0832b00a6006400583f507e601f405985f300f101f603880f7052a17e42fe80b113fe123400c800b07ea003434d870f03761f7403e40b180e20a542fc800d0d360e041958053004a0e4c2fe800b07e6006453e89f308221a2c0e2407d95e628ac546897715d2180c4b04071801a19fc03887cb00f902762db89bb13fe168a038c01900160fcc1c9870f001a1a2c33f82df013a1c9c50980710b6a1b7c31e85a906d618ec1c684050b920ee41834071942617e41c98a7d0c6a01c402784690795027600583f500320fcc00680250d1619fc058870f07262b6c05a8393013a178c2ff81e91456058c54640b58c1a1d4c2bf40b18032002c1f9800d05be17e41c9809d009e00bc019818101da1ff408385e2809f12a4027893a814b2484039896280cb17243498360809f03ac18388d4804b19e4006c00b07ea0064006829d004a2c3454c8a33009e29d433989550976209c41687bb09d615741b189b8809f02d4006829d0bf20e4c00583f50032009454c8a3307e624e4586800f12aa12ec4138805009e1b74058404f897620b42758827100a109458689b90d2a11541768449046210541888313130207c46d740258032009400583f5016a255421d815e804b0034342801900160fd403280b5001a0a7448d85fd0bf2050c2c58293009e0e4c052802501ee0b943c888e908e207c4056c63b0a561042012c01900160fd4006829d0bfa013c0328293123617e40a1858b016a02944aa80ad004a0a7448d85fd0bf2050c2c583930171031655f8a9d0a022aaa05cc71d10521d144138805053a0fd416984ef01a626dc247862b099a1e42056ca2f017226cc21283a0814b255448386530d3a2b7401280d280cb0034342804f001a0a742fc83930032002c1f983f5016a2554052805b018a124424d87bd00ca03dc05680b90c0a03a207bc301016103a64998a2f0f6e25f2062c9f30822105420c82ed15ba0824413882d100a13ac3158a31126e1edc4bf40a580160fd405a8955009e003414e83f3018a0ccc30d80a5015b034c21280ad129d034e10483f710521d14277899d0b062682052c933136602944be40c580160fd40278025001a0a742fc800b07e629f431a801907ea02d40278393013a0b94062890711d21be4376805313e60752062c955095227cc0298add04120fdc414874509de26742bb8583137e2682027c01900160fd4006804f0d0a29da027c01900160fd454b80b51526285c35483f31242003414e85f9026e0e4c0278419077a0bb41038807100a13c427b88110a0a196c35384d909ae0edc0c940b58ce60032027c3f70b0629ec30d8a7e801b006400583f5001a003c4aa804f08761d34646404f80160fd4582801900160fd402780b105da2a345818a2b0da6439410340b1852a17e41c98019080a105406d837104820c8c0f8892c815b02b448580a5131902b621284fd05c620a4118874509de2402052c23101ed0276096863b0446104203cc26103d201e45f7404f809e01e458289ad14562a34044c3a1097501fe24589fe801b19f400583f50d1e002c174800c80fb002c1fa8ada80f32a342128a2a80e303bc02a83e2809f04ac582400d80160fd400685a315b5003600582df05ca0fcc1fa8019074a2b6c02788f908761d340cd8a5d012e0904006404f80160fd416f83a515b6056c3de85fd009d01a603f88fa80cb17f44ff8426809f1c3c4f4403b82b6218a006c0e101c600ea005c00b027a003414e8088801b0034005804f0e4e0eac37b87830ee21a2456d404f80ca419414e800d0016013c346801907261fd4352816d0cea06f4498404f80ca4194027800b053a04f43474065801604f4027800f0032018e21d81c880771b1401d404f801a013c38785fd072641943fa84cf0536050c4fd404f801a013c1d6814307560a6c14686730cee1c14005813d003219f41708063005a024c07080e31012019432f803a80cb04f433786f90d8a22c2031c43b00f21d340cd404f801a002c38286fd009e20cc1e5860f099e11e42ed404f801600340d6800b027a00343e5804f119e133a005c00b0726003433b80a080ab03bc18e400b801a006400580628077025c21d88f110ea22d447a874d0d71002e01d800d0d1219fc0058055118e2b6a02ac03b001a19fc344807c8017003401d801900161a2c02a867f0d122adc33c843b00fa11cc23884a3000e1dc40dd82e100ca2bfc35a8b0280cb3f5c7f084d91acd015600c86890e9900ee01d800d006601944948019087601a402a88c7091e02d202ac00d00aa1a14346807c80df2b7c4568a5a80ab00344d48069007600cc00580651252015400c843b00de1a0c05a406980321d3434188e280cb0a54530405589920064006800b0cf61d34339867d156e10ec0328475003e00c4016804900aa0b243ad40658c8a203c33e801f006200b41598ab905aa012201dc06509820034005806508e226a42648019087611ec019806f00d2029401d800710f20a5433b86f1043e1e9434185ab135211dc38a8a6503e2105c04e8071035502765568ab315362ad42978aa480e32b543578ad880d3019423884c900660c2c00c843b001a002c03786831352238c05a40658032002c21d80650d1a19f40e4406580160034032806f0d062ac4006800b00ca)))) (q (q (ReplayFast.packedGroup 6 0x136c6a541fd81f2281a0adca0502b507ee005843c824f1484193405380a6049c0f8815c83eb1d3476541eb801605720e3c53512590466064863680d7002c4ec405f80b602540f6812700be01aa032c6330c5e0b742db8539096e176c08c89af00c9059602981f30046001484040cb8016275a03bc78702c9011634f86f50dd61bcc37b870d0ce619fc14c800f038e011400388fd06560b9c17281c0808b1bdc375870f00ee0114484843b01960b9458a41e9853229920f3c61f051104d607c8411026a0f020f1c501045907861f086b083ab002c4f641c78ca61c4c37f419b83d6071c0cd41d38016189a0e5c5011961072600e888a838f138c26d8fd0838b00d43c385ee82d319cc1a281f506fa0a6403c8168837b19ec3ef41b9801627320dbc5b70e020b742e58491038e254a0dac55d0852072a0d9ca77083e293a0d6c2a3052200d2079c9c70c4e26f44e189ed0f32109407941ab812602642a241a99aae17ac67e41a18876001a0cfc6730fbd066e6ae84d71ac104ee06d813a832706440c4884f111a0c5c662418f8ace1b1a0c6c5730469043608688f083070b0c193416d82da118a0c0c6f9041e1ab2085c10b147d052e82f814a82fb225c26088aa82c71c240b1416b82d6264a0b6d30d08c1047622980e301c2037c04c809512a21c4405d811d104505ae2db84b31321048637e839b073a1a4c2e5812102b9058e1ce882482bf05ec10d818e82b72084274414f829e04820aac1570e7217320a7c15712b9051e16a83d281170e7409281468043008404540d581aa2be42c08ac082970a040c14147857e0ed202cc059054d050e1cd8768827f025c049832681030afc0bb875f101a169c46d8985010104d637e869282431dac431411385be099a080c1150b5d03fe2e586930b9221f40ae40fb806228b207cc5bb137503de3869085000e089c38783471032114437b85d50dd61f9422140cb921203b4387843b057e1f8406582cd21b60702074c00b0ae9019e03389471101034e33283c68187264c04140b98df227f42e640b58b6e124441880b18942124426140a584aa1f0204ecac3006a1bf426485e48107168c4bc85b7104220c40ae407d848a10da03cc34506fa259412788f3213101de1be804480df044c195404f8e121bfc2f083bf000d00f618187aa8077084c00c4025805600b4324401f81ae00ec281863c8033417c19a400d95e625dc11b8a8c801700341ed839100160afc38283cf00321e54005839100321c141ed82bf079e0ed40bd890901f605e42c8400b804a0fd409e804f00160e4c4a080a0801700941fa804f0032002c09e803d099e007c01987cb0e021a24341800d072209b43e4868d0e2a1c4416480f70a9e0c641e782ad0f524122027c0250e020fd4027870f0bfa0e4c83287f5051a0a6c15a800d00de02d414f404f804a0034027806f0f3a244409f8711017101be052800d0722013c03780250e020fd403e406f804a0fd4344813d0016125403d85b7028e1c544dd85230b21013e006892b004b0034513804f004a17f4006820505360a341c9870f0a9e0f6c84e8709144e243c0058a110c920d3c08085470e2e1a6403782c9101901be0418a7c8077035c2a24025804a02c400640258f960064006890f07b60e44012803b0cfe02941d6806f1222166c06982bb217e10fa037c00d07b61c2403e403b801a0814164800d040a0a34384800b07220f6c00c83cf0f2a0272012c00d121e0e441ed800f12aa1c24091806f001601ec0cf400b8076009400c800b0722289c09a874713a208140aa828d00f21a2409e87c90d1a2ac438885f50b56153c267847d00ed01fe16380f9010d01e6012800b0076289c027c9d115b500ee01280790e1e17f41c990650fea19dc146829d0536013c2e3800b0e12153c2858649063203fc03c870f004a002c384839320ca17f4146803b0fe9013e01280790fea0e4c33b9065051a013a03ec2c9029501e603e80250016030c381807f00f2052c164826c81730adc15d80b881870094005807f0163289c56d407f804a002c384807d0e1a0e440a180b080fb0094005890f024202c444e80e900fa0094005890f01622274090807f0e120e440a5826d11d6266c16382c31422030c1e8414b80160e444cd83d280df01bc626407f804a052c346868511ce0b74005909d00fe0a34102414b8b6e0094005839100fa1a0c24a87110d261f3c24382dc80fb00940058019144e09ac03e414394161f6c4504137811a0d7431e412b806a0ad409285de8243289c00641079df23d346c58e771f3615ec7f240ff912a27ca07cc7a9079d03de3ed854081d30814069c28d0032166c488817705760b0c163873b018606a450880b98e120e4400c83af0b3605dc3ca88190a9e0ad401a847d0bc900ee0a3815b006a084c01d40b586322252058c74700190296102800c810701ec34740798032166c48882bb10320b5c2af402587b60036006867f001600941fa8082804b002c1fa8a2b014a01e4005802507ea29ac4bb82310812058c0da81bf0bfe157c57440a580160fcc1fa893080f3006400583f5151901ce46988de80e301cc052823b12e90096006867f00160fd40128071003217f403c80f9052a00341c088af07261a6c19585f903e2104420c807d96062b2457f82cb15d101e603882950bf2003434d83810656) (q (ReplayFast.packedGroup 6 0x15bc00c89930992013c38987110e1a03dc3f180a3268a172409f9127044e280c00f853b034618f2027c8970b6e199c1fe40198b26225c2b7909702ee000401f80170e1216dc03d82ef09820064388870d01ee1f8c2e580a3026e449a000c03f002e1c242db804f02ee0b7400082ef0b46014c0a1817c80030004027803f0772221c4c84001809e05dc00b87090b6e01ec35082dd0b96127400081a5028d014e0158093004a08bc37f404f809e1f2c01f803913d5013e2d185b70b921a4c027401b8dc2280a000c3b1007e005c38485b70bc21f1c23885ff0ade1f7c253801b0e221c3407b87e300020c941a680a3044e007a00dc5b70f9e1d444b3801a809f002c011404d85020ca201fc68512f2005c2db804506d21f3c320869f05320ec407d84c28073005c2db82dd0072126c2488497007e1c44379870d092a19c42768007009e0efc286403f80721a7c16e80170b6e1f3c1b4864d076202d201cc149002e1c242db803902ee254408e83eb07a61c4413d89908073168c2db869305ba005c384800b004600e438886f30e1a125401f848d015e1afc1b3832e807f1c242db822509da139c027403987d2005c38482dd04261f3c2d185b70d26002c0118145029204f424a80310bea1c5413b828104fa01dc1928329107e0d1c029817b0271008e00d815c802f0b7401c897907360e740118093006a122c2388897009a123437b80b107221c242db801700a6245c2ed85e1044a167c0244017873a008c4bc839b0fde0e6437d8709002e1804098401792f20e6c1ce8023012600d423880170b6e01c40fb803912f20e6c1ce8023012600d4238848d0b6e02cc38490750bb500e64bc839b073a008c0498035091611c444b804d091a1bdc05883910e1216dc2ed80ff044a184400980a70b5e0122011c979002e0e741cc83910b6e008c46d85a3070e1f5c0ae84ff010a0f9c04080c280471c242db897907360e74034803508e217841dd803f07220e64011848b112e019437b807d00fe021c06d82e1007101fe2d5804880fb1c242db897907360e74034803508e217841dd803f07220e64011848b0b56225c032837f010e0122034c06507220e641cd839d004625e400b888700d21e244d84069802e0212032c39b07321a7c0f4403f87320e6c1ba829907360e641ba869b07220e7401186f70e1216dc2f6898b070211c424583270bc21b9c1dd82e102760122011c5b700f61a840fe883514ca148c21c813e802f25e41ce839b07221bdc3848017203e008c01a803f0b460b744c8812120de02c4238871700ca0894024c105045900fe1cd839d00461bdc00b901f0df600fc034869b0d3e2644130814f04de24f402483bb00fa086c03f868e80fb0e6c011803f132209bc024839911721cfc28181171029012600b8495007e01a434d839b00462644130814f0e7e1a7c03e86c50d1e0e6c1ce80350992034c024407d80d21a7c1cd8399117200fc01189910e7e086c281875d0646005c24a8261029e1a6c1ce80350df61c2430c895b00fa0de43c58479116101f61cd839d006a1bec3848973116101a637b80170e2d00fe37b80170e2e008c1f0839b073a00d400b839907221bdc2db8991007e040c0eb815d20e601a44b9815f017612ba01fc37d00460e6c129814f0d361bdc00b824507c201f41f2839d006a1bec38485b708c200fc1e1843501e2131c25780e30d1d01f637d869f00460e7437b80b10405008e01686f7002e407c2d182dd1056112c1c8868d13d5005e1cd83990b6e1c5400b85a305ba1cac31887bf0f8e11c4011878714ca0b6c09f40178e2a005c3c3813f08ba022a00bc71507360e641c886f7005a264400b82fd00fa056c53988b9021501f62db85cb02c21c5437b801705fa01f41cd83990e1216dc0f98379064e1b9c077808312b20c8405d40838b6e263a00bc39b005a26440b0871507320984095801703e605b4075817b043222e40c180a8802f0e6c016899104c2058438a83990b6e13a44b9808302be005c0b6c265022e036c105412b873600b44c882610e2a0e6437b87090b6e04aa0b0c715073a0e6c1cc86f70e1216dc22d808b006a264416f826102572994360808d03de25cc041408b902e098a041c7330e9e155a038c39d073206143a790aa80df0134037808680d305ec1e283bb02d900c601a85f502b900be2db81450b92006e00d81790e1208fa014c07100d1006e11e85c302f20e74018801b005200bc384800b02c2217409580830ade0afc04583d707c2089c5009066847f139c42e423d87ce05e40b18031003600bc014870910ba04ac2b7846e841722e419341b39ff6404432b8f46831b06cc10540e381c6012c0c6423b8b6e254a11ccd1910a638c211bc05d01d1085600589ea83df08540f789e4842f002c200420f8016083a0dbc68105ba02d40db40738e4601ca10ac215042d08d62b187b882bf08640af411d87d604720a1c3e70285027623c8569268a146a03fc70501390146028807e816b125c05a40c7818e119a01ec0e1007908ce388816a83a320040e884a8846316dc39585a30c7225e444c90810bbd08b600589ca8457278434189e2829f16dc0a740738e4a01ca10fc5b9082e14cc48b421783de182a108c87b0895083e48186831209082e55f80c50471082600589ce840f1d340ff42058d6a189a0ffcfa31f3a) (ReplayFast.packedGroup 6 0x138c7f2401f8026000400684a505ba006420684ed004a19fc24889790b46006c2db835d05ee220c4bd803f127612c40cc801f055e013c0ea83c1040e063200fc6732065004e0068001094a0b7400c840d09da0094415867f09221a7c4bc85a3003617fc309903b0c6224ec0cf801f009e0f043a68013190e320c26b8c7a803f024c048899907821d340cd8013949e2a7455581b912d62afc0df85f0801b0b7400d800d11b2007c10681dd0025007e00d800d11b21a842d182dd003216dc00f80570a5a13148428118803f000400c801b001a23642d1801f004e184c49d897901f2024c4cc8135156e184405582dd0a760094350874d0d1e00e44a1821710763e8c6a584e31f4100e638289790b4616dc094891313ce00ea013c00d05ba14ec2d180190b6e18dc0b280270bbd007e0008025001a1a842a2903b003d009638781a0803f00343508545003623642d182dd003200042db897b0cb20304388801f012e037c070812f0339007e00686a1003216dc0fe868f0e0a417c026400d8b46006400085b7001a0b4416e8043089e1d0c01c85a3001a006c00f8260801b0b7400680010b46085c0cc8025003216dc02187430d1e1a6c1c089c08073004c347400d8b46009400d8019000216dc01c82dd10fa010c227800d0026013c0258049156d012e1e5804b0459013e02a85f30a5616bc39b87350e95012e025888303b202fc4f5404b820a046430981d9017e18ec4398934809310ec3a680488027000400984bd034101267ce81ff1f46135c01f8fa0801b006c00640398b46006401c8ed3045a012476784d71da9012676980431d9a137476a404388e2112a01cc019007203447674039803200e45f685a30032004c76a803f1a1a136c55b403f919a065c08a879f0b5d00e62d58bed037500c62f18ac50bbd00962d1802500360d74048801905ba112c2388048804b000410b801f82a627aa00dc5b70b96010c00c9097007216dc0aa8037004a000400f8217041e10ec3a68fa31a9601d40c882d10035007e021803f0b6e172400c803102b20094000801f10f61244013401f8002010c0b880390b6e17240188159028a055400c8035003e23b414086c1068a084200fc0310032007c51181a71405007e01f8705001e16dc01c8155028a00040218171006a172400c9097006e009400f85d90bae0b44258855f03f20ce445188fd077201e44aa81d501aa0b4c8038d871ffe012c0d9401f807e1c1400785b7007205540a28001008605c401a85c90032425c01b8025003e03b40e7824511464d0c83883390a560ee41be807912aa035416990071b0e041c7ff804b89b6031200fc5b7007205540a28001008605c401a85c900961f44288821f015e0dcc00f404b80860064000804b147641c4073404b807e1c1400785b7007205540a28001008605c401a85c90032425c01b8031004a013c2f190350a3a012c838404f807e003c2db803902aa0514000804302e200d43e985c90032425c01b8031004a416c82480bb00971f642a583b910560df403c895501aa0b4c22d8eb91b0e39cc7f08f49070a145a021c03f0b6e17240a280250072055484b80190002010c3e9842300960f0400b84b508661ddc40f8800809716dc2e49097028a124423880270d55010e28f801708e21aac37880ac807f16dc2e48019212e00e40aa8037006205640a28025000219fc02180130bda085c4e7803f002e03e423886ab020a1bc4162863a807f10ec3a68fa31a96138c0dd8fa0807700042db870511960e8c13a8a0e806f41bc043810903f100c684b8019000216dc08f870d0dd6254c5668007216e12d441d85df01ee00dc1214025a12e006400085b70e02168c0a48953004a1c3c37b843b013a001a012c2dd212e168c00085b70e02254c238814502921f2c01c81550032009439185f50062005c47682810e92084433881b68073425c00085b7012a04b42d18157028a07c40f680390e020b742f0832f08e2009401a88ed0e2a013201cc5a302b207c40a28157012a425c00c80010b6e00ec01c8705009600fc4e981c1119601441d1827505021b04194869f13ba0b7201fc0010b4607c40f6803b012a055c0a28039009600fc02780530e1e1d346324053812a168c0ab814500961c140ac81f1000216dc4658051074609d44a44051812a055c3829097148e1562027d1df0876102c465403f88be1c6409340398072025400c803f01ca1a3a01fc03900321a3c2d1803b03da05140ab9097000204b404a80190d3e12440d6806f1006083a01dd0970002085c2d181f106fa205484b8001042e168c0f8837d03da14842328715022500e62d181590879009680f8019105624f200fd2690655006e21d81f480331a3416e84970429005e01a8559113d00062db803f0002006400d807b05ba017424580170e1a172c21580070cfa002c1458023029e224407a40178002005c01f801b05ba1c242db867d0075006e00c8001007e00e400d801f004a010c34740258e220f840f081110381007e00082df0b6e1c2400b803f0002006c00c801f00761f3c82f802506ca218a00fc70f00a2070200dc001052e000400d82bf009d006e00f801b203e1a8400b801913d206ac09f81c30a46168c319878903d5006e01f85b7002e007c00d404f85be058a00fc00105c20b7c0e04019807e005c2db88970b26))) (q (q (ReplayFast.packedGroup 6 0x19cc079402d8d3e052a011c00300320b7424d80d5012e00040ce827109421244092858b004212c484b889d00e9008637886f700020b442db80d901da088c10e8175013a007e00d87c08013074c4de8987138608140da40038b461a0c38080010d1a000c11d82dd008616dc2e480010e02000c11d868d0012177c25880ed0cf60f52004c0f900021c04001823b0d1a06f2001c6bb0d1219ec010830f028205442db90950d1a002c38081490002008c01682dd0d4220bc291822902ea06540cb81fd092a09a4145876f0e22077c194832504f6071c08789e70e6a152c1558167007600242ea8047003e00bc00180371d6e3a8c7408ebb0c4201ca001c00300d20a24805403780c217ac77b90151fc63dbc7a5820101fa0cf4047402f835235f200fc02f003e33fc6828cfb0c4601ca00fc0610106007c7458e911d623ae410080fd066e023a017c02f00c2020c00f80fd006e17ac8098fdf1eda1a440b94037800640140f39006805f00bc0d480030ec20a246c0402f9af617ac6c240098d1a1c042db85db0d6600240178fb10106353a017c04b010e354a011c6830d1a002c01140218d1a002c34186890d7619ec0108023801e008a010c0210b6e002c34187010f3a1c4402487150cf61aec34483ff02824254346802d0a4620bc0fe819704f60baa010c79d0e021c5433d86bb0d1216dc84a800b029205040a8868d0d0600040d78a6f095a1cd4010802f005a07f445d876f0bb60aac47088e3009e3f5c7f0804b1fc900be33d81490d12008435d800b0d1a1a0c011c04f007d001e04a8099000d00060118683004600042c988970ade0b7424b867307a9001e06f807a8003008c16e849b092e001c384800100260f840fd8041005e025c06a8f5718de0434058864b0ed900be091827f0615001e4bc80070b45007e77a8eed0bd639fa003c02f0046129400380230016057400085b7003e01c428f8052803f0004011803d000e002c0ae867f00a20b7450e8491003e2224261401f8e261c4401c90ad003e1d0401b807f10390146000803d00161c242db85ab01aa1e6404689ef1889001e2db8023112e164c2b784a500a200e404085c9000e11c41138a0080a300f4005888902d500f634280238016168c10a82dd00a2008c01e8595029217d201ec215007a1c443e4403d8b46085416e8051004616dc000805b028a00f405081490e12019402e868d07d219ec007804f1f8a01ac24681fd0f0e071415b817b0d9e1ea421f834714a901ae2d580431f82012c7db405d8d0e1c8405e893c80a301f44a8889709ce08ca01ec595042900c606a85ab1b9500560358031002a0854029849f042a00c4005867f007a1c3c050903713e226f402889c700ba0222029c6fb00a5019e2fe888880bb26f421289c6809b036412381cd0f8100f6018800b130d0056387851f206e0282009c6e5001600f44c3805d009a004c00a86e500161cac4ab89d8807b1b94018c00b00ed0056372800b00ee1b9402e86e50016022c01e80150f3610640e989f10126275200ac6e50016261c44480a5011602141f0803d041e005401880670d0a2d5402b82df00ea0d4c44181db119a12c45ae819316f9024e0f180448117002c372808a810b002c37280850117024c4ec4085897e00f447286e5001601dc051403d80161b941be838901160b94042803d014702dc0188b68807b002c4448389007a088405140858dca0214005870504622762045c72b01160934452408b86ee002c37288890116035c2e8408b80161b9444480a2810b0294372838b001e2554053808b01523f0434282e70c9e35640428fae81531cac22c863c81171a74389838907161cac04584590d0a046a045c69d0d0a0b9c32782351ab23ebc0458fb6814f4bbc81b40a58dca085200ac6e5002a01aa051c6110199015e4f8805713a902062b58080804b0d2c012409d9226221204bc49714d9009e01382391cee061c6c540718e1201c2049c4a5042902364c3870f009b0144026404b89ae012a045c4d50095021e26d804a810b137c025408389c6012a040c5e9117901fe2f4842a8077105c01d40458c1e00ea01cc70d0075008e02d80228067158401c402d805a00ca01ec0450149007600e803c80fb04cc08e407b8f16186203cc72b018d01de4f5867f13e219cc03b86cb001e0a640e981d50d5e1b2c4ea869f00f22764342840d007d01e601d87ed039501de44489d91166060417c404d83a6270c0da89bd138601343398214809b01444f8800f18ea01341f089c680eb00c45bc405d8cfe0852019c03302b5014602e89f0809f013c02840718e1e0e6437f406f882600ea036c06d007501a63b19002808b011451283fb042900f606d803c80c7003c10b806280cb0d94074405d8d52189a02cc5e70095015e2c1804a8077015c005803a80af002c4ef405587f205a2029c0b90c82190c25081d0809f1ad4027405195f61aa457e404f8d5e2c0201fc5ab007e32ea026c35f0a11012e1168683041100fe01f822a808b01145114049a0be08dc02c85cc807f18b4218403b8d06276a01cc33b08d100c64ea8945013e261a013c2390312064467c401f811a181a009c3e100810036006867f05ba124425285a30036006400085b7081a004c00f8637023241bc16885df0062219438289e500aa15c40a6895503aa1d340c68d671fc2) (ReplayFast.packedGroup 5 0x360078003000a0024000800d10ca17fc00589bd130e271c06789f0801f000c00280150012006400782dd001a124400887b5002625ec1a9846d0aca063c17d8045020211ac0e98955004e083c0a989d5005a261a009c01300060064005805680270014004801900060004009820f042e007a009c003001e001416e8015001a1ed40a98074801f000c0048005003200440058955001e00fa008c0010b6e1d0c012863e800f085c13080291da50016009820f07f2000c009820f05ba12440a88019000a00540048017003621944d5856f003a41bc04880070ab2026c008401d8012004c107801b10ca26ac2b785b700320b7424886f1105e005c0d8824900be1244015401b800600640048013041e005c06a85ab05ba12440a08151002a16dc00d81b10682092412b83690042008c00380f1006a007404d802b8dc601ea011c5730ade2554011402185ba050400c80030b6e032428e852900de25b44aa90071d7217ac809401b8006002400c8013041e005c06a85ab000a0054000809100aa01d200bc25914921e7c08081b0802705fc00980030032001406a85ab0456016465a401592e2000c84b80190cfe000400b8015042e16ac33f897101aa31b200ac003003219fc00b801500361e8c2c480d50b56425c10780090b6e172400f82e90682193c339871712aa003c22d8026803f39447df818b0312354c8378ed2802f425c0098003212e19fc00a80010ce6018a00ac003002a193c16e40098002002425280170036425c258804d0141005e0008009003e005c3218020802f0004004801f05ba12440ba8151032e129438781250032000c2db8017012a156414383690bae17644b6867f08d200cc2b6895502320354011cfff1b0e021c80840178006074c0008009003e0b742488151032e054c2528125003216dc010802b0a7a005c2eb85d90f6a01b403f802313aa00b64a28501013e378466980871bad008e001898680430b74248800300ce282200fc125025a12d425880bf01d607240ae84a107921bec483887e8023025c06a8031128a3a740f28ed28013000c00882dd0936128401083ab00ee000c00882dd0936128401083ab000212442db801f01ba42d43f183690011007e001867f05ba126c250801100420eac00f9097113a065c000819d024a162c24880350032008c14188ef06860e3c1c1809701aa01d2011c003094200040ce8125092200d415c80098012075200fc00105a2049409684b102ba036400f402180020b440cc816f09620364005801f0451004633f85b705ba126c2508001033a049424880350dee1bc42c580210962425c016800304e20044168802300f2)) (q (ReplayFast.packedGroup 1 0x1a0c00589d90003000c10a85a305ba194433f84a5001e000c002801500120064000800d0b560354003815310ca17fc0018001045626f44a28961138d) (ReplayFast.packedGroup 0 0x10196)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok47400 : (runProg 6 (evenMask 217) (s47400,get4 s47400 0) p47400).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [57] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6141 := (m.poolC false [9, 34] [57] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [30, 34] [57] 0 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [34, 43] [57] 0 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h84 h94 h107 h108 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s47400 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3764,(R Z7827 u108 108),(R u1 Z4 1)⟩,⟨(R u7 Z707 7),(R Z5427 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1443,Z6340,Z1443,Z1443⟩,⟨Z2403,Z7122,Z2403,Z2403⟩⟩,⟨⟨(R u84 Z181 84),(R Z4288 u26 26),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u65 Z856 65),Z5625,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1704 65),Z6580,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2706 116),(R Z7303 u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4782 u60 60),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1054,(R (R Z5857 u50 50) u117 117),Z1054,Z1054⟩,⟨Z1879,Z6772,Z1879,Z1879⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7506,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z547,(R Z5054 u60 60),Z547,Z547⟩,⟨(R u84 Z1221 84),Z6092,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2041,Z6873,Z2041,Z2041⟩,⟨Z3443,Z7706,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u71 Z746 71),(R (R Z5471 u42 42) u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1558,(R Z6412 u28 28),Z1558,Z1558⟩,⟨Z2463,Z7162,Z2463,Z2463⟩⟩,⟨⟨Z268,Z4371,Z268,Z268⟩,⟨Z908,(R (R Z5666 u42 42) u50 50),Z908,Z908⟩,⟨Z1758,(R (R u58 Z6637 58) u108 108),Z1758,Z1758⟩,⟨(R u126 Z2818 126),Z7364,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4836 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1121,(R u58 Z5918 58),Z1121,Z1121⟩,⟨(R Z1923 u117 117),Z6800,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3301 126),Z7572,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z583,(R Z5266 u60 60),Z583,Z583⟩,⟨(R u121 Z1280 121),Z6160,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2071,Z6925,Z2071,Z2071⟩,⟨Z3517,(R Z7736 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3988 u26 26),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z782,Z5516,Z782,Z782⟩,⟨(R Z1604 u127 127),(R u58 Z6469 58),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2541 121),Z7232,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4462 u60 60),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z969,(R Z5705 u60 60),Z969,Z969⟩,⟨(R u107 Z1793 107),(R Z6700 u108 108),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7425,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z470,Z4932,Z470,Z470⟩,⟨(R u7 Z1149 7),(R Z5992 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1971 u110 110),Z6831,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3326,Z7618,Z3326,Z3326⟩⟩,⟨⟨Z615,(R (R Z5336 u26 26) u117 117),Z615,Z615⟩,⟨Z1375,Z6232,Z1375,Z1375⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6987,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3608,(R Z7762 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4116 u60 60),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z807,Z5561,Z807,Z807⟩,⟨(R Z1654 u94 94),Z6524,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 Z2646 116),Z7272,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4660 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5786 u42 42) u60 60),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1833,Z6743,Z1833,Z1833⟩,⟨Z2920,Z7460,Z2920,Z2920⟩⟩,⟨⟨Z489,(R Z4987 u117 117),Z489,Z489⟩,⟨Z1198,Z6048,Z1198,Z1198⟩,⟨(R u71 Z2007 71),Z6851,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3382,(R Z7663 u108 108),Z3382,Z3382⟩⟩,⟨⟨Z652,(R (R Z5397 u26 26) u50 50),Z652,Z652⟩,⟨(R u84 Z1425 84),Z6284,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z7023 u108 108),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3663,Z7790,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3806,(R Z7837 u108 108),(R u1 Z10 1)⟩,⟨(R u7 Z716 7),Z5432,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),Z6360,(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨(R u63 Z2415 63),(R Z7132 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩⟩,⟨⟨Z194,(R (R Z4308 u26 26) u60 60),Z194,Z194⟩,⟨(R (R (R Z888 u20 20) u26 26) u50 50),(R Z5632 u50 50),(R (R (R Z888 u20 20) u26 26) u50 50),(R (R (R Z888 u20 20) u26 26) u50 50)⟩,⟨Z1739,(R Z6588 u108 108),Z1739,Z1739⟩,⟨(R u116 (R u84 Z2710 84) 116),Z7326,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4800,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1073 u117 117),(R (R Z5864 u60 60) u117 117),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1894,Z6776,Z1894,Z1894⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7518 u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z553,Z5209,Z553,Z553⟩,⟨(R u84 Z1225 84),Z6112,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2048,(R Z6878 u108 108),Z2048,Z2048⟩,⟨Z3451,Z7713,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3884,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z754,(R Z5492 u60 60),Z754,Z754⟩,⟨(R u63 Z1566 63),(R u58 Z6425 58),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7182,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z288,Z4396,Z288,Z288⟩,⟨Z917,Z5684,Z917,Z917⟩,⟨Z1762,(R u58 Z6653 58),Z1762,Z1762⟩,⟨(R u63 Z2827 63),Z7370,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4862 u42 42) u50 50),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1127 u94 94),(R u58 Z5934 58),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1931,Z6811,Z1931,Z1931⟩,⟨(R u126 Z3305 126),(R Z7591 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z593,(R Z5288 u117 117),Z593,Z593⟩,⟨Z1328,Z6180,Z1328,Z1328⟩,⟨Z2076,Z6940,Z2076,Z2076⟩,⟨Z3524,(R Z7741 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4020,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z790,Z5524,Z790,Z790⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6480 u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),(R Z7248 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 Z311 7),(R Z4508 u60 60),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5741 u50 50) u60 60),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u107 Z1805 107),Z6717,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7439,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z477,Z4953,Z477,Z477⟩,⟨(R u71 Z1165 71),(R u58 Z6005 58),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1976 u110 110),(R Z6835 u108 108),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z3351,Z7626,Z3351,Z3351⟩⟩,⟨⟨Z623,(R Z5352 u26 26),Z623,Z623⟩,⟨Z1384,(R u58 Z6245 58),Z1384,Z1384⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z6995 u28 28),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨Z3613,Z7770,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4221,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z811,(R Z5570 u60 60),Z811,Z811⟩,⟨Z1659,(R u58 (R Z6545 u28 28) 58),Z1659,Z1659⟩,⟨Z2658,Z7278,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z329 71),(R Z4693 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5826 u50 50) u60 60),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1848,Z6753,Z1848,Z1848⟩,⟨Z2928,Z7468,Z2928,Z2928⟩⟩,⟨⟨Z493,Z4999,Z493,Z493⟩,⟨(R Z1205 u20 20),(R u58 (R Z6061 u28 28) 58),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2016 71),Z6856,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3388,(R Z7674 u108 108),Z3388,Z3388⟩⟩,⟨⟨Z663,(R (R Z5405 u26 26) u50 50),Z663,Z663⟩,⟨(R u84 Z1429 84),Z6304,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2295,Z7046,Z2295,Z2295⟩,⟨Z3689,Z7797,Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,(R Z7845 u108 108),(R u1 Z16 1)⟩,⟨(R u7 Z723 7),(R Z5437 u50 50),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1496 u94 94),Z6376,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u107 Z2432 107),Z7146,(R u107 Z2432 107),(R u107 Z2432 107)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4320,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z897,Z5644,Z897,Z897⟩,⟨Z1746,Z6604,Z1746,Z1746⟩,⟨Z2735,Z7338,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z365 71),Z4818,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1077,(R u58 Z5878 58),Z1077,Z1077⟩,⟨Z1899,Z6786,Z1899,Z1899⟩,⟨(R u126 Z3195 126),Z7534,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z564,Z5223,Z564,Z564⟩,⟨(R u121 Z1265 121),Z6128,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2055,Z6894,Z2055,Z2055⟩,⟨Z3472,(R Z7719 u108 108),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3907,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z770,(R (R Z5504 u60 60) u117 117),Z770,Z770⟩,⟨Z1581,Z6440,Z1581,Z1581⟩,⟨Z2490,Z7201,Z2490,Z2490⟩⟩,⟨⟨Z294,(R Z4408 u117 117),Z294,Z294⟩,⟨(R Z941 u20 20),(R Z5691 u60 60),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1768,(R u58 Z6669 58),Z1768,Z1768⟩,⟨Z2831,Z7383,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4892 u50 50) u60 60),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1135 7),Z5960,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1954,Z6815,Z1954,Z1954⟩,⟨Z3318,Z7605,Z3318,Z3318⟩⟩,⟨⟨(R Z597 u108 108),Z5304,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z6196 u28 28),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2080,Z6959,Z2080,Z2080⟩,⟨Z3548,(R Z7749 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4042 u60 60),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z797,Z5534,Z797,Z797⟩,⟨Z1637,(R Z6496 u28 28),Z1637,Z1637⟩,⟨(R u116 Z2602 116),(R Z7252 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z316 7),Z4624,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1004 84),(R (R Z5768 u42 42) u50 50),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1819,Z6724,Z1819,Z1819⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7447 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z481,Z4966,Z481,Z481⟩,⟨(R u71 Z1172 71),Z6020,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1986 7),(R Z6842 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3357,Z7637,Z3357,Z3357⟩⟩,⟨⟨Z631,(R (R Z5367 u26 26) u50 50),Z631,Z631⟩,⟨Z1390,(R u58 Z6257 58),Z1390,Z1390⟩,⟨(R u107 Z2230 107),Z7004,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3620,Z7777,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z141,(R Z4240 u117 117),Z141,Z141⟩,⟨(R u65 Z840 65),(R Z5581 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R (R Z6556 u28 28) u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2694 116),(R Z7283 u108 108),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4716 u60 60) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1032,(R (R Z5833 u60 60) u117 117),Z1032,Z1032⟩,⟨(R u116 Z1856 116),Z6758,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2957 121),Z7476,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z518 u43 43),(R Z5036 u50 50),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u84 Z1209 84),Z6072,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2022 71),Z6860,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3415,(R Z7689 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z683,(R (R Z5415 u26 26) u60 60),Z683,Z683⟩,⟨Z1433,Z6316,Z1433,Z1433⟩,⟨(R (R Z2319 u46 46) u61 61),Z7062,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3735,Z7802,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u71 Z739 71),Z5451,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1553,Z6392,Z1553,Z1553⟩,⟨(R Z2451 u127 127),(R Z7154 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4355 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z903 84),(R Z5650 u60 60),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1753,Z6620,Z1753,Z1753⟩,⟨(R u126 Z2812 126),(R Z7355 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4824 u60 60),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1103,(R u58 Z5902 58),Z1103,Z1103⟩,⟨Z1919,Z6792,Z1919,Z1919⟩,⟨(R u63 Z3231 63),Z7552,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z575,(R Z5231 u117 117),Z575,Z575⟩,⟨(R u121 Z1274 121),(R u58 Z6141 58),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2061,Z6911,Z2061,Z2061⟩,⟨Z3500,(R Z7727 u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3967 u60 60),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z775,(R Z5511 u42 42),Z775,Z775⟩,⟨Z1600,(R u58 Z6457 58),Z1600,Z1600⟩,⟨(R (R Z2503 u108 108) u110 110),(R Z7217 u28 28),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩⟩,⟨⟨Z298,(R Z4453 u117 117),Z298,Z298⟩,⟨(R u84 Z947 84),(R Z5698 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1788,Z6680,Z1788,Z1788⟩,⟨(R u63 Z2839 63),Z7391,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z441,(R Z4901 u60 60),Z441,Z441⟩,⟨(R u7 Z1143 7),Z5976,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1962,Z6824,Z1962,Z1962⟩,⟨Z3322,Z7612,Z3322,Z3322⟩⟩,⟨⟨Z603,(R Z5310 u60 60),Z603,Z603⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),Z6212,(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨(R u121 Z2115 121),(R Z6978 u108 108),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3589,(R Z7754 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4092,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z803,(R (R Z5545 u42 42) u50 50),Z803,Z803⟩,⟨Z1649,(R u58 Z6509 58),Z1649,Z1649⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),Z7259,(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4634 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1008 84),(R (R Z5776 u42 42) u50 50),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1825,(R Z6738 u28 28),Z1825,Z1825⟩,⟨(R u116 Z2910 116),Z7455,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z485,(R Z4975 u117 117),Z485,Z485⟩,⟨Z1182,Z6036,Z1182,Z1182⟩,⟨(R u7 Z1993 7),(R Z6847 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3375,Z7654,Z3375,Z3375⟩⟩,⟨⟨Z647,(R (R (R Z5380 u26 26) u42 42) u60 60),Z647,Z647⟩,⟨Z1421,(R u58 Z6269 58),Z1421,Z1421⟩,⟨(R u107 Z2235 107),Z7017,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3645,Z7782,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4272 u26 26),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u65 Z849 65),Z5601,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1698 65),Z6572,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z7298,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4745 u50 50),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1044,(R Z5850 u60 60),Z1044,Z1044⟩,⟨(R Z1866 u108 108),Z6763,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u121 Z2961 121),(R Z7485 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u107 Z535 107),(R Z5047 u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u84 Z1215 84),(R u58 Z6081 58),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2031,Z6866,Z2031,Z2031⟩,⟨Z3427,Z7698,Z3427,Z3427⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5421 u42 42),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u84 Z1437 84),(R u58 Z6325 58),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2344 u110 110),Z7076,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3756,(R Z7819 u108 108),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3787,(R Z7833 u108 108),(R u1 Z5 1)⟩,⟨(R u7 Z710 7),Z5428,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1447,Z6348,Z1447,Z1447⟩,⟨(R u63 Z2404 63),(R Z7128 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z4300 u26 26) u117 117),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z859,Z5627,Z859,Z859⟩,⟨Z1706,(R u58 Z6581 58),Z1706,Z1706⟩,⟨(R u116 (R u84 Z2707 84) 116),Z7313,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4793 u26 26) u50 50),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1060,(R (R (R Z5858 u50 50) u60 60) u117 117),Z1060,Z1060⟩,⟨Z1885,Z6773,Z1885,Z1885⟩,⟨(R u121 Z3048 121),(R Z7508 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z548,(R Z5194 u26 26),Z548,Z548⟩,⟨Z1222,Z6100,Z1222,Z1222⟩,⟨Z2042,(R Z6874 u108 108),Z2042,Z2042⟩,⟨Z3445,Z7707,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3880,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z748 71),Z5483,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1559,Z6416,Z1559,Z1559⟩,⟨Z2472,(R Z7163 u108 108),Z2472,Z2472⟩⟩,⟨⟨Z269,Z4372,Z269,Z269⟩,⟨Z909,(R (R Z5670 u42 42) u60 60),Z909,Z909⟩,⟨Z1759,(R Z6640 u108 108),Z1759,Z1759⟩,⟨(R Z2821 u117 117),(R Z7366 u108 108),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4839 u42 42),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1123 u94 94),(R u58 Z5922 58),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1924,(R Z6802 u108 108),Z1924,Z1924⟩,⟨(R u126 Z3302 126),Z7581,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z584,(R (R Z5271 u42 42) u50 50),Z584,Z584⟩,⟨Z1282,Z6168,Z1282,Z1282⟩,⟨Z2072,Z6926,Z2072,Z2072⟩,⟨Z3519,(R (R Z7737 u28 28) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3992,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z783,(R Z5517 u117 117),Z783,Z783⟩,⟨(R Z1605 u127 127),Z6472,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2542 121),Z7241,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4490 u50 50),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z997 84),(R (R Z5711 u42 42) u50 50),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1794,Z6708,Z1794,Z1794⟩,⟨(R Z2874 u117 117),Z7428,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z472,Z4934,Z472,Z472⟩,⟨(R u71 Z1158 71),Z5996,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1972 u110 110),Z6832,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3328,(R Z7619 u108 108),Z3328,Z3328⟩⟩,⟨⟨Z618,(R (R Z5338 u26 26) u60 60),Z618,Z618⟩,⟨Z1378,Z6236,Z1378,Z1378⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6988 u108 108),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3609,(R (R Z7763 u28 28) u108 108),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4190 u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z808,(R Z5562 u117 117),Z808,Z808⟩,⟨(R Z1655 u94 94),Z6532,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u116 Z2647 116),Z7273,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4666 u60 60),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1013 84),(R Z5819 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1836,(R Z6744 u108 108),Z1836,Z1836⟩,⟨(R u116 Z2921 116),Z7461,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z490,(R Z4989 u60 60),Z490,Z490⟩,⟨Z1202,Z6052,Z1202,Z1202⟩,⟨(R u71 Z2010 71),(R Z6852 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3384,Z7667,Z3384,Z3384⟩⟩,⟨⟨Z653,(R (R Z5401 u26 26) u60 60),Z653,Z653⟩,⟨Z1426,Z6292,Z1426,Z1426⟩,⟨(R (R u107 Z2240 107) u108 108),(R Z7027 u108 108),(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3666,(R Z7791 u108 108),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3821,(R Z7839 u108 108),(R u1 Z12 1)⟩,⟨(R u7 Z719 7),(R Z5433 u42 42),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1485,(R Z6364 u28 28),Z1485,Z1485⟩,⟨(R u63 Z2417 63),(R (R Z7133 u28 28) u108 108),(R u63 Z2417 63),(R u63 Z2417 63)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4313,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z891 84),(R Z5636 u60 60),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1740,Z6592,Z1740,Z1740⟩,⟨(R u116 (R u84 Z2711 84) 116),Z7327,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4811 u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1074 u117 117),(R Z5866 u60 60),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1895,Z6779,Z1895,Z1895⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7525 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z555,(R Z5218 u117 117),Z555,Z555⟩,⟨(R u84 Z1226 84),Z6116,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2052,(R Z6880 u108 108),Z2052,Z2052⟩,⟨Z3469,(R Z7714 u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3885,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z758,(R (R Z5497 u50 50) u60 60),Z758,Z758⟩,⟨(R u63 Z1569 63),Z6428,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2479 u64 64),(R Z7192 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨Z289,(R Z4405 u117 117),Z289,Z289⟩,⟨Z928,(R Z5685 u60 60),Z928,Z928⟩,⟨Z1764,Z6656,Z1764,Z1764⟩,⟨Z2828,Z7377,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4866 u42 42) u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1128 u94 94),(R u58 Z5942 58),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1937,Z6812,Z1937,Z1937⟩,⟨(R u126 Z3306 126),(R (R Z7593 u28 28) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z594 u108 108),Z5293,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6184,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2077,Z6953,Z2077,Z2077⟩,⟨Z3545,(R Z7743 u28 28),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4024,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z791,Z5527,Z791,Z791⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6484,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2589 116),(R Z7249 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z313 7),Z4542,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u84 Z1001 84),(R Z5750 u60 60),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u107 Z1808 107),Z6719,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2878,(R Z7444 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z478,Z4958,Z478,Z478⟩,⟨(R u71 Z1167 71),Z6008,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1977,(R Z6839 u28 28),Z1977,Z1977⟩,⟨Z3352,(R Z7627 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z625,(R (R Z5357 u26 26) u50 50),Z625,Z625⟩,⟨Z1386,Z6248,Z1386,Z1386⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z6996 u28 28),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3614,Z7771,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4222,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z814 1),(R (R Z5575 u50 50) u60 60),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R Z6548 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,(R Z7279 u108 108),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z330 71),(R Z4695 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1017 84),(R Z5828 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u116 Z1850 116),(R Z6754 u28 28),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2954 121),(R Z7470 u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z514,(R Z5000 u60 60),Z514,Z514⟩,⟨Z1206,(R Z6064 u28 28),Z1206,Z1206⟩,⟨(R u71 Z2018 71),Z6857,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3390,(R Z7678 u108 108),Z3390,Z3390⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5406 u26 26) u50 50) u60 60),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1430,Z6308,Z1430,Z1430⟩,⟨Z2310,Z7047,Z2310,Z2310⟩,⟨Z3691,Z7798,Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3829,Z7847,(R u1 Z17 1)⟩,⟨(R u7 Z725 7),Z5438,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1497 u94 94),(R u58 Z6377 58),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u107 Z2434 107),(R Z7148 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4342,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z899,(R Z5645 u60 60),Z899,Z899⟩,⟨Z1749,Z6608,Z1749,Z1749⟩,⟨(R (R (R Z2740 u49 49) u54 54) u61 61),Z7346,(R (R (R Z2740 u49 49) u54 54) u61 61),(R (R (R Z2740 u49 49) u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z4819,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1079,(R u58 Z5886 58),Z1079,Z1079⟩,⟨Z1902,Z6787,Z1902,Z1902⟩,⟨(R u126 Z3197 126),Z7540,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z570 u28 28),Z5224,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u121 Z1268 121),(R Z6132 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2057,Z6895,Z2057,Z2057⟩,⟨Z3489,Z7720,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3915,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z771,(R Z5506 u60 60),Z771,Z771⟩,⟨Z1582,Z6448,Z1582,Z1582⟩,⟨Z2500,Z7208,Z2500,Z2500⟩⟩,⟨⟨Z295,Z4409,Z295,Z295⟩,⟨(R Z942 u20 20),(R (R Z5694 u50 50) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1771,Z6672,Z1771,Z1771⟩,⟨(R u63 Z2833 63),(R Z7384 u108 108),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4896 u60 60),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1137 7),Z5964,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1956,Z6821,Z1956,Z1956⟩,⟨Z3319,Z7606,Z3319,Z3319⟩⟩,⟨⟨(R Z598 u108 108),(R Z5305 u60 60),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R (R Z1340 u94 94) u122 122),Z6200,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨Z2081,Z6964,Z2081,Z2081⟩,⟨Z3550,(R (R Z7750 u28 28) u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4056,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z798,Z5537,Z798,Z798⟩,⟨Z1638,Z6500,Z1638,Z1638⟩,⟨(R Z2611 u122 122),(R (R Z7253 u28 28) u108 108),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z4630,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5772 u42 42) u60 60),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1820,Z6725,Z1820,Z1820⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7448 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z482,Z4967,Z482,Z482⟩,⟨(R u71 Z1174 71),Z6028,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1987 7),(R Z6843 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3359,(R Z7639 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z632,(R Z5370 u26 26),Z632,Z632⟩,⟨Z1391,Z6260,Z1391,Z1391⟩,⟨(R u107 Z2232 107),Z7009,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3635,(R Z7778 u108 108),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z156,Z4244,Z156,Z156⟩,⟨(R u65 Z843 65),(R (R Z5582 u60 60) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),(R Z6560 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z7286,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z334,(R Z4722 u60 60),Z334,Z334⟩,⟨Z1034,(R (R Z5841 u50 50) u60 60),Z1034,Z1034⟩,⟨Z1857,Z6759,Z1857,Z1857⟩,⟨(R u121 Z2958 121),(R Z7479 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z519 u43 43),Z5037,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1210,Z6076,Z1210,Z1210⟩,⟨(R u71 Z2023 71),Z6863,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3422,(R Z7691 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z689,Z5418,Z689,Z689⟩,⟨(R u84 Z1434 84),Z6320,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2334,(R Z7072 u28 28),Z2334,Z2334⟩,⟨Z3738,(R Z7804 u108 108),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z740 71),Z5456,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1554,Z6400,Z1554,Z1554⟩,⟨Z2454,Z7155,Z2454,Z2454⟩⟩,⟨⟨Z247,Z4358,Z247,Z247⟩,⟨(R u84 Z904 84),(R Z5657 u50 50),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1755,Z6628,Z1755,Z1755⟩,⟨(R u126 Z2813 126),(R Z7356 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4830,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1105,(R u58 Z5906 58),Z1105,Z1105⟩,⟨(R Z1920 u117 117),Z6794,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R Z7553 u108 108),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z577,(R Z5243 u117 117),Z577,Z577⟩,⟨(R u121 Z1276 121),Z6144,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2067,(R Z6913 u108 108),Z2067,Z2067⟩,⟨Z3501,(R Z7729 u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3974,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z777,Z5513,Z777,Z777⟩,⟨(R Z1601 u127 127),Z6460,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2504 u110 110),Z7220,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4455 u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z948 84),Z5699,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1789 u43 43),(R u58 Z6685 58),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u63 Z2842 63),(R Z7392 u108 108),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R Z461 u26 26),Z4923,(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u7 Z1145 7),Z5980,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1963,(R Z6825 u108 108),Z1963,Z1963⟩,⟨Z3323,Z7613,Z3323,Z3323⟩⟩,⟨⟨Z605,(R (R Z5323 u26 26) u117 117),Z605,Z605⟩,⟨Z1370,Z6216,Z1370,Z1370⟩,⟨(R u121 Z2117 121),(R Z6982 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3591,(R (R Z7755 u28 28) u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4096,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z804,(R (R Z5549 u42 42) u60 60),Z804,Z804⟩,⟨Z1651,Z6512,Z1651,Z1651⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),Z7265,(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4636 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R (R Z5777 u42 42) u50 50) u60 60),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1827,Z6740,Z1827,Z1827⟩,⟨(R u116 Z2911 116),Z7456,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z486,Z4979,Z486,Z486⟩,⟨Z1184,Z6040,Z1184,Z1184⟩,⟨(R u7 Z1995 7),Z6848,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3376,Z7655,Z3376,Z3376⟩⟩,⟨⟨Z649,(R (R Z5391 u26 26) u50 50),Z649,Z649⟩,⟨(R u84 Z1422 84),Z6272,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z7018 u108 108),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨Z3647,(R Z7783 u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4274 u26 26) u42 42),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u65 Z851 65),(R Z5606 u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1700 65),(R u58 Z6573 58),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z7300,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4749 u60 60),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1046,(R (R Z5853 u50 50) u117 117),Z1046,Z1046⟩,⟨Z1871,Z6764,Z1871,Z1871⟩,⟨(R u121 Z2962 121),Z7494,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u107 Z538 107),Z5048,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1217,Z6084,Z1217,Z1217⟩,⟨Z2035,Z6869,Z2035,Z2035⟩,⟨Z3428,Z7699,Z3428,Z3428⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5423,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u84 Z1438 84),Z6328,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2345 u110 110),Z7089,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3759,(R Z7823 u108 108),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3803,Z7834,(R u1 Z6 1)⟩,⟨(R u7 Z713 7),(R Z5429 u60 60),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1461,Z6352,Z1461,Z1461⟩,⟨(R u63 Z2409 63),(R Z7129 u28 28),(R u63 Z2409 63),(R u63 Z2409 63)⟩⟩,⟨⟨(R u84 Z187 84),(R Z4304 u26 26),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z885 u20 20) u26 26),(R Z5628 u117 117),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z1713,Z6584,Z1713,Z1713⟩,⟨(R u116 (R u84 Z2708 84) 116),Z7314,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4797 u26 26) u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1070,(R (R Z5860 u50 50) u60 60),Z1070,Z1070⟩,⟨Z1888,Z6774,Z1888,Z1888⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7515,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z550,(R (R Z5202 u26 26) u50 50),Z550,Z550⟩,⟨Z1223,Z6104,Z1223,Z1223⟩,⟨Z2044,Z6875,Z2044,Z2044⟩,⟨Z3446,(R Z7708 u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z749 71),(R Z5484 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u63 Z1560 63),Z6420,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7167 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z270,Z4390,Z270,Z270⟩,⟨Z910,(R Z5681 u50 50),Z910,Z910⟩,⟨Z1760,Z6644,Z1760,Z1760⟩,⟨Z2825,Z7367,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z415 65),(R Z4843 u50 50),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1124 u94 94),(R u58 Z5926 58),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1925,Z6806,Z1925,Z1925⟩,⟨(R u126 Z3303 126),Z7582,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z586,(R (R Z5275 u42 42) u60 60),Z586,Z586⟩,⟨Z1317,Z6172,Z1317,Z1317⟩,⟨Z2073,Z6937,Z2073,Z2073⟩,⟨Z3521,(R Z7738 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3996,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z787,Z5518,Z787,Z787⟩,⟨Z1606,(R u58 Z6473 58),Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z7242,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4492 u50 50),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z998 84),(R (R Z5715 u42 42) u60 60),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u107 Z1799 107),Z6714,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7434 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z473,(R (R Z4950 u26 26) u60 60),Z473,Z473⟩,⟨(R u71 Z1161 71),Z6000,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1974 u110 110),Z6833,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3335,Z7620,Z3335,Z3335⟩⟩,⟨⟨Z620,(R (R Z5346 u26 26) u50 50),Z620,Z620⟩,⟨Z1379,Z6240,Z1379,Z1379⟩,⟨(R u121 Z2126 121),(R Z6992 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3610,(R (R Z7765 u28 28) u108 108),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4197,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z809,Z5563,Z809,Z809⟩,⟨(R Z1656 u94 94),(R Z6536 u28 28),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u116 Z2649 116),(R Z7274 u108 108),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4686 u50 50) u60 60),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5820,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1845,Z6745,Z1845,Z1845⟩,⟨(R u116 Z2923 116),Z7462,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z491,Z4994,Z491,Z491⟩,⟨(R Z1203 u20 20),Z6056,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u71 Z2012 71),Z6853,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3385,Z7668,Z3385,Z3385⟩⟩,⟨⟨Z654,(R (R Z5403 u26 26) u50 50),Z654,Z654⟩,⟨Z1427,Z6296,Z1427,Z1427⟩,⟨(R u107 Z2241 107),(R Z7031 u108 108),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3668,(R Z7793 u108 108),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,Z7841,(R u1 Z13 1)⟩,⟨(R u7 Z720 7),Z5435,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1487,Z6368,Z1487,Z1487⟩,⟨(R Z2423 u43 43),Z7139,(R Z2423 u43 43),(R Z2423 u43 43)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4316,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z892 84),(R (R Z5641 u50 50) u60 60),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1743,(R u58 Z6597 58),Z1743,Z1743⟩,⟨(R u116 (R u84 Z2712 84) 116),Z7334,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4813,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1075 u117 117),(R (R Z5869 u60 60) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1897,(R Z6783 u28 28),Z1897,Z1897⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7532,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z557,(R Z5220 u60 60),Z557,Z557⟩,⟨Z1228,Z6120,Z1228,Z1228⟩,⟨Z2053,Z6882,Z2053,Z2053⟩,⟨Z3470,Z7715,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3886,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z761,(R Z5499 u117 117),Z761,Z761⟩,⟨Z1574,Z6432,Z1574,Z1574⟩,⟨Z2488,Z7195,Z2488,Z2488⟩⟩,⟨⟨Z291,(R Z4406 u117 117),Z291,Z291⟩,⟨(R Z938 u20 20),(R Z5687 u50 50),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1765,(R Z6660 u108 108),Z1765,Z1765⟩,⟨Z2829,Z7378,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z424 65),(R Z4883 u50 50),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1129,(R u58 Z5950 58),Z1129,Z1129⟩,⟨Z1951,Z6813,Z1951,Z1951⟩,⟨(R Z3315 u127 127),Z7598,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z5301 u50 50) u60 60),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R (R Z1337 u94 94) u122 122),Z6188,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2078,(R Z6955 u108 108),Z2078,Z2078⟩,⟨Z3546,(R (R Z7744 u28 28) u108 108),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4028 u50 50),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z794,Z5529,Z794,Z794⟩,⟨(R (R Z1630 u30 30) u64 64),(R u58 Z6489 58),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2596,(R Z7250 u28 28),Z2596,Z2596⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4582 u42 42) u60 60),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1002 84),(R (R Z5762 u42 42) u50 50),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1814,(R Z6721 u28 28),Z1814,Z1814⟩,⟨Z2888,(R Z7445 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z479,(R Z4962 u117 117),Z479,Z479⟩,⟨(R u71 Z1169 71),Z6012,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1981 7),(R Z6840 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3353,(R Z7629 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z628,(R Z5360 u26 26),Z628,Z628⟩,⟨Z1388,Z6252,Z1388,Z1388⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z6997 u28 28) u108 108),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨Z3617,Z7775,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4224,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z817 1),(R Z5577 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),(R u58 (R Z6549 u28 28) 58),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,Z7280,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z331 71),(R Z4702 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1023,Z5829,Z1023,Z1023⟩,⟨Z1851,Z6756,Z1851,Z1851⟩,⟨(R u121 Z2955 121),Z7474,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z515 u43 43),Z5005,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1207 u20 20),(R u58 Z6065 58),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2019 71),Z6858,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3412,Z7679,Z3412,Z3412⟩⟩,⟨⟨Z679,(R (R Z5410 u26 26) u60 60),Z679,Z679⟩,⟨(R u84 Z1431 84),(R Z6312 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),Z7059,(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,⟨Z3694,(R Z7799 u108 108),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R Z7850 u108 108),(R u1 Z18 1)⟩,⟨(R u71 Z733 71),(R Z5439 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1498 u94 94),Z6380,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u107 Z2438 107),Z7152,(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4350,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z901 84),(R Z5647 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1750,Z6612,Z1750,Z1750⟩,⟨(R (R (R Z2741 u49 49) u54 54) u61 61),Z7347,(R (R (R Z2741 u49 49) u54 54) u61 61),(R (R (R Z2741 u49 49) u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4822 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1082,(R u58 Z5890 58),Z1082,Z1082⟩,⟨Z1908,Z6788,Z1908,Z1908⟩,⟨(R u126 Z3201 126),Z7547,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z573,Z5227,Z573,Z573⟩,⟨(R u121 Z1270 121),(R u58 Z6133 58),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2058,(R Z6907 u28 28),Z2058,Z2058⟩,⟨Z3491,Z7722,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3923,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z772,Z5509,Z772,Z772⟩,⟨Z1584,Z6452,Z1584,Z1584⟩,⟨(R (R Z2501 u108 108) u110 110),Z7209,(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩⟩,⟨⟨Z296,(R Z4416 u60 60),Z296,Z296⟩,⟨Z943,(R Z5695 u50 50),Z943,Z943⟩,⟨Z1777,(R (R u58 Z6673 58) u108 108),Z1777,Z1777⟩,⟨(R u63 Z2836 63),Z7385,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z436,(R Z4898 u117 117),Z436,Z436⟩,⟨(R u7 Z1139 7),Z5968,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1957,Z6822,Z1957,Z1957⟩,⟨Z3320,Z7607,Z3320,Z3320⟩⟩,⟨⟨Z599,(R Z5307 u117 117),Z599,Z599⟩,⟨Z1341,Z6204,Z1341,Z1341⟩,⟨Z2082,Z6965,Z2082,Z2082⟩,⟨Z3551,(R Z7751 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4068,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z800,(R Z5538 u117 117),Z800,Z800⟩,⟨Z1639,Z6504,Z1639,Z1639⟩,⟨Z2613,(R Z7254 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z318 71),Z4632,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5774 u42 42) u50 50),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1822,Z6726,Z1822,Z1822⟩,⟨(R u116 Z2905 116),(R (R Z7449 u28 28) u108 108),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z483,Z4968,Z483,Z483⟩,⟨(R u71 Z1175 71),(R u58 Z6029 58),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1990 7),(R (R Z6844 u28 28) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3372,(R Z7646 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z635,(R (R Z5371 u26 26) u60 60),Z635,Z635⟩,⟨Z1392,Z6264,Z1392,Z1392⟩,⟨(R u107 Z2233 107),(R Z7012 u108 108),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3642,Z7779,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4248 u60 60),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u65 Z845 65),(R Z5584 u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1694 65),(R u58 (R Z6565 u28 28) 58),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2697 116),(R Z7287 u108 108),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4724 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1038,Z5844,Z1038,Z1038⟩,⟨(R u116 Z1860 116),(R Z6760 u108 108),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z2959 121),Z7480,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u107 Z526 107),(R Z5040 u60 60),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1212,(R u58 Z6077 58),Z1212,Z1212⟩,⟨Z2024,Z6864,Z2024,Z2024⟩,⟨Z3424,(R Z7692 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z699 u94 94),Z5419,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u84 Z1435 84),(R u58 Z6321 58),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2336,Z7073,Z2336,Z2336⟩,⟨Z3754,(R Z7808 u108 108),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z742 71),Z5459,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1555,Z6404,Z1555,Z1555⟩,⟨Z2459,Z7158,Z2459,Z2459⟩⟩,⟨⟨Z259,(R Z4364 u60 60),Z259,Z259⟩,⟨(R u84 Z905 84),(R Z5661 u60 60),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1756,Z6632,Z1756,Z1756⟩,⟨(R u126 Z2815 126),(R Z7357 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z387,(R Z4832 u50 50),Z387,Z387⟩,⟨Z1108,(R u58 Z5910 58),Z1108,Z1108⟩,⟨(R Z1921 u117 117),Z6798,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R Z7557 u108 108),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z578,(R Z5256 u60 60),Z578,Z578⟩,⟨(R u121 Z1277 121),Z6148,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2068,Z6920,Z2068,Z2068⟩,⟨Z3503,(R Z7734 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3976,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z779,Z5514,Z779,Z779⟩,⟨(R Z1602 u127 127),Z6464,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R (R Z2506 u108 108) u110 110),Z7221,(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4456 u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z950 84),(R Z5702 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1790 u43 43),Z6688,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2848,Z7405,Z2848,Z2848⟩⟩,⟨⟨(R Z462 u42 42),Z4925,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u7 Z1146 7),Z5984,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1966,Z6826,Z1966,Z1966⟩,⟨Z3324,(R Z7614 u108 108),Z3324,Z3324⟩⟩,⟨⟨Z606,(R (R Z5325 u26 26) u60 60),Z606,Z606⟩,⟨Z1372,(R Z6220 u108 108),Z1372,Z1372⟩,⟨(R u121 Z2119 121),Z6985,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3593,(R Z7756 u28 28),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4108 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z805,Z5559,Z805,Z805⟩,⟨Z1652,Z6516,Z1652,Z1652⟩,⟨(R u116 Z2642 116),Z7266,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4640,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1010 84),(R (R Z5781 u42 42) u60 60),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1829,Z6741,Z1829,Z1829⟩,⟨Z2914,(R Z7457 u108 108),Z2914,Z2914⟩⟩,⟨⟨Z487,Z4983,Z487,Z487⟩,⟨Z1196,(R u58 Z6041 58),Z1196,Z1196⟩,⟨(R u7 Z1996 7),Z6849,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3378,Z7659,Z3378,Z3378⟩⟩,⟨⟨Z650,(R (R Z5393 u26 26) u117 117),Z650,Z650⟩,⟨Z1423,Z6276,Z1423,Z1423⟩,⟨(R (R u107 Z2237 107) u108 108),Z7019,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨Z3649,(R Z7787 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4284 u26 26),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u65 Z853 65),(R (R Z5611 u42 42) u50 50),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1701 65),Z6576,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z7301,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨(R u7 Z339 7),Z4770,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1047,(R Z5854 u50 50),Z1047,Z1047⟩,⟨Z1873,(R Z6769 u28 28),Z1873,Z1873⟩,⟨(R u121 Z2963 121),Z7495,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z540,(R Z5049 u60 60),Z540,Z540⟩,⟨(R u84 Z1219 84),(R (R u58 Z6085 58) u108 108),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2036,(R Z6870 u108 108),Z2036,Z2036⟩,⟨Z3434,Z7700,Z3434,Z3434⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5424,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1439,Z6332,Z1439,Z1439⟩,⟨(R Z2346 u110 110),Z7101,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3762,Z7824,Z3762,Z3762⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3805,Z7836,(R u1 Z7 1)⟩,⟨(R u7 Z714 7),Z5431,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z6356,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨(R u63 Z2411 63),(R Z7131 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩⟩,⟨⟨Z189,(R (R Z4306 u26 26) u60 60),Z189,Z189⟩,⟨(R (R Z887 u20 20) u50 50),Z5629,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R Z1735 u50 50),(R (R u58 Z6585 58) u108 108),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u116 Z2709 116),Z7325,(R u116 Z2709 116),(R u116 Z2709 116)⟩⟩,⟨⟨(R u7 Z344 7),Z4799,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1072 u117 117),(R Z5863 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1893,(R Z6775 u108 108),Z1893,Z1893⟩,⟨(R u121 Z3059 121),Z7516,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z551,(R (R Z5206 u26 26) u60 60),Z551,Z551⟩,⟨Z1224,Z6108,Z1224,Z1224⟩,⟨Z2047,Z6877,Z2047,Z2047⟩,⟨Z3447,Z7712,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3882,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z751 71),(R Z5490 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1565,Z6424,Z1565,Z1565⟩,⟨(R (R Z2477 u46 46) u64 64),Z7181,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨Z287,Z4392,Z287,Z287⟩,⟨Z915,(R Z5683 u117 117),Z915,Z915⟩,⟨Z1761,Z6652,Z1761,Z1761⟩,⟨Z2826,Z7369,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z418 65),Z4856,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1126 u94 94),(R u58 Z5930 58),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1928,Z6810,Z1928,Z1928⟩,⟨(R u126 Z3304 126),(R Z7590 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z589,Z5287,Z589,Z589⟩,⟨Z1322,Z6176,Z1322,Z1322⟩,⟨Z2074,Z6939,Z2074,Z2074⟩,⟨Z3522,(R Z7740 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4010 u42 42),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z788,(R Z5519 u60 60),Z788,Z788⟩,⟨Z1614,Z6476,Z1614,Z1614⟩,⟨(R u121 Z2548 121),(R Z7244 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4506 u60 60),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z999 84),(R Z5736 u60 60),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u107 Z1802 107),Z6716,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R Z2876 u127 127),Z7438,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z476,Z4952,Z476,Z476⟩,⟨(R u71 Z1163 71),Z6004,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1975 u110 110),Z6834,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3341,(R Z7623 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z621,(R (R Z5350 u26 26) u60 60),Z621,Z621⟩,⟨Z1381,Z6244,Z1381,Z1381⟩,⟨(R u121 Z2128 121),(R Z6994 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3611,Z7769,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4200,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z810,(R Z5568 u117 117),Z810,Z810⟩,⟨(R Z1658 u94 94),(R Z6544 u28 28),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2655,Z7275,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4688 u50 50) u60 60),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5821 u60 60),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u116 Z1847 116),Z6750,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2924,(R Z7464 u108 108),Z2924,Z2924⟩⟩,⟨⟨Z492,(R Z4998 u117 117),Z492,Z492⟩,⟨(R Z1204 u20 20),Z6060,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u71 Z2013 71),Z6855,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3386,(R Z7669 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z657,(R (R (R Z5404 u26 26) u50 50) u117 117),Z657,Z657⟩,⟨(R u84 Z1428 84),Z6300,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2260,(R Z7043 u28 28),Z2260,Z2260⟩,⟨Z3670,Z7795,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R Z7843 u108 108),(R u1 Z15 1)⟩,⟨(R u7 Z722 7),Z5436,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1495 u94 94),Z6372,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u107 Z2428 107),Z7145,(R u107 Z2428 107),(R u107 Z2428 107)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4319,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z894 84),(R Z5643 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1744,Z6600,Z1744,Z1744⟩,⟨(R u116 Z2713 116),Z7337,(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨(R u71 Z364 71),Z4815,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1076,(R u58 Z5874 58),Z1076,Z1076⟩,⟨Z1898,Z6785,Z1898,Z1898⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7533,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z561,Z5222,Z561,Z561⟩,⟨Z1232,Z6124,Z1232,Z1232⟩,⟨Z2054,Z6892,Z2054,Z2054⟩,⟨Z3471,Z7718,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3895,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z762,(R Z5501 u60 60),Z762,Z762⟩,⟨Z1580,(R Z6436 u108 108),Z1580,Z1580⟩,⟨Z2489,Z7196,Z2489,Z2489⟩⟩,⟨⟨Z293,(R Z4407 u117 117),Z293,Z293⟩,⟨(R Z940 u20 20),Z5690,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1766,Z6664,Z1766,Z1766⟩,⟨(R u63 Z2830 63),(R Z7379 u108 108),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4887 u60 60),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1132 7),Z5956,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1953,(R Z6814 u108 108),Z1953,Z1953⟩,⟨Z3317,Z7599,Z3317,Z3317⟩⟩,⟨⟨(R Z596 u108 108),(R Z5303 u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1338 u122 122),Z6192,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2079,Z6958,Z2079,Z2079⟩,⟨Z3547,(R Z7747 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4030,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z796,(R Z5530 u60 60),Z796,Z796⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6492,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2598 116),(R Z7251 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4584 u42 42) u60 60),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5766 u42 42) u60 60),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1818,Z6723,Z1818,Z1818⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7446 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z480,(R Z4964 u60 60),Z480,Z480⟩,⟨(R u71 Z1171 71),(R Z6016 u108 108),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1984 7),(R Z6841 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3355,Z7636,Z3355,Z3355⟩⟩,⟨⟨Z629,(R (R Z5361 u26 26) u60 60),Z629,Z629⟩,⟨Z1389,(R Z6256 u28 28),Z1389,Z1389⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z7003,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3619,Z7776,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4236,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z823 1),Z5578,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R Z6552 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2693 116),Z7282,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4709 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1027,(R Z5832 u117 117),Z1027,Z1027⟩,⟨(R u116 Z1854 116),Z6757,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u121 Z2956 121),(R Z7475 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z517 u43 43),(R Z5014 u42 42),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1208 u20 20),Z6068,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u71 Z2021 71),(R Z6859 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3413,(R Z7682 u108 108),Z3413,Z3413⟩⟩,⟨⟨Z680,(R (R (R Z5413 u26 26) u60 60) u117 117),Z680,Z680⟩,⟨Z1432,(R u58 Z6313 58),Z1432,Z1432⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),Z7061,(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,⟨Z3696,Z7800,Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3832,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z736 71),(R Z5441 u60 60),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1499,Z6384,Z1499,Z1499⟩,⟨(R u107 Z2440 107),Z7153,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4354 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z902 84),(R (R Z5648 u60 60) u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1752,(R Z6616 u108 108),Z1752,Z1752⟩,⟨(R u126 Z2809 126),(R Z7353 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4823,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1088,(R u58 Z5898 58),Z1088,Z1088⟩,⟨(R Z1918 u117 117),(R Z6789 u108 108),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126),(R Z7548 u108 108),(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126)⟩⟩,⟨⟨Z574,Z5230,Z574,Z574⟩,⟨(R u121 Z1271 121),Z6136,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2059,Z6910,Z2059,Z2059⟩,⟨Z3498,(R Z7723 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z35,Z3947,Z35,Z35⟩,⟨Z774,Z5510,Z774,Z774⟩,⟨Z1585,(R Z6456 u28 28),Z1585,Z1585⟩,⟨(R (R Z2502 u108 108) u110 110),(R Z7211 u108 108),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩⟩,⟨⟨Z297,Z4440,Z297,Z297⟩,⟨(R u84 Z945 84),(R (R Z5696 u50 50) u60 60),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1787 u43 43),(R Z6676 u108 108),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2837,(R Z7388 u108 108),Z2837,Z2837⟩⟩,⟨⟨Z440,(R (R Z4899 u60 60) u117 117),Z440,Z440⟩,⟨(R u7 Z1141 7),Z5972,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1960,Z6823,Z1960,Z1960⟩,⟨Z3321,(R Z7608 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z602,(R (R Z5308 u60 60) u117 117),Z602,Z602⟩,⟨Z1358,Z6208,Z1358,Z1358⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6976,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3575,(R Z7753 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4069,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z801,(R Z5543 u42 42),Z801,Z801⟩,⟨Z1640,Z6508,Z1640,Z1640⟩,⟨Z2632,(R Z7256 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z319 71),(R Z4633 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1007 84),(R (R (R Z5775 u42 42) u50 50) u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1823,(R Z6727 u108 108),Z1823,Z1823⟩,⟨(R u116 Z2909 116),(R Z7450 u28 28),(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z484,Z4971,Z484,Z484⟩,⟨Z1177,Z6032,Z1177,Z1177⟩,⟨(R u7 Z1992 7),(R Z6845 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3373,(R Z7647 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z646,(R (R (R Z5376 u26 26) u42 42) u50 50),Z646,Z646⟩,⟨Z1393,Z6268,Z1393,Z1393⟩,⟨(R u107 Z2234 107),Z7016,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3644,Z7781,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z163,(R Z4268 u26 26),Z163,Z163⟩,⟨(R u65 Z847 65),(R Z5596 u60 60),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1695 65),(R Z6568 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2698 116),(R Z7289 u108 108),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4741 u42 42),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1041,(R Z5847 u117 117),Z1041,Z1041⟩,⟨(R u116 Z1863 116),Z6761,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u121 Z2960 121),(R Z7483 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u107 Z529 107),(R (R Z5045 u50 50) u60 60),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u84 Z1213 84),Z6080,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2030,(R Z6865 u108 108),Z2030,Z2030⟩,⟨Z3425,(R (R Z7693 u28 28) u108 108),Z3425,Z3425⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5420,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1436,Z6324,Z1436,Z1436⟩,⟨(R Z2342 u110 110),Z7075,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3755,(R Z7812 u108 108),Z3755,Z3755⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z745 71),(R Z5460 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u63 Z1557 63),Z6408,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2461,(R Z7159 u108 108),Z2461,Z2461⟩⟩,⟨⟨Z267,Z4369,Z267,Z267⟩,⟨Z907,(R Z5665 u42 42),Z907,Z907⟩,⟨Z1757,Z6636,Z1757,Z1757⟩,⟨(R u126 Z2816 126),(R (R Z7358 u28 28) u108 108),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4834 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1114,(R u58 (R Z5914 u28 28) 58),Z1114,Z1114⟩,⟨(R Z1922 u117 117),Z6799,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R Z7561 u108 108),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩⟩,⟨⟨Z580,Z5260,Z580,Z580⟩,⟨(R u121 Z1279 121),Z6152,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2070,Z6923,Z2070,Z2070⟩,⟨Z3505,(R Z7735 u28 28),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3982,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z780,(R Z5515 u50 50),Z780,Z780⟩,⟨(R Z1603 u127 127),Z6468,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2535 121),(R Z7223 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4458,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z952 84),(R (R Z5703 u60 60) u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1791 u43 43),(R Z6692 u108 108),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7417,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z469,Z4929,Z469,Z469⟩,⟨(R u7 Z1148 7),Z5988,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1969,(R Z6829 u28 28),Z1969,Z1969⟩,⟨Z3325,Z7615,Z3325,Z3325⟩⟩,⟨⟨Z609,(R Z5332 u26 26),Z609,Z609⟩,⟨Z1373,Z6224,Z1373,Z1373⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6986,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3594,(R (R Z7759 u28 28) u108 108),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z88,Z4112,Z88,Z88⟩,⟨Z806,(R Z5560 u50 50),Z806,Z806⟩,⟨(R Z1653 u94 94),(R Z6520 u108 108),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u116 Z2645 116),(R Z7268 u108 108),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4644 u60 60),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R (R Z5784 u42 42) u60 60) u117 117),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1831,Z6742,Z1831,Z1831⟩,⟨(R u116 Z2916 116),Z7458,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z488,(R Z4985 u50 50),Z488,Z488⟩,⟨Z1197,Z6044,Z1197,Z1197⟩,⟨(R u7 Z1997 7),Z6850,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3380,Z7660,Z3380,Z3380⟩⟩,⟨⟨Z651,(R (R Z5395 u26 26) u60 60),Z651,Z651⟩,⟨Z1424,(R Z6280 u108 108),Z1424,Z1424⟩,⟨(R (R u107 Z2238 107) u108 108),Z7022,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨Z3651,Z7788,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4286 u26 26),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u65 Z854 65),(R (R Z5615 u42 42) u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1703 65),(R u58 Z6577 58),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z7302,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4780 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1049,(R (R Z5855 u50 50) u60 60),Z1049,Z1049⟩,⟨Z1876,Z6770,Z1876,Z1876⟩,⟨(R (R u121 Z2964 121) u122 122),Z7505,(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨Z546,(R (R Z5052 u60 60) u117 117),Z546,Z546⟩,⟨(R u84 Z1220 84),(R Z6088 u108 108),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2038,Z6871,Z2038,Z2038⟩,⟨Z3441,Z7705,Z3441,Z3441⟩⟩,⟨⟨Z705,(R Z5425 u50 50),Z705,Z705⟩,⟨(R u84 Z1440 84),(R Z6336 u108 108),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2401,Z7112,Z2401,Z2401⟩,⟨Z3763,Z7826,Z3763,Z3763⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p47400 ok47400)
