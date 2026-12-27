import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s34988 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211615) (lf 8781505937789120135176) (lf 90117)) (node (lf 1351717) (lf 1008926169741606923) (lf 1351717) (lf 1351717)) (node (lf 106115557171361) (lf 8486484153190006341676) (lf 106115557171361) (lf 106115557171361)) (node (lf 15504007331) (lf 1117010363385987158) (lf 15504007331) (lf 15504007331))) (node (node (lf 42333143965709) (lf 1035911484024225803) (lf 828750302298767380) (lf 42333143965709)) (node (lf 837765199746654346) (lf 8486276976612030644248) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7047012361) (lf 1026919678201331764) (lf 7047012361) (lf 7047012361)) (node (lf 1144045712428351662) (lf 1130507969470382092) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 29139004497941) (lf 837768496066019380) (lf 882806692772347936) (lf 29139004497941)) (node (lf 11879686289) (lf 1026904285038542872) (lf 11879686289) (lf 11879686289)) (node (lf 6107619411) (lf 963872581952913466) (lf 6107619411) (lf 6107619411)) (node (lf 2056411) (lf 1130514568150859812) (lf 2056411) (lf 2056411))) (node (node (lf 50031738740763) (lf 918839882200645643) (lf 1071967769371410506) (lf 50031738740763)) (node (lf 12953526425) (lf 125351439925276) (lf 12953526425) (lf 12953526425)) (node (lf 12765570287405265141786) (lf 8412679180088710447180) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3375389) (lf 138002265931850) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335431) (lf 3482023) (lf 7305577262904345001996) (lf 1335431)) (node (lf 15369281669) (lf 1026943869671735392) (lf 15369281669) (lf 15369281669)) (node (lf 14161584323) (lf 1144008871808679980) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 9372063002007264231514) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 253969) (lf 105557411463179) (lf 7231979442191768993812) (lf 253969)) (node (lf 97318390292621) (lf 8043600154838469885976) (lf 97318390292621) (lf 97318390292621)) (node (lf 58829979607107) (lf 864791191127326774) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007267) (lf 1103486372243030036) (lf 2007267) (lf 2007267))) (node (node (lf 954862087049461892) (lf 98965375500340) (lf 7231979450987862016036) (lf 954862087049461892)) (node (lf 12550824099) (lf 1008905279020367900) (lf 12550824099) (lf 12550824099)) (node (lf 121510330671253) (lf 1035930175990972474) (lf 121510330671253) (lf 121510330671253)) (node (lf 1720444884563509310) (lf 1130507971483648042) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1279039888305635348) (lf 1116998268757737483) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 105015911211163) (lf 6863008545114027376684) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832853197) (lf 9150611993433217990732) (lf 14832853197) (lf 14832853197)) (node (lf 3195179) (lf 6493884492663606050824) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11074084997) (lf 3383707) (lf 7010483400919983849484) (lf 11074084997)) (node (lf 127005875298467) (lf 126450951569419) (lf 127005875298467) (lf 127005875298467)) (node (lf 125908377182403) (lf 8412580087702768582708) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870067985174806694) (lf 1144040757645885542) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1187857) (lf 9329000476) (lf 6272613643467817746454) (lf 1187857)) (node (lf 3154468903) (lf 8412580072309605793816) (lf 3154468903) (lf 3154468903)) (node (lf 42336231399437) (lf 963870382929657910) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007253) (lf 1130514567211335702) (lf 2007253) (lf 2007253))) (node (node (lf 963870386017198214) (lf 1035927976698888203) (lf 7231979454286396899370) (lf 963870386017198214)) (node (lf 9002857885867424645268) (lf 102261695397916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1108007568553951430) (lf 9371900858127027437632) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105593) (lf 138001461477438) (lf 2105593) (lf 2105593))) (node (node (lf 35736342732825) (lf 963886877818667092) (lf 35736342732825) (lf 35736342732825)) (node (lf 69823350956091) (lf 7896071249239915102252) (lf 69823350956091) (lf 69823350956091)) (node (lf 140202833862875) (lf 981901274113589332) (lf 140202833862875) (lf 140202833862875)) (node (lf 3424567) (lf 6272586614173472079880) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 774702701744422923) (lf 5682272796012252938260) (lf 1122313)) (node (lf 101166882275464) (lf 981868287690506264) (lf 101166882275464) (lf 101166882275464)) (node (lf 127008023044291) (lf 8265105214304626065460) (lf 127008023044291) (lf 127008023044291)) (node (lf 827469) (lf 1130507969201946632) (lf 827469) (lf 827469))) (node (node (lf 11879587985) (lf 981879286095626284) (lf 7453232287984164061210) (lf 11879587985)) (node (lf 1450033) (lf 9371900836136794882072) (lf 1450033) (lf 1450033)) (node (lf 7449731147) (lf 864793390150582330) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 1130525562596212762) (lf 16712130743) (lf 16712130743))) (node (node (lf 88520954929289) (lf 981886979388424203) (lf 108863999836230) (lf 88520954929289)) (node (lf 9076653868811560468630) (lf 1117009263874179100) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794709) (lf 1026926275271098432) (lf 794709) (lf 794709)) (node (lf 3195149) (lf 1130534361105285182) (lf 3195149) (lf 3195149))) (node (node (lf 1008911880453030032) (lf 1144030862041055243) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 1144019871287689390) (lf 9371864818334892130348) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1585320401457250336) (lf 9372062998708729348180) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3260743) (lf 8781397851398063046664) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 286731) (lf 3514795) (lf 7453376393276635529224) (lf 286731)) (node (lf 10773348923200854310916) (lf 1035947770123173978) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 141300197695649) (lf 8412724198492798189612) (lf 141300197695649) (lf 141300197695649)) (node (lf 7047258149) (lf 8486511200076538052698) (lf 7047258149) (lf 7047258149))) (node (node (lf 81000834017446539126980612) (lf 1116976278524854283) (lf 720657309608706068) (lf 81000834017446539126980612)) (node (lf 26941055131685) (lf 7527082313574408159256) (lf 26941055131685) (lf 26941055131685)) (node (lf 860229) (lf 9371981916323250487348) (lf 860229) (lf 860229)) (node (lf 1949872) (lf 1130514566540247052) (lf 1949872) (lf 1949872))) (node (node (lf 46732801187861) (lf 954862086377865268) (lf 999900283084193824) (lf 46732801187861)) (node (lf 1466419) (lf 1143997876692402200) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 8486484160886587736122) (lf 14295916739) (lf 14295916739)) (node (lf 2056381) (lf 1130496976098770982) (lf 2056381) (lf 2056381))) (node (node (lf 85232590957989897410068490) (lf 963875879145439243) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9150449853405433594008) (lf 136347495776284) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 121510733373595) (lf 8265123241897275113548) (lf 121510733373595) (lf 121510733373595)) (node (lf 3490077) (lf 138003608223824) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3539315) (lf 8781316788803793485836) (lf 1597579)) (node (lf 125906229436549) (lf 123154631311456) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235342531) (lf 8412535051706494795828) (lf 15235342531) (lf 15235342531)) (node (lf 131407143526599) (lf 9371972933313251541088) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385055) (lf 116557561364508) (lf 8781532965983954173972) (lf 385055)) (node (lf 97318390243469) (lf 9371765728147973521432) (lf 97318390243469) (lf 97318390243469)) (node (lf 113813212455107) (lf 8265060179407863906358) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023651) (lf 1103503964429336596) (lf 2023651) (lf 2023651))) (node (node (lf 30238650343447) (lf 1144013270727770164) (lf 855785095410728998) (lf 30238650343447)) (node (lf 169328347856932) (lf 837769590141796380) (lf 169328347856932) (lf 169328347856932)) (node (lf 9003002017000365523092) (lf 9372062984415078187066) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204310388959) (lf 1130514568553513002) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2214846491) (lf 963882479772155980) (lf 2214846491) (lf 2214846491)) (node (lf 9224227824150619963546) (lf 7896026213243641315372) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1008927827197329612) (lf 9371981929517390020684) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3178801) (lf 5682263782215928414216) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 7010501415318493364236) (lf 13221601413)) (node (lf 12416508069) (lf 1144040757645852683) (lf 12416508069) (lf 12416508069)) (node (lf 125908377182341) (lf 8265060178308352278580) (lf 125908377182341) (lf 125908377182341)) (node (lf 8121032805) (lf 1130480481410842632) (lf 8121032805) (lf 8121032805))) (node (node (lf 5435957261) (lf 139647305891868) (lf 7305766419586253045782) (lf 5435957261)) (node (lf 7449468967) (lf 7822338305145354944536) (lf 7449468967) (lf 7449468967)) (node (lf 121509793849485) (lf 9150566945342316298294) (lf 121509793849485) (lf 121509793849485)) (node (lf 8121147495) (lf 1130534358420930582) (lf 8121147495) (lf 8121147495))) (node (node (lf 13745439023113) (lf 1116992771199516683) (lf 891806191687614506) (lf 13745439023113)) (node (lf 11437512784544503578646) (lf 105560230330396) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1108007568553853078) (lf 8486466149786613104704) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2105537) (lf 138002266783818) (lf 2105537) (lf 2105537))) (node (node (lf 53330676293661) (lf 1008922871206674443) (lf 53330676293661) (lf 53330676293661)) (node (lf 69823216705567) (lf 8486367059599694495788) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202699612375) (lf 8486511196778003169364) (lf 140202699612375) (lf 140202699612375)) (node (lf 3473723) (lf 828750301493461000) (lf 3473723) (lf 3473723)))) (node (node (node (lf 10268844169) (lf 819738704393715736) (lf 7010438369321756573716) (lf 10268844169)) (node (lf 32438613270563) (lf 83569997479960) (lf 32438613270563) (lf 32438613270563)) (node (lf 1035945575395639430) (lf 9371909858729212428340) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 69826438324327) (lf 1103492968507588616) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1812111379) (lf 1026915282369413164) (lf 7453250302382673575962) (lf 1812111379)) (node (lf 1369129474381430800) (lf 963853890255241240) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 13893198023) (lf 8412634134196832010298) (lf 13893198023) (lf 13893198023)) (node (lf 16577781975) (lf 1130496975696117792) (lf 16577781975) (lf 16577781975))) (node (node (lf 101715094446217) (lf 1026922976333217803) (lf 8191246185913173721150) (lf 101715094446217)) (node (lf 136901614297269) (lf 117654858416156) (lf 136901614297269) (lf 136901614297269)) (node (lf 696345) (lf 9150620994035402981440) (lf 696345) (lf 696345)) (node (lf 3244303) (lf 138001863278660) (lf 3244303) (lf 3244303))) (node (node (lf 2886000675) (lf 1008923973604081750) (lf 2886000675) (lf 2886000675)) (node (lf 35738356162593) (lf 8412670155297269645356) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709958095008) (lf 9371927891819419615318) (lf 123709958095008) (lf 123709958095008)) (node (lf 3342667) (lf 7305676339897124077576) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548899) (lf 3539303) (lf 8781541966586139164680) (lf 548899)) (node (lf 99517413499043) (lf 119856096428122) (lf 99517413499043) (lf 99517413499043)) (node (lf 9445602264933595545760) (lf 9371954890327439704108) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 125909316706469) (lf 8486529214475047567450) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 112711552868493) (lf 94560953008139) (lf 6272631656766815633428) (lf 112711552868493)) (node (lf 3020251173) (lf 8412526029114077249560) (lf 3020251173) (lf 3020251173)) (node (lf 663561) (lf 7896044233139708969014) (lf 663561) (lf 663561)) (node (lf 974931) (lf 134699570495500) (lf 974931) (lf 974931))) (node (node (lf 99516071190661) (lf 981883684142137396) (lf 8191210140623480274976) (lf 99516071190661)) (node (lf 3959873587) (lf 918828887084204060) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 8412724206189379584058) (lf 14430134419) (lf 14430134419)) (node (lf 2007261) (lf 1130512369261789222) (lf 2007261) (lf 2007261))) (node (node (lf 119859250946186) (lf 1008911876090232843) (lf 119859250946186) (lf 119859250946186)) (node (lf 1414164371814629402) (lf 7822230229749414133804) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 120410684874907) (lf 9371927886321861476428) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195173) (lf 138003608305758) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7158066364012550996100) (lf 3424633) (lf 828747003226963980) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 1144037459983581280) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1613893) (lf 8264979113515059462196) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 1144037459111002208) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1433745) (lf 123151744991239) (lf 999880487445594132) (lf 1433745)) (node (lf 846773498580123788) (lf 8264979098121896673304) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 927853687049044106) (lf 7896161326730020814902) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056403) (lf 1130488178931875862) (lf 2056403) (lf 2056403))) (node (node (lf 84023517546408279848181766) (lf 864791193341919286) (lf 8191210143922015158310) (lf 84023517546408279848181766)) (node (lf 103915996995733) (lf 1026920777309929500) (lf 103915996995733) (lf 103915996995733)) (node (lf 6376054807) (lf 8486421113790339317824) (lf 6376054807) (lf 6376054807)) (node (lf 9445881521099734106302) (lf 138000118644778) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 2080595991) (lf 1026932871938015243) (lf 2080595991) (lf 2080595991)) (node (lf 12685107381) (lf 7084387488397454164012) (lf 12685107381) (lf 12685107381)) (node (lf 69825498701911) (lf 8043744303011894837332) (lf 69825498701911) (lf 69825498701911)) (node (lf 3375413) (lf 7305577260705321746440) (lf 3375413) (lf 3375413)))) (node (node (node (lf 73735) (lf 123154362793995) (lf 7453250294686092181516) (lf 73735)) (node (lf 12416589989) (lf 139647037456490) (lf 12416589989) (lf 12416589989)) (node (lf 1026937276495052932) (lf 9150503893848021368884) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7181459499) (lf 1103472077786349576) (lf 7181459499) (lf 7181459499))) (node (node (lf 3288604689) (lf 819749699509993516) (lf 6493974574551758274586) (lf 3288604689)) (node (lf 12819243183) (lf 8486421091800106762264) (lf 12819243183) (lf 12819243183)) (node (lf 120960037978252) (lf 1026920777712959542) (lf 120960037978252) (lf 120960037978252)) (node (lf 8523800663) (lf 1130496975293464602) (lf 8523800663) (lf 8523800663))) (node (node (lf 1677910025) (lf 864793387331960843) (lf 8781505959779352690736) (lf 1677910025)) (node (lf 101717107859607) (lf 1008918473160097820) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120885333) (lf 8412697187890150195264) (lf 8120885333) (lf 8120885333)) (node (lf 3227907) (lf 16443179112) (lf 3227907) (lf 3227907))) (node (node (lf 106113677861009) (lf 1026937269984591883) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691372719) (lf 7822338316140471222316) (lf 106115691372719) (lf 106115691372719)) (node (lf 1144037465621479630) (lf 8486529211176512684116) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3375425) (lf 6493992579054663139336) (lf 3375425) (lf 3375425)))) (node (node (node (lf 221195) (lf 918817896196046872) (lf 6272586620770541846548) (lf 221195)) (node (lf 90067113590792198824411146) (lf 6862963498122637312024) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 581701) (lf 9150566944242804670516) (lf 581701) (lf 581701)) (node (lf 13503584176538449985582) (lf 1130525561388253192) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 12013707411) (lf 94567328989228) (lf 855785094605422618) (lf 12013707411)) (node (lf 12953460911) (lf 8412697165899917639704) (lf 12953460911) (lf 12953460911)) (node (lf 16040714439) (lf 8265096210403906191418) (lf 16040714439) (lf 16040714439)) (node (lf 8121147497) (lf 137999447359520) (lf 8121147497) (lf 8121147497))) (node (node (lf 828750302635278484) (lf 102263641948218) (lf 891820485338775620) (lf 828750302635278484)) (node (lf 12416639129) (lf 119853881704476) (lf 12416639129) (lf 12416639129)) (node (lf 8120967193) (lf 7896161338824648720460) (lf 8120967193) (lf 8120967193)) (node (lf 3162391) (lf 1130514570432561222) (lf 3162391) (lf 3162391))) (node (node (lf 12013838499) (lf 1035945571368353878) (lf 12013838499) (lf 12013838499)) (node (lf 175926222913568) (lf 9371900847131911159852) (lf 175926222913568) (lf 175926222913568)) (node (lf 140752589652128) (lf 9150593984532266614870) (lf 140752589652128) (lf 140752589652128)) (node (lf 3490133) (lf 855785093397463048) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204357) (lf 3506539) (lf 6272559594774731063308) (lf 1204357)) (node (lf 11611185285) (lf 1144034160575987723) (lf 11611185285) (lf 11611185285)) (node (lf 1597507) (lf 9371972904725949218860) (lf 1597507) (lf 1597507)) (node (lf 134155788124324) (lf 1035947768177016922) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 7527046280383705464964) (lf 98965375057948) (lf 8191120062033862934548) (lf 7527046280383705464964)) (node (lf 3288702989) (lf 7084369463003828371480) (lf 3288702989) (lf 3288702989)) (node (lf 50033081294923) (lf 837769593363054646) (lf 50033081294923) (lf 50033081294923)) (node (lf 679987) (lf 1103475377126588436) (lf 679987) (lf 679987))) (node (node (lf 810731505810817156) (lf 1035926877187244043) (lf 8781650066171335786528) (lf 810731505810817156)) (node (lf 12148170899) (lf 94565113888796) (lf 12148170899) (lf 12148170899)) (node (lf 5704933397) (lf 9371954898024021098554) (lf 5704933397) (lf 5704933397)) (node (lf 2089087) (lf 134701315325990) (lf 2089087) (lf 2089087))) (node (node (lf 18143888236557) (lf 1035933474257109003) (lf 18143888236557) (lf 18143888236557)) (node (lf 105016045559963) (lf 8486313016404165951532) (lf 105016045559963) (lf 105016045559963)) (node (lf 9224362949183415074970) (lf 9150593979034708475980) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227943) (lf 5903588682303826657288) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3187075) (lf 7453178237092054122508) (lf 2483134469)) (node (lf 15503515811) (lf 1117018060974129252) (lf 15503515811) (lf 15503515811)) (node (lf 6778691653) (lf 7527136372163099492404) (lf 6778691653) (lf 6778691653)) (node (lf 1108016365720846502) (lf 1117018059967381604) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1433735) (lf 125353654517788) (lf 6272586621870053474326) (lf 1433735)) (node (lf 3288719403) (lf 9371783742546483036184) (lf 3288719403) (lf 3288719403)) (node (lf 1679437) (lf 9150539923744552026166) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 1130500273559961622) (lf 1728691) (lf 1728691))) (node (node (lf 118209782161559) (lf 1008906378532012043) (lf 7010555475006696325162) (lf 118209782161559)) (node (lf 9002857885867424759972) (lf 963872580610506780) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 8265096213702441074752) (lf 135804653068487) (lf 135804653068487)) (node (lf 17249067257) (lf 1130514568956166192) (lf 17249067257) (lf 17249067257))) (node (node (lf 6375596055) (lf 112159515033676) (lf 6375596055) (lf 6375596055)) (node (lf 12685058221) (lf 837764095804915756) (lf 12685058221) (lf 12685058221)) (node (lf 105785658228184424664121374) (lf 9150548947436481200212) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3506485) (lf 7305586267904576503816) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1122439) (lf 136348770959367) (lf 891813890684928012) (lf 1122439)) (node (lf 828759099600830600) (lf 1144050654123114616) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 6912925767) (lf 8412670159695316156468) (lf 6912925767) (lf 6912925767)) (node (lf 13355938164155175485482) (lf 1103475376321282056) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 10805715085) (lf 918828891043889196) (lf 6272631660065350516762) (lf 10805715085)) (node (lf 16040452267) (lf 8265096191712208519192) (lf 16040452267) (lf 16040452267)) (node (lf 6376005711) (lf 1144014369366818870) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 1130511268944838682) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214797321) (lf 954865381221548043) (lf 104465953521726) (lf 2214797321)) (node (lf 9076653869361651925158) (lf 981901273039798300) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510272537) (lf 9371927879724791709760) (lf 6510272537) (lf 6510272537)) (node (lf 3383707) (lf 138001460625470) (lf 3383707) (lf 3383707))) (node (node (lf 105563922038928) (lf 116555346771979) (lf 105563922038928) (lf 105563922038928)) (node (lf 140200551866543) (lf 8412634126500250615852) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510338129) (lf 1035944469642133588) (lf 6510338129) (lf 6510338129)) (node (lf 3522881) (lf 828753600028393480) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1269899) (lf 1008889885857349643) (lf 7305604288900155785236) (lf 1269899)) (node (lf 102816082665643) (lf 7895981166252251250712) (lf 102816082665643) (lf 102816082665643)) (node (lf 7047094343) (lf 1008905279691817012) (lf 7047094343) (lf 7047094343)) (node (lf 17114718415) (lf 1130485979237498892) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013756563) (lf 1144008872681259052) (lf 7453376403172240179226) (lf 12013756563)) (node (lf 11879686289) (lf 8412724187497681911832) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502292496) (lf 9371900854828492554298) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1153058410315284664) (lf 1130507971080994852) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1269787) (lf 1116994971498381370) (lf 8781560015069509140550) (lf 1269787)) (node (lf 106115288703129) (lf 123152416636956) (lf 106115288703129) (lf 106115288703129)) (node (lf 1558297154224275530) (lf 954875278302806092) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293463) (lf 134703462809670) (lf 3293463) (lf 3293463))) (node (node (lf 15235080355) (lf 1117010363385823243) (lf 15235080355) (lf 15235080355)) (node (lf 106115691389089) (lf 9150548925446248644652) (lf 106115691389089) (lf 106115691389089)) (node (lf 15504023779) (lf 9150611998930776129622) (lf 15504023779) (lf 15504023779)) (node (lf 3440987) (lf 999900281473581064) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 7305793433487435923464) (lf 155653)) (node (lf 55528894341157) (lf 1008926172627337306) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557105825) (lf 981879283881033772) (lf 106115557105825) (lf 106115557105825)) (node (lf 1035953273856082082) (lf 1144031961552863318) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 42333143932933) (lf 1035911486507892760) (lf 7010483405318030360596) (lf 42333143932933)) (node (lf 837764100167843978) (lf 9150359763266782461976) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 663621) (lf 9150611980239078457396) (lf 663621) (lf 663621)) (node (lf 17248936113) (lf 1103489670241091596) (lf 17248936113) (lf 17248936113))) (node (node (lf 46731190542357) (lf 864790088797028363) (lf 891813892027105312) (lf 46731190542357)) (node (lf 1581233) (lf 9150611964845915668504) (lf 1581233) (lf 1581233)) (node (lf 6107586579) (lf 9371909862027747311674) (lf 6107586579) (lf 6107586579)) (node (lf 2056379) (lf 137999715794980) (lf 2056379) (lf 2056379))) (node (node (lf 50031738707987) (lf 918839886428602432) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711688377) (lf 1117018059967332380) (lf 16711688377) (lf 16711688377)) (node (lf 122610379350219) (lf 963882477557563468) (lf 122610379350219) (lf 122610379350219)) (node (lf 3391773) (lf 1130525565817438282) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597575) (lf 3359091) (lf 7453151215494289850380) (lf 1597575)) (node (lf 99517413499013) (lf 1035951066443415563) (lf 99517413499013) (lf 99517413499013)) (node (lf 15235326147) (lf 9372062976718496792620) (lf 15235326147) (lf 15235326147)) (node (lf 61029808136231) (lf 8486529217773582450784) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253963) (lf 105562444922908) (lf 7453367392674450538516) (lf 253963)) (node (lf 103915460059301) (lf 8412535036313332006936) (lf 103915460059301) (lf 103915460059301)) (node (lf 99739700883462732043010058) (lf 9150449851752004452406) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007251) (lf 1130512368053829652) (lf 2007251) (lf 2007251))) (node (node (lf 954862087250813060) (lf 1116991671687872523) (lf 855774096133701668) (lf 954862087250813060)) (node (lf 12550824083) (lf 1026919677798285340) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653364932) (lf 9150620990736868098106) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1720444884026638398) (lf 1103489672254357546) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 1279039888305635340) (lf 1116998270033264704) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 102816351084699) (lf 7084369473998944649260) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305045) (lf 9371972922318135263308) (lf 15101305045) (lf 15101305045)) (node (lf 3244331) (lf 828739306377019400) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221568645) (lf 3408255) (lf 7305631306099873546252) (lf 13221568645)) (node (lf 127005875364007) (lf 126453166194790) (lf 127005875364007) (lf 127005875364007)) (node (lf 125908377247941) (lf 864790091615698996) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755045) (lf 9372063008604333998182) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1140957193) (lf 136347495137291) (lf 828750302432985110) (lf 1140957193)) (node (lf 4228243499) (lf 864774698452910104) (lf 4228243499) (lf 4228243499)) (node (lf 44535388872717) (lf 8265123229802647207990) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007221) (lf 137998776270870) (lf 2007221) (lf 2007221))) (node (node (lf 963870385950048390) (lf 1035927979182309430) (lf 7305766430581369323562) (lf 963870385950048390)) (node (lf 1499191) (lf 1116994970222805020) (lf 1499191) (lf 1499191)) (node (lf 999917328870719638) (lf 8043744292016778559552) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17249018081) (lf 134703329247300) (lf 17249018081) (lf 17249018081))) (node (node (lf 53328528777241) (lf 981901276328181844) (lf 53328528777241) (lf 53328528777241)) (node (lf 69823350956087) (lf 8043645201829859950636) (lf 69823350956087) (lf 69823350956087)) (node (lf 123710025162959) (lf 9150566961834990714964) (lf 123710025162959) (lf 123710025162959)) (node (lf 3359035) (lf 828747002958528520) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9739988966106397196292) (lf 774702708119928856) (lf 5903633724897170210836) (lf 9739988966106397196292)) (node (lf 101166882259080) (lf 1008889885857382424) (lf 101166882259080) (lf 101166882259080)) (node (lf 127008023109831) (lf 8412679166894570913844) (lf 127008023109831) (lf 127008023109831)) (node (lf 827437) (lf 1103489669972656136) (lf 827437) (lf 827437))) (node (node (lf 792721505079361672) (lf 1008900880973791243) (lf 6494019610548032061466) (lf 792721505079361672)) (node (lf 35737416605713) (lf 8043744270026546003992) (lf 35737416605713) (lf 35737416605713)) (node (lf 6375989319) (lf 9150449853951027707962) (lf 6375989319) (lf 6375989319)) (node (lf 17114783975) (lf 134700510019610) (lf 17114783975) (lf 17114783975))) (node (node (lf 101715631349911) (lf 981886982677020730) (lf 108864000032838) (lf 101715631349911)) (node (lf 106115288719541) (lf 1144030862041055260) (lf 106115288719541) (lf 106115288719541)) (node (lf 8120967253) (lf 9150611986836148224064) (lf 8120967253) (lf 8120967253)) (node (lf 3244301) (lf 1103490773510832196) (lf 3244301) (lf 3244301))) (node (node (lf 1335331) (lf 981902375571374166) (lf 1335331) (lf 1335331)) (node (lf 1144019871287656622) (lf 7896161321232462676012) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 123710025212065) (lf 8265123247394833252438) (lf 123710025212065) (lf 123710025212065)) (node (lf 3293511) (lf 6494019600652427411464) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548875) (lf 3391845) (lf 891787498379329544) (lf 548875)) (node (lf 11611185315) (lf 1035947767908483083) (lf 11611185315) (lf 11611185315)) (node (lf 141300197630113) (lf 8486511174787770613804) (lf 141300197630113) (lf 141300197630113)) (node (lf 57731139018789) (lf 1008926170412744794) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000834017453136398098442) (lf 1116976279800709144) (lf 8191075026037589147668) (lf 81000834017453136398098442)) (node (lf 26941055131661) (lf 7822230218754297856024) (lf 26941055131661) (lf 26941055131661)) (node (lf 565257) (lf 1116991671688314932) (lf 565257) (lf 565257)) (node (lf 17181819056) (lf 134699570298892) (lf 17181819056) (lf 17181819056))) (node (node (lf 99516071190675) (lf 963869282075574283) (lf 101165808025632) (lf 99516071190675)) (node (lf 3691421747) (lf 9372062965723380514840) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 981886980462428218) (lf 14295916691) (lf 14295916691)) (node (lf 2105589) (lf 1130507971215212582) (lf 2105589) (lf 2105589))) (node (node (lf 120409073868947) (lf 963875882702389312) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 139646433312796) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 8412697194487219961932) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522845) (lf 16442523728) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3252619) (lf 5682272791614206427148) (lf 1335443)) (node (lf 8412526040113556504708) (lf 1117015860944044043) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161633475) (lf 819754095341912116) (lf 14161633475) (lf 14161633475)) (node (lf 131407143526567) (lf 1035951066711900256) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 81605370723245044590002182) (lf 117653515763723) (lf 8781541973183208931348) (lf 81605370723245044590002182)) (node (lf 103915460010125) (lf 7084387477402337886232) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410416455883) (lf 8412634131997808754742) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023635) (lf 134700107366420) (lf 2023635) (lf 2023635))) (node (node (lf 47832447000599) (lf 837769590141796363) (lf 101166210482214) (lf 47832447000599)) (node (lf 169328347856916) (lf 864791188308672540) (lf 169328347856916) (lf 169328347856916)) (node (lf 1098999269653250196) (lf 7896125303430559924288) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 140204310388927) (lf 138000118448170) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2214846487) (lf 981896878281670732) (lf 2214846487) (lf 2214846487)) (node (lf 9224218816401005428890) (lf 8412535047308448284716) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1826911) (lf 1117004865827848268) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 5903624711100845686792) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3539327) (lf 6494019602851450667020) (lf 11074183301)) (node (lf 11208532105) (lf 1144040758518464614) (lf 11208532105) (lf 11208532105)) (node (lf 1026937276964839618) (lf 8412634130898297126964) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7449960547) (lf 1130485978969063432) (lf 7449960547) (lf 7449960547))) (node (node (lf 2214731785) (lf 810742494416699403) (lf 8781505945485701529622) (lf 2214731785)) (node (lf 7449600047) (lf 7896125281440327368728) (lf 7449600047) (lf 7449600047)) (node (lf 120960038027460) (lf 9371927874227233570870) (lf 120960038027460) (lf 120960038027460)) (node (lf 8121147479) (lf 1130491477735243802) (lf 8121147479) (lf 8121147479))) (node (node (lf 1677910037) (lf 1116992772475125814) (lf 8781541985277836836906) (lf 1677910037)) (node (lf 101717107957911) (lf 1116998268757737500) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 963875880487796800) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248821441) (lf 16443179088) (lf 17248821441) (lf 17248821441))) (node (node (lf 53330676293657) (lf 1008922874092453972) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691405495) (lf 864785693569187884) (lf 106115691405495) (lf 106115691405495)) (node (lf 140202699579599) (lf 1008922871877861460) (lf 140202699579599) (lf 140202699579599)) (node (lf 3506491) (lf 7305631303900850290696) (lf 3506491) (lf 3506491)))) (node (node (node (lf 684626317392527492) (lf 837753102903230488) (lf 8781325800401094754324) (lf 684626317392527492)) (node (lf 58827831877675) (lf 1116976278524887064) (lf 58827831877675) (lf 58827831877675)) (node (lf 1035945575865442438) (lf 8265123228703135580212) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 69826438324303) (lf 1130514566271811592) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1812127763) (lf 1035922479140667403) (lf 8191120065332397817882) (lf 1812127763)) (node (lf 11879702701) (lf 9150548914451132366872) (lf 11879702701) (lf 11879702701)) (node (lf 14966972619) (lf 918836585679126586) (lf 14966972619) (lf 14966972619)) (node (lf 16577781943) (lf 138001058627616) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715631349897) (lf 1035930175722176523) (lf 1071961172301447230) (lf 101715631349897)) (node (lf 12953526455) (lf 1117010363385823260) (lf 12953526455) (lf 12953526455)) (node (lf 8120868889) (lf 1116998268758081600) (lf 8120868889) (lf 8120868889)) (node (lf 3260687) (lf 1130525565414785092) (lf 3260687) (lf 3260687))) (node (node (lf 3422871587) (lf 1026938369496236043) (lf 3422871587) (lf 3422871587)) (node (lf 175926223028272) (lf 8486457131592242069548) (lf 175926223028272) (lf 175926223028272)) (node (lf 1153045214564941984) (lf 8412724221582542372950) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178833) (lf 828759097586614280) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391851) (lf 74773770665992) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 1117012562409111563) (lf 125905692565667) (lf 125905692565667)) (node (lf 9445602264933595480224) (lf 8486529189186280128556) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 134155788370116) (lf 1026940568922259546) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 112711552835717) (lf 94567328481308) (lf 6272640663966070390804) (lf 112711552835717)) (node (lf 3020251149) (lf 810731502924365848) (lf 3020251149) (lf 3020251149)) (node (lf 7047094281) (lf 8043618185729653817398) (lf 7047094281) (lf 7047094281)) (node (lf 974899) (lf 1130488178797658132) (lf 974899) (lf 974899))) (node (node (lf 117108257235077) (lf 1008905279020367883) (lf 8781505950983259668512) (lf 117108257235077)) (node (lf 12282405043) (lf 954857684640038940) (lf 12282405043) (lf 12282405043)) (node (lf 14698569923) (lf 8486511182484352008250) (lf 14698569923) (lf 14698569923)) (node (lf 2007229) (lf 1130514568285077542) (lf 2007229) (lf 2007229))) (node (node (lf 981886983751221386) (lf 1008911878976176192) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1414164371814563866) (lf 8043591158634331406380) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 9224371956933029675210) (lf 8412724216084984234060) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227941) (lf 1130534363252768862) (lf 3227941) (lf 3227941)))) (node (node (node (lf 872488965) (lf 3449251) (lf 7010456379322219577356) (lf 872488965)) (node (lf 10847144912193109417990) (lf 1035953265466703883) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6778560579) (lf 8412553066105004310580) (lf 6778560579) (lf 6778560579)) (node (lf 131407143297191) (lf 9372063005305799114848) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1695889) (lf 123151744991243) (lf 1071938082557263892) (lf 1695889)) (node (lf 846771849111306380) (lf 8412553050711841521688) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 981897982156300426) (lf 8265096208204882935862) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056371) (lf 1130491477466808342) (lf 2056371) (lf 2056371))) (node (node (lf 84023517546408279781031942) (lf 918834388870463542) (lf 7453376409769309945894) (lf 84023517546408279781031942)) (node (lf 99517816152213) (lf 1116992771199516700) (lf 99517816152213) (lf 99517816152213)) (node (lf 5839052823) (lf 918839884214009920) (lf 5839052823) (lf 5839052823)) (node (lf 9445881521099733975230) (lf 1130534359763107882) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 4228112411) (lf 1026932874555457612) (lf 4228112411) (lf 4228112411)) (node (lf 12685107373) (lf 7527109346167288709164) (lf 12685107373) (lf 12685107373)) (node (lf 69825364451415) (lf 8265105231896812109908) (lf 69825364451415) (lf 69825364451415)) (node (lf 3391797) (lf 6124994647185017716744) (lf 3391797) (lf 3391797)))) (node (node (node (lf 188423) (lf 125353386082315) (lf 8191120057635816423436) (lf 188423)) (node (lf 11879620745) (lf 139646433312779) (lf 11879620745) (lf 11879620745)) (node (lf 8412670172895966150788) (lf 9371864822732938641460) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181262891) (lf 1130493675550572552) (lf 7181262891) (lf 7181262891))) (node (node (lf 5436088337) (lf 837764098019508268) (lf 828750302701420570) (lf 5436088337)) (node (lf 16040468655) (lf 918817893981454360) (lf 16040468655) (lf 16040468655)) (node (lf 1695823) (lf 9150611981338590085174) (lf 1695823) (lf 1695823)) (node (lf 8523800631) (lf 1130500273828397082) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143619751945) (lf 864793392365174842) (lf 891817192172601406) (lf 18143619751945)) (node (lf 100617327796375) (lf 1026932871938015260) (lf 100617327796375) (lf 100617327796375)) (node (lf 5839167513) (lf 8486484164185122619456) (lf 5839167513) (lf 5839167513)) (node (lf 3252619) (lf 16845832296) (lf 3252619) (lf 3252619))) (node (node (lf 123705863905425) (lf 1026937272601968724) (lf 123705863905425) (lf 123705863905425)) (node (lf 140200686117047) (lf 7896125292435443646508) (lf 140200686117047) (lf 140200686117047)) (node (lf 1144037465621446862) (lf 1026937270387376212) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3408193) (lf 7305649318299359805448) (lf 3408193) (lf 3408193)))) (node (node (node (lf 352267) (lf 954846692946640920) (lf 6493947549655459119124) (lf 352267)) (node (lf 90068884478223274941366282) (lf 7084324427007554584600) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7047012421) (lf 9371927873127721943092) (lf 7047012421) (lf 7047012421)) (node (lf 17114718439) (lf 134699302060040) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 1116987273641295883) (lf 999900282681540634) (lf 14161191059)) (node (lf 1450159) (lf 981868288764755992) (lf 1450159) (lf 1450159)) (node (lf 16040845519) (lf 8412670162993851039802) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161192) (lf 1130525562998865952) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 828746454143238280) (lf 102261695397899) (lf 999906875724660804) (lf 828746454143238280)) (node (lf 16711622839) (lf 1117012562409111580) (lf 16711622839) (lf 16711622839)) (node (lf 991257) (lf 8043735291414593568844) (lf 991257) (lf 991257)) (node (lf 3211543) (lf 134703462613062) (lf 3211543) (lf 3211543))) (node (node (lf 15235063971) (lf 117654858416139) (lf 15235063971) (lf 15235063971)) (node (lf 106115691421881) (lf 8265105209906579554348) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859683) (lf 9371954913417183887446) (lf 1859683) (lf 1859683)) (node (lf 3539285) (lf 882806691161735176) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335429) (lf 3539307) (lf 828743704692031500) (lf 1335429)) (node (lf 15369347237) (lf 1144034161448697946) (lf 15369347237) (lf 15369347237)) (node (lf 5033746499) (lf 1035922479409578028) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 9371981937213971415130) (lf 1892455) (lf 1892455))) (node (node (lf 918828891648401546) (lf 100064886702108) (lf 7010555462912068419604) (lf 918828891648401546)) (node (lf 3020201997) (lf 7527091320773662916632) (lf 3020201997) (lf 3020201997)) (node (lf 50032947060803) (lf 9150422830154240180278) (lf 50032947060803) (lf 50032947060803)) (node (lf 1666396739890462770) (lf 1103478675661520916) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 954846693886673028) (lf 1035926879670681652) (lf 7010528450110397169700) (lf 954846693886673028)) (node (lf 12550856883) (lf 1116987273641295900) (lf 12550856883) (lf 12550856883)) (node (lf 5704818709) (lf 1026922976736215098) (lf 5704818709) (lf 5704818709)) (node (lf 69826438225983) (lf 1103512761730449446) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15944730714125) (lf 1035933476740448320) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399583387) (lf 810742498040643628) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956382669815962) (lf 9371954907919625748556) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260711) (lf 6051162634893771505672) (lf 3260711) (lf 3260711)))) (node (node (node (lf 2483200005) (lf 3219847) (lf 693631313797922828) (lf 2483200005)) (node (lf 12282355879) (lf 1117018059967332363) (lf 12282355879) (lf 12282355879)) (node (lf 55531042086981) (lf 7896071253637961613364) (lf 55531042086981) (lf 55531042086981)) (node (lf 1071983720075411622) (lf 1144039658134257764) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695879) (lf 126450682527755) (lf 828747003898052630) (lf 1695879)) (node (lf 3288719399) (lf 7822284261949826400280) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921925) (lf 9371900852629469298742) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224480056518695862450) (lf 138001058545686) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118209782145171) (lf 1008906381418037302) (lf 855785095679164458) (lf 118209782145171)) (node (lf 9002857885867424759956) (lf 981886979388424220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 8412670166292385923136) (lf 122609976533143) (lf 122609976533143)) (node (lf 2105599) (lf 138000521101360) (lf 2105599) (lf 2105599))) (node (node (lf 6375858207) (lf 1117004865827602443) (lf 6375858207) (lf 6375858207)) (node (lf 864795044787683500) (lf 9371783753541599313964) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 105785658223678075989245982) (lf 9371909876321398472788) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522869) (lf 7453160220494521352200) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1237127) (lf 83571943637016) (lf 7231979437793722482700) (lf 1237127)) (node (lf 101166882275492) (lf 774702701744455704) (lf 101166882275492) (lf 101166882275492)) (node (lf 98531217821735768159698950) (lf 954862084163272756) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 876645) (lf 1130496974085505032) (lf 876645) (lf 876645))) (node (node (lf 11879456909) (lf 918828891312324652) (lf 7453223280784909303834) (lf 11879456909)) (node (lf 12819226791) (lf 8412670144302153367576) (lf 12819226791) (lf 12819226791)) (node (lf 7449747535) (lf 9372062982216054931510) (lf 7449747535) (lf 7449747535)) (node (lf 17114800375) (lf 1130512368456482842) (lf 17114800375) (lf 17114800375))) (node (node (lf 88520954929301) (lf 954865384912748602) (lf 1071961177267748926) (lf 88520954929301)) (node (lf 9076653869361651925142) (lf 1008922871206674460) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 991319) (lf 8412724209487914467392) (lf 991319) (lf 991319)) (node (lf 3178761) (lf 1130525565012131902) (lf 3178761) (lf 3178761))) (node (node (lf 123156108083344) (lf 116557561544788) (lf 123156108083344) (lf 123156108083344)) (node (lf 140200551833775) (lf 8486421102795223040044) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510338081) (lf 9150621005030519259220) (lf 6510338081) (lf 6510338081)) (node (lf 3547567) (lf 7010510420318724866056) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1400971) (lf 1008889888743620632) (lf 8191048004439824875540) (lf 1400971)) (node (lf 102815948431523) (lf 8043555118842196099096) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436399625) (lf 9150593965840568942644) (lf 5436399625) (lf 5436399625)) (node (lf 17114718383) (lf 1130488178260787212) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161240211) (lf 819754091852234763) (lf 8191264180520473935898) (lf 14161240211)) (node (lf 1450157) (lf 1008889886529028120) (lf 1450157) (lf 1450157)) (node (lf 1728595) (lf 8043744288718243676218) (lf 1728595) (lf 1728595)) (node (lf 136905708437688) (lf 1103489671851704356) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 32437539397651) (lf 1144016568389681163) (lf 108858631127110) (lf 32437539397651)) (node (lf 12416622745) (lf 1117015860944044060) (lf 12416622745) (lf 12416622745)) (node (lf 1558297154224275482) (lf 9150539935839179931724) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326231) (lf 138001997692998) (lf 3326231) (lf 3326231))) (node (node (lf 12013887651) (lf 1117010364661170262) (lf 12013887651) (lf 12013887651)) (node (lf 141300197744825) (lf 9371909854331165917228) (lf 141300197744825) (lf 141300197744825)) (node (lf 15369789635) (lf 9371972927815693402198) (lf 15369789635) (lf 15369789635)) (node (lf 3473755) (lf 101164197412872) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 882780299124572168) (lf 286725)) (node (lf 55528894275589) (lf 1026940568519524363) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115288670369) (lf 9150566939844758159404) (lf 106115288670369) (lf 106115288670369)) (node (lf 1876069) (lf 9372062999808240975958) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 83569997447179) (lf 7305631310497920057364) (lf 42334217805837)) (node (lf 837765199679471754) (lf 9371720692151699734552) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7047094341) (lf 9371972909123995729972) (lf 7047094341) (lf 7047094341)) (node (lf 2097390) (lf 1103490769752735756) (lf 2097390) (lf 2097390))) (node (node (lf 46732801155093) (lf 864790093830291508) (lf 909828290536620064) (lf 46732801155093)) (node (lf 1450129) (lf 9371972893730832941080) (lf 1450129) (lf 1450129)) (node (lf 14430150867) (lf 8265123232001670463546) (lf 14430150867) (lf 14430150867)) (node (lf 2105595) (lf 1130525563267301412) (lf 2105595) (lf 2105595))) (node (node (lf 85231410240267290920763402) (lf 954868679756480523) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 136902151184537) (lf 1144039658134208540) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610379350171) (lf 9150548943038434689100) (lf 122610379350171) (lf 122610379350171)) (node (lf 3440925) (lf 138002266128458) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1204363) (lf 3391859) (lf 666609716033650700) (lf 1204363)) (node (lf 125906229502117) (lf 123154362876000) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624729795) (lf 8043600170231632674868) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798918) (lf 1026943867457142880) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 385035) (lf 116557292929052) (lf 882786896194338836) (lf 385035)) (node (lf 95119232770189) (lf 819738702179123224) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291179273090748661770) (lf 7896125297933001785398) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007219) (lf 134700107169812) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 1116991672963498036) (lf 7305676356389798494246) (lf 1237015)) (node (lf 6863008549520194945170) (lf 98963160465436) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098999269653364884) (lf 1116994970223198266) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 141304358887647) (lf 1103490771766001706) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1279038238836817932) (lf 1144019866924613643) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 9224227824150620029098) (lf 7527091331768779194412) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305037) (lf 1035940071595622476) (lf 15101305037) (lf 15101305037)) (node (lf 3260715) (lf 7010393326728413020168) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000375941) (lf 3441023) (lf 7453205258689818394636) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 1117019159478976523) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 117111747289221) (lf 7896125296833490157620) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047274597) (lf 1144050653250650218) (lf 7047274597) (lf 7047274597))) (node (node (lf 2214731789) (lf 136348770959388) (lf 999900282413105174) (lf 2214731789)) (node (lf 7449468971) (lf 9150449835259330035736) (lf 7449468971) (lf 7449468971)) (node (lf 121509793849541) (lf 8412697182392592056374) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023543) (lf 1130525562327777302) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 100064618692662) (lf 855777394668585002) (lf 1253401)) (node (lf 34638307581975) (lf 1144016568389681180) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568553951382) (lf 8265105220901695832128) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17249018049) (lf 134703463465030) (lf 17249018049) (lf 17249018049))) (node (node (lf 35736342732817) (lf 1008922871206674439) (lf 35736342732817) (lf 35736342732817)) (node (lf 69823216705591) (lf 8265006130714777223212) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202833862871) (lf 9371927890719907987540) (lf 140202833862871) (lf 140202833862871)) (node (lf 3391803) (lf 7010456377123196321800) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9731907717) (lf 810731504870522904) (lf 6272568606372032331796) (lf 9731907717)) (node (lf 1400875) (lf 1026904284635299864) (lf 1400875) (lf 1400875)) (node (lf 963883583311200390) (lf 963869283418030132) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 630829) (lf 1103490769484300296) (lf 630829) (lf 630829))) (node (node (lf 1204243) (lf 1008900883859898412) (lf 828755800259641370) (lf 1204243)) (node (lf 11215908654132681342992) (lf 8265105198911463276568) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449731143) (lf 7896125300132025040954) (lf 7449731143) (lf 7449731143)) (node (lf 17114783959) (lf 137999044902938) (lf 17114783959) (lf 17114783959))) (node (node (lf 88520954912905) (lf 1008908577555300363) (lf 111063023288394) (lf 88520954912905)) (node (lf 12416639157) (lf 981902372551442460) (lf 12416639157) (lf 12416639157)) (node (lf 6510256153) (lf 9371972915721065496640) (lf 6510256153) (lf 6510256153)) (node (lf 3162383) (lf 1130512371275055172) (lf 3162383) (lf 3162383))) (node (node (lf 2617548835) (lf 981902375839809622) (lf 2617548835) (lf 2617548835)) (node (lf 1144019321196298414) (lf 8043735273822407524396) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 141302345490593) (lf 8486484176279750525014) (lf 141302345490593) (lf 141302345490593)) (node (lf 3342663) (lf 828755799051681800) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 286739) (lf 3359079) (lf 8191246156226359771144) (lf 286739)) (node (lf 12148056227) (lf 1035947770391609434) (lf 12148056227) (lf 12148056227)) (node (lf 7121298999747529801888) (lf 1008900881645305900) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 6778560549) (lf 9150593986731289870426) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743109) (lf 1143997876691730443) (lf 720657311219318804) (lf 95117487743109)) (node (lf 3288703019) (lf 7896017195049270280216) (lf 3288703019) (lf 3288703019)) (node (lf 7046995977) (lf 1144013269855191092) (lf 7046995977) (lf 7046995977)) (node (lf 2097328) (lf 137998105182220) (lf 2097328) (lf 2097328))) (node (node (lf 117108257235091) (lf 963869285632622644) (lf 7305766425083811184672) (lf 117108257235091)) (node (lf 3959857203) (lf 810742494416699420) (lf 3959857203) (lf 3959857203)) (node (lf 14698602707) (lf 9150566947541339553850) (lf 14698602707) (lf 14698602707)) (node (lf 2105565) (lf 1130511269750145062) (lf 2105565) (lf 2105565))) (node (node (lf 102264984453258) (lf 981890277923356683) (lf 102264984453258) (lf 102264984453258)) (node (lf 34638576050203) (lf 7084360466799689891884) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245066907) (lf 981896876067078220) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244321) (lf 16845176912) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597587) (lf 3375481) (lf 5903651734897633214476) (lf 1597587)) (node (lf 1368103) (lf 1117015862219309152) (lf 1368103) (lf 1368103)) (node (lf 15235375299) (lf 7896044232040197341236) (lf 15235375299) (lf 15235375299)) (node (lf 127008828350631) (lf 9150621011627589025888) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187979) (lf 119852807454731) (lf 909808493958610964) (lf 1187979)) (node (lf 846773498580123812) (lf 7822257240352062128152) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 120410282221763) (lf 918834386655871030) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023603) (lf 137998642249748) (lf 2023603) (lf 2023603))) (node (node (lf 84022336846697872777953286) (lf 837769595577647158) (lf 101166210678822) (lf 84022336846697872777953286)) (node (lf 1387137825643986964) (lf 981884780365135900) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1761367) (lf 8043699256020504772672) (lf 1761367) (lf 1761367)) (node (lf 140203773386943) (lf 1130525563669954602) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4228128799) (lf 1008918473160097803) (lf 4228128799) (lf 4228128799)) (node (lf 9224227823600260169882) (lf 819749697295401004) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332690034775) (lf 1144026463994724428) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244337) (lf 6124985639985762959368) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13221666949) (lf 116557292929035) (lf 828755799320117260) (lf 13221666949)) (node (lf 12416589991) (lf 136347495776267) (lf 12416589991) (lf 12416589991)) (node (lf 954875284410613892) (lf 8486421107193269551156) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449960523) (lf 1130488177992351752) (lf 7449960523) (lf 7449960523))) (node (node (lf 3288473609) (lf 810742500255236140) (lf 6051252716781923729434) (lf 3288473609)) (node (lf 11879702699) (lf 8043699234030272217112) (lf 11879702699) (lf 11879702699)) (node (lf 120960038027404) (lf 8412724203990356328502) (lf 120960038027404) (lf 120960038027404)) (node (lf 8121147447) (lf 1130493676758532122) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619768329) (lf 1144014369366392843) (lf 909820590197129258) (lf 18143619768329)) (node (lf 105015777091751) (lf 1144019866924613660) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510272597) (lf 9150548936441364922432) (lf 6510272597) (lf 6510272597)) (node (lf 3187075) (lf 16845832272) (lf 3187075) (lf 3187075))) (node (node (lf 87045020344130017658339344) (lf 1026937269984591879) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115691405487) (lf 9150449846254446313516) (lf 106115691405487) (lf 106115691405487)) (node (lf 1008928926708973774) (lf 9150593983432754987092) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3522875) (lf 6125057697579801018376) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1138699) (lf 864774695634010123) (lf 5903651739295679725588) (lf 1138699)) (node (lf 58827831894059) (lf 6641602569237720039448) (lf 58827831894059) (lf 58827831894059)) (node (lf 8486466157489704943750) (lf 8412697181293080428596) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826438324271) (lf 134699301863432) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10134659219) (lf 1035922481624170540) (lf 765696606027989018) (lf 10134659219)) (node (lf 106114751783085) (lf 9371909843336049639448) (lf 106114751783085) (lf 106114751783085)) (node (lf 16040714443) (lf 7896161328929044070458) (lf 16040714443) (lf 16040714443)) (node (lf 16577650871) (lf 1130507970812559392) (lf 16577650871) (lf 16577650871))) (node (node (lf 6789122479188201341064) (lf 1035930178205564986) (lf 8781650082664010203198) (lf 6789122479188201341064)) (node (lf 106115288719513) (lf 1008926169741606940) (lf 106115288719513) (lf 106115288719513)) (node (lf 991329) (lf 1144019866924957760) (lf 991329) (lf 991329)) (node (lf 3293455) (lf 134703328591940) (lf 3293455) (lf 3293455))) (node (node (lf 11208532131) (lf 1026938372113596502) (lf 11208532131) (lf 11208532131)) (node (lf 175926223028256) (lf 954857686116761644) (lf 175926223028256) (lf 175926223028256)) (node (lf 1153045214564941984) (lf 8486511197877514797142) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391829) (lf 7010555456314998652936) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1106053) (lf 3441003) (lf 5534689831825006821388) (lf 1106053)) (node (lf 125906229436579) (lf 1117012563684425818) (lf 125906229436579) (lf 125906229436579)) (node (lf 9445602264933327044768) (lf 1026915280154820652) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 134155788370084) (lf 9150612001129799385178) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 774698310208405636) (lf 98965106622492) (lf 6494019607249497178132) (lf 774698310208405636)) (node (lf 26941055082509) (lf 9150395792063801491480) (lf 26941055082509) (lf 26941055082509)) (node (lf 860169) (lf 8264979114614571089974) (lf 860169) (lf 860169)) (node (lf 811091) (lf 1103469879568367636) (lf 811091) (lf 811091))) (node (node (lf 117110136316053) (lf 1008905281906409524) (lf 882793493264105504) (lf 117110136316053)) (node (lf 12550840499) (lf 1008900880973791260) (lf 12550840499) (lf 12550840499)) (node (lf 14698569875) (lf 1008908578226700346) (lf 14698569875) (lf 14698569875)) (node (lf 1810621) (lf 137999850012710) (lf 1810621) (lf 1810621))) (node (node (lf 981886983751221386) (lf 1026926274868150283) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1414162721943142426) (lf 8264952087519248678956) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9224371956933029675162) (lf 8486511192379956658252) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3162407) (lf 134706147213416) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1409359877) (lf 3473785) (lf 7231817308207136849932) (lf 1409359877)) (node (lf 88859811120685952352403462) (lf 125351439925259) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5704884293) (lf 837768493851426868) (lf 5704884293) (lf 5704884293)) (node (lf 135805189808295) (lf 9150621013826612281444) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433739) (lf 123154631229468) (lf 8781650059574266019860) (lf 1433739)) (node (lf 846773498580074636) (lf 837753100688637976) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 981896882577490058) (lf 8412670160794827784246) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859795) (lf 1130494776001740822) (lf 1859795) (lf 1859795))) (node (node (lf 100615582834835) (lf 954863185889493046) (lf 909818391173873702) (lf 100615582834835)) (node (lf 101716973625493) (lf 1144014369366392860) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232641372183) (lf 9150503900445091135552) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445881521099197104318) (lf 1130507971886301232) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 6375596059) (lf 1035940071326973963) (lf 6375596059) (lf 6375596059)) (node (lf 12953559221) (lf 8043618180232095678508) (lf 12953559221) (lf 12953559221)) (node (lf 69825364451407) (lf 8412679184486756958292) (lf 69825364451407) (lf 69825364451407)) (node (lf 3424565) (lf 828744803935240200) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319495) (lf 126452897726475) (lf 7010555458514021908492) (lf 319495)) (node (lf 12416491657) (lf 139647305891946) (lf 12416491657) (lf 12416491657)) (node (lf 1026937276964839556) (lf 7896161325630509187124) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 61030076604459) (lf 1103473177297993736) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436219409) (lf 864785690750451723) (lf 7010483408616565243930) (lf 5436219409)) (node (lf 11745452199) (lf 9150503878454858579992) (lf 11745452199) (lf 11745452199)) (node (lf 5436465227) (lf 9371972910223507357750) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 138001058578458) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214797333) (lf 918836583665713163) (lf 909831590682116158) (lf 2214797333)) (node (lf 105015642742935) (lf 112157300195356) (lf 105015642742935) (lf 105015642742935)) (node (lf 794711) (lf 981890278997311552) (lf 794711) (lf 794711)) (node (lf 3318163) (lf 1130512370872401982) (lf 3318163) (lf 3318163))) (node (node (lf 123708011454617) (lf 1035944469373550603) (lf 123708011454617) (lf 123708011454617)) (node (lf 105015911309487) (lf 8043699245025388494892) (lf 105015911309487) (lf 105015911309487)) (node (lf 1144036915530088654) (lf 9150611997831264501844) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3440961) (lf 6272640657369000624136) (lf 3440961) (lf 3440961)))) (node (node (node (lf 614411) (lf 954846693215076376) (lf 828747003763834900) (lf 614411)) (node (lf 90068884532267570048622602) (lf 7527046284777389129752) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 4765294601) (lf 8412724202890844700724) (lf 4765294601) (lf 4765294601)) (node (lf 16040911055) (lf 137997836943368) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403111059) (lf 1116987274916986924) (lf 101165405372442) (lf 10403111059)) (node (lf 12953460911) (lf 9150566928849641881624) (lf 12953460911) (lf 12953460911)) (node (lf 6510223437) (lf 954865382698156090) (lf 6510223437) (lf 6510223437)) (node (lf 140754200477940) (lf 137999447556128) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 828750302635278472) (lf 102263910383674) (lf 107759119499332) (lf 828750302635278472)) (node (lf 136901614297241) (lf 1026943867054456860) (lf 136901614297241) (lf 136901614297241)) (node (lf 1794139) (lf 8265096220299510841420) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 138001997496390) (lf 3227927) (lf 3227927))) (node (node (lf 11476983971) (lf 117657073172566) (lf 11476983971) (lf 11476983971)) (node (lf 106115691421873) (lf 8412679162496524402732) (lf 106115691421873) (lf 106115691421873)) (node (lf 6913040483) (lf 8486529212276024311894) (lf 6913040483) (lf 6913040483)) (node (lf 3359067) (lf 891813890416492552) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1597573) (lf 3285391) (lf 7010429357724455305228) (lf 1597573)) (node (lf 12148056197) (lf 1026943869403299936) (lf 12148056197) (lf 12148056197)) (node (lf 13356277955) (lf 9150620983040286703660) (lf 13356277955) (lf 13356277955)) (node (lf 61029942616135) (lf 1117012562409242714) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 918828891447050372) (lf 102258473926667) (lf 855785094202769428) (lf 918828891447050372)) (node (lf 97318390292645) (lf 7822239225953552613400) (lf 97318390292645) (lf 97318390292645)) (node (lf 58829979623499) (lf 8043645207327418089526) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023669) (lf 134702523645972) (lf 2023669) (lf 2023669))) (node (node (lf 954862087250813074) (lf 98965107064884) (lf 7010555471708161441828) (lf 954862087250813074)) (node (lf 12282388643) (lf 954862082686615580) (lf 12282388643) (lf 12282388643)) (node (lf 1531270608053633044) (lf 9150611983537613340730) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884563640414) (lf 1130534359494672422) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 18143888187405) (lf 105560230330379) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911276715) (lf 9150395803058917769260) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101305051) (lf 8486529206778466173004) (lf 15101305051) (lf 15101305051)) (node (lf 3309863) (lf 6124949611188743929864) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9463472261) (lf 3416479) (lf 6272613637970259607564) (lf 9463472261)) (node (lf 15503581351) (lf 1117018061242564708) (lf 15503581351) (lf 15503581351)) (node (lf 117111747289283) (lf 8043645206227906461748) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108012517094375590) (lf 9372063007504822370404) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695919) (lf 126453166161948) (lf 7010456384819777716246) (lf 1695919)) (node (lf 4228259887) (lf 7896071238244798824472) (lf 4228259887) (lf 4228259887)) (node (lf 5436448843) (lf 8043744286519220420662) (lf 5436448843) (lf 5436448843)) (node (lf 2040053) (lf 1130507970141470742) (lf 2040053) (lf 2040053))) (node (node (lf 819738705199775878) (lf 1026920777309929483) (lf 891813892698193962) (lf 819738705199775878)) (node (lf 9002839869819446395028) (lf 1008908577555300380) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068439) (lf 954868681233039424) (lf 135804653068439) (lf 135804653068439)) (node (lf 17249067233) (lf 1130525564072607792) (lf 17249067233) (lf 17249067233))) (node (node (lf 1318945) (lf 1117004867103031372) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 7527136367765052981292) (lf 1564735) (lf 1564735)) (node (lf 123710025195735) (lf 8265123246295321624660) (lf 123710025195735) (lf 123710025195735)) (node (lf 3359031) (lf 5903651732698609958920) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1368199) (lf 83564762955787) (lf 855760901994168332) (lf 1368199)) (node (lf 96768164659336) (lf 864774695634042904) (lf 96768164659336) (lf 96768164659336)) (node (lf 118211393151171) (lf 9150539922645040398388) (lf 118211393151171) (lf 118211393151171)) (node (lf 876621) (lf 134702523547656) (lf 876621) (lf 876621))) (node (node (lf 10805715081) (lf 954857688331354156) (lf 6272640667264605274138) (lf 10805715081)) (node (lf 16040452263) (lf 954846691000483864) (lf 16040452263) (lf 16040452263)) (node (lf 5302214727) (lf 8043645209526441345082) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 1130514567479771162) (lf 16712130791) (lf 16712130791))) (node (node (lf 84122774184073) (lf 963872584167505978) (lf 891820490707484740) (lf 84122774184073)) (node (lf 9076626847213796245654) (lf 1026937269984591900) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 712729) (lf 1008911876761583680) (lf 712729) (lf 712729)) (node (lf 3293449) (lf 134702925938750) (lf 3293449) (lf 3293449))) (node (node (lf 123158188531864) (lf 1117009263874179083) (lf 123158188531864) (lf 123158188531864)) (node (lf 864796144299327662) (lf 918828889097732140) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332689952801) (lf 1117009263874359380) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211591) (lf 7305658325498614562824) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1663115) (lf 1026904284635267083) (lf 8781343814799604269076) (lf 1663115)) (node (lf 6862972516324592599178) (lf 8264916047727113371672) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 860231) (lf 9371954894725486215220) (lf 860231) (lf 860231)) (node (lf 140203773452495) (lf 1130493675819008012) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7748434236364146507923) (lf 819754097556504628) (lf 828752502127362080) (lf 7748434236364146507923)) (node (lf 106114751766673) (lf 9150593950447406153752) (lf 106114751766673) (lf 106114751766673)) (node (lf 5839167571) (lf 8265105217603160948794) (lf 5839167571) (lf 5839167571)) (node (lf 140754200461496) (lf 1103490771363348516) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 50029725442067) (lf 1144016569262653498) (lf 1071965570348154950) (lf 50029725442067)) (node (lf 16711622837) (lf 1144037459110920220) (lf 16711622837) (lf 16711622837)) (node (lf 1558297154224209946) (lf 8043744298613848326220) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3195163) (lf 1103512763877933126) (lf 3195163) (lf 3195163))) (node (node (lf 15235113123) (lf 1144031961552699403) (lf 15235113123) (lf 15235113123)) (node (lf 106115691323553) (lf 8265123224305089069100) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789603) (lf 1035945569153761366) (lf 15369789603) (lf 15369789603)) (node (lf 3490139) (lf 7305766411889671651336) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 155659) (lf 3490145) (lf 882780300735184904) (lf 155659)) (node (lf 10773132750418740527108) (lf 1026940571136852058) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 141300197695665) (lf 9371927868729675431980) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778806309) (lf 8412724223781565628506) (lf 6778806309) (lf 6778806309))) (node (node (lf 80999653353768227677749252) (lf 83572212711448) (lf 7453205263087864905748) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 7084360455804573614104) (lf 1417261) (lf 1417261)) (node (lf 5436383241) (lf 1035926877456089140) (lf 5436383241) (lf 5436383241)) (node (lf 17181819056) (lf 1130512367516958732) (lf 17181819056) (lf 17181819056))) (node (node (lf 29139004465157) (lf 954862086109429812) (lf 101165807829024) (lf 29139004465157)) (node (lf 12953460881) (lf 1116976278525526040) (lf 12953460881) (lf 12953460881)) (node (lf 14698586323) (lf 8412697184591615311930) (lf 14698586323) (lf 14698586323)) (node (lf 2056413) (lf 134701181108260) (lf 2056413) (lf 2056413))) (node (node (lf 85232590831888008332066826) (lf 954868683447631936) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622809) (lf 126450951569436) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439179) (lf 9371909871923351961676) (lf 121510733439179) (lf 121510733439179)) (node (lf 3473693) (lf 1130534361910591562) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335435) (lf 3424627) (lf 666609717644263436) (lf 1335435)) (node (lf 125905692565637) (lf 123152416636939) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161600707) (lf 8264961099116549947444) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798886) (lf 9150612004428334268512) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 647179) (lf 116553869918219) (lf 8191237155624174780436) (lf 647179)) (node (lf 103915460059277) (lf 9150404799263056248856) (lf 103915460059277) (lf 103915460059277)) (node (lf 99740291233317385788735498) (lf 8043699250522946633782) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056439) (lf 137998642053140) (lf 2056439) (lf 2056439))) (node (node (lf 30238247673875) (lf 1144013269854748683) (lf 8781415882289246978086) (lf 30238247673875)) (node (lf 1482805) (lf 1116991671687872540) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 1144016568390074426) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 141304358887615) (lf 1130512369530224682) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1279039888305586188) (lf 1144019867797536832) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 9224227824150620029082) (lf 7822239236948668891180) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14832804045) (lf 9150621000632472748108) (lf 14832804045) (lf 14832804045)) (node (lf 3309867) (lf 7305541231908302716936) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11074117765) (lf 3473791) (lf 828752500785184780) (lf 11074117765)) (node (lf 11879637157) (lf 1117019160754192486) (lf 11879637157) (lf 11879637157)) (node (lf 125907840311429) (lf 8043699249423435006004) (lf 125907840311429) (lf 125907840311429)) (node (lf 8121032807) (lf 1103458883646619656) (lf 8121032807) (lf 8121032807))) (node (node (lf 3288473613) (lf 139646432673803) (lf 101165136936982) (lf 3288473613)) (node (lf 4228243495) (lf 9371810764144247308312) (lf 4228243495) (lf 4228243495)) (node (lf 112713566560397) (lf 981884781439172662) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523817079) (lf 134700241584150) (lf 8523817079) (lf 8523817079))) (node (node (lf 18143619768341) (lf 100064887128118) (lf 8781505956480817807402) (lf 18143619768341)) (node (lf 11437512784544503578662) (lf 1026926274868150300) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108003719927611542) (lf 8412679173491640680512) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105569) (lf 138001998348358) (lf 2105569) (lf 2105569))) (node (node (lf 53328528777233) (lf 1008922873824018516) (lf 53328528777233) (lf 53328528777233)) (node (lf 69823216705583) (lf 8412580083304722071596) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862863) (lf 8412724220483030745172) (lf 140202833862863) (lf 140202833862863)) (node (lf 3440955) (lf 7305604282303086018568) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10268778629) (lf 810731505138958360) (lf 828744804740546580) (lf 10268778629)) (node (lf 32438747504683) (lf 1035911484024258584) (lf 32438747504683) (lf 32438747504683)) (node (lf 1035941177349128326) (lf 9150548929844295155764) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1957999) (lf 1130512367248523272) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 1026915279751708683) (lf 7010528444612839030810) (lf 1543675923)) (node (lf 1369121227842879504) (lf 8412679151501408124952) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 7449862223) (lf 8043699252721969889338) (lf 7449862223) (lf 7449862223)) (node (lf 17114783927) (lf 1130534358689366042) (lf 17114783927) (lf 17114783927))) (node (node (lf 101715631349909) (lf 1008908580441292858) (lf 12348883024) (lf 101715631349909)) (node (lf 101717107974297) (lf 1026938369496236060) (lf 101717107974297) (lf 101717107974297)) (node (lf 991317) (lf 1035933474525855808) (lf 991317) (lf 991317)) (node (lf 3211535) (lf 134703328395332) (lf 3211535) (lf 3211535))) (node (node (lf 2885984291) (lf 1008923970718318603) (lf 2885984291) (lf 2885984291)) (node (lf 1581121) (lf 8265096202707324796972) (lf 1581121) (lf 1581121)) (node (lf 140752589668572) (lf 9150566962934502342742) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195211) (lf 7010528434717234380808) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 548883) (lf 3457383) (lf 891787499989942280) (lf 548883)) (node (lf 15369281699) (lf 119853881704459) (lf 15369281699) (lf 15369281699)) (node (lf 9445602264933595545776) (lf 9150593961442522431532) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13134550210374361710628) (lf 9371954915616207143002) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 112709673787525) (lf 1143997877564981272) (lf 8781370836397368541204) (lf 112709673787525)) (node (lf 24741897609229) (lf 8264952076524132401176) (lf 24741897609229) (lf 24741897609229)) (node (lf 860241) (lf 9372062981116543303732) (lf 860241) (lf 860241)) (node (lf 974947) (lf 1130525561656688652) (lf 974947) (lf 974947))) (node (node (lf 117110136283283) (lf 981883680853491723) (lf 7453340377673756033056) (lf 117110136283283)) (node (lf 3557187619) (lf 864785690750451740) (lf 3557187619) (lf 3557187619)) (node (lf 14430134467) (lf 9371927876426256826426) (lf 14430134467) (lf 14430134467)) (node (lf 2105533) (lf 1103490771497566246) (lf 2105533) (lf 2105533))) (node (node (lf 119857170497674) (lf 981890281211904064) (lf 119857170497674) (lf 119857170497674)) (node (lf 1414164371814629418) (lf 7527082324569524437036) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 122610245001371) (lf 9150566957436944203852) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178789) (lf 138004682096720) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597603) (lf 3408249) (lf 6272586616372495335436) (lf 1597603)) (node (lf 10846928735012479320070) (lf 1144037459110920203) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8338874188302428700867) (lf 8043618184630142189620) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805726941383) (lf 1117015860944126048) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187975) (lf 119856096296988) (lf 8191264177221939052564) (lf 1187975)) (node (lf 792728653582860428) (lf 8043618169236979400728) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8043708269824413548682) (lf 9150503894947532996662) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2056419) (lf 1103512760522489876) (lf 2056419) (lf 2056419))) (node (node (lf 84023517438318590189256710) (lf 864791188308672523) (lf 7305766428382346068006) (lf 84023517438318590189256710)) (node (lf 169328347742228) (lf 1008906378532012060) (lf 169328347742228) (lf 169328347742228)) (node (lf 6376054855) (lf 8412634137495366893632) (lf 6376054855) (lf 6376054855)) (node (lf 9445881521099734106334) (lf 134701583761450) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6375612447) (lf 1008918476045942860) (lf 6375612447) (lf 6375612447)) (node (lf 12953559227) (lf 9371765739143089799212) (lf 12953559227) (lf 12953559227)) (node (lf 69825498701915) (lf 9372062994310682837068) (lf 69825498701915) (lf 69825498701915)) (node (lf 3309873) (lf 828743704423596040) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221798021) (lf 117656804573195) (lf 7010528436916257636364) (lf 13221798021)) (node (lf 11879637129) (lf 136348770959466) (lf 11879637129) (lf 11879637129)) (node (lf 1026932878448541828) (lf 918833287144243252) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449960491) (lf 1130491476527284232) (lf 7449960491) (lf 7449960491))) (node (node (lf 5435957257) (lf 819749693805658123) (lf 6272613645666841002010) (lf 5435957257)) (node (lf 11879702695) (lf 8412634115505134338072) (lf 11879702695) (lf 11879702695)) (node (lf 990904631520952460) (lf 1008906379203444790) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8523800679) (lf 1130494776270176282) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797335) (lf 1144014370239397942) (lf 891813893100847152) (lf 2214797335)) (node (lf 105015777091735) (lf 963882476215304220) (lf 105015777091735) (lf 105015777091735)) (node (lf 712789) (lf 8265123235300205346880) (lf 712789) (lf 712789)) (node (lf 3195139) (lf 138003608961118) (lf 3195139) (lf 3195139))) (node (node (lf 87046201075363972919787536) (lf 1026937272333533268) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 140200686117051) (lf 9371810775139363586092) (lf 140200686117051) (lf 140200686117051)) (node (lf 1144037465621479638) (lf 9371954912317672259668) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3350935) (lf 6272631650169745866760) (lf 3350935) (lf 3350935)))) (node (node (node (lf 106507) (lf 864774700667502616) (lf 6051225691885624573972) (lf 106507)) (node (lf 58827831861283) (lf 6715389545532692463640) (lf 58827831861283) (lf 58827831861283)) (node (lf 5436399685) (lf 981883681927544884) (lf 5436399685) (lf 5436399685)) (node (lf 69826438291535) (lf 137997836746760) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10403094675) (lf 94565113888779) (lf 828759098794573850) (lf 10403094675)) (node (lf 11879702701) (lf 8265123213309972791320) (lf 11879702701) (lf 11879702701)) (node (lf 14966972615) (lf 8043735281518988918842) (lf 14966972615) (lf 14966972615)) (node (lf 2039929) (lf 1130514567882424352) (lf 2039929) (lf 2039929))) (node (node (lf 720660063086346376) (lf 102261695397895) (lf 891820483728162884) (lf 720660063086346376)) (node (lf 136902151184567) (lf 1026940568519524380) (lf 136902151184567) (lf 136902151184567)) (node (lf 794649) (lf 9372062987713613070400) (lf 794649) (lf 794649)) (node (lf 3326223) (lf 1130534361507938372) (lf 3326223) (lf 3326223))) (node (node (lf 11476967587) (lf 1035945568885194763) (lf 11476967587) (lf 11476967587)) (node (lf 1441187619047604256) (lf 9150539918246993887276) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 140752589668512) (lf 1008923971389489238) (lf 140752589668512) (lf 140752589668512)) (node (lf 3424597) (lf 7305703361494888349704) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138821) (lf 3457387) (lf 5682263784414951669772) (lf 1138821)) (node (lf 12148121765) (lf 1144034161180262490) (lf 12148121765) (lf 12148121765)) (node (lf 9445602263833815416992) (lf 9150611975841031946284) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1099004218327990436) (lf 9371972930014716657754) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 918813498284261508) (lf 98959536390155) (lf 7010528441314304147476) (lf 918813498284261508)) (node (lf 3288703013) (lf 6863008534118911098904) (lf 3288703013) (lf 3288703013)) (node (lf 1663051) (lf 8412553067204515938358) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 1103473178103300116) (lf 811059) (lf 811059))) (node (node (lf 117110136283269) (lf 1026919677798285323) (lf 8191237162221244547104) (lf 117110136283269)) (node (lf 12148170915) (lf 1026915279751708700) (lf 12148170915) (lf 12148170915)) (node (lf 1744981) (lf 9150593969139103825978) (lf 1744981) (lf 1744981)) (node (lf 1153058959936684220) (lf 1130525563401519142) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 18143888236565) (lf 1026926277485690944) (lf 18143888236565) (lf 18143888236565)) (node (lf 105016045559987) (lf 8412526040109193527340) (lf 105016045559987) (lf 105016045559987)) (node (lf 9224371956933029609626) (lf 1008918473831350348) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211559) (lf 5682227753418909384712) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483101701) (lf 3539321) (lf 7305604284502109274124) (lf 2483101701)) (node (lf 12282290339) (lf 125353654567012) (lf 12282290339) (lf 12282290339)) (node (lf 6778626117) (lf 9150422829054728552500) (lf 6778626117) (lf 6778626117)) (node (lf 1108016365720846534) (lf 9371981942711529554020) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695883) (lf 125351036682251) (lf 5903651740395191353366) (lf 1695883)) (node (lf 1433647) (lf 9150422813661565763608) (lf 1433647) (lf 1433647)) (node (lf 981897982089117834) (lf 954863183674900534) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859763) (lf 1130496975025029142) (lf 1859763) (lf 1859763))) (node (node (lf 118207768879251) (lf 981884783653765174) (lf 8781559997477323096102) (lf 118207768879251)) (node (lf 103915996881045) (lf 864793387331960860) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 7896161332227578953792) (lf 118211661586583) (lf 118211661586583)) (node (lf 9408965512754617893054) (lf 1130512369932877872) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 4228112407) (lf 112157300195339) (lf 4228112407) (lf 4228112407)) (node (lf 12953559213) (lf 8412553061706957799468) (lf 12953559213) (lf 12953559213)) (node (lf 105784551419033653416149022) (lf 963886875604074580) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3473717) (lf 7010438362724686807048) (lf 3473717) (lf 3473717)))) (node (node (node (lf 581639) (lf 9060565003) (lf 855785093665898508) (lf 581639)) (node (lf 12416589961) (lf 1144050653250650123) (lf 12416589961) (lf 12416589961)) (node (lf 1630279) (lf 8265096207105371308084) (lf 1630279) (lf 1630279)) (node (lf 58830516477995) (lf 1130494775062216712) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 9731940489) (lf 864785695783780396) (lf 7305631313796454940698) (lf 9731940489)) (node (lf 12819226795) (lf 7896161310237346398232) (lf 12819226795) (lf 12819226795)) (node (lf 5436465223) (lf 1116992771199942710) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 1130507970409906202) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677893641) (lf 918836587893719098) (lf 999903583229689918) (lf 1677893641)) (node (lf 7010591510958326464662) (lf 1117004865827602460) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120967255) (lf 9150566950839874437184) (lf 8120967255) (lf 8120967255)) (node (lf 3449251) (lf 1130514569895690302) (lf 3449251) (lf 3449251))) (node (node (lf 123708011454609) (lf 116557293109332) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200551866551) (lf 8265060173910305767468) (lf 140200551866551) (lf 140200551866551)) (node (lf 1843297) (lf 9371972926716181774420) (lf 1843297) (lf 1843297)) (node (lf 3506497) (lf 6494001586253917896712) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1155211) (lf 981868290979348504) (lf 7010456383720266088468) (lf 1155211)) (node (lf 90068884532267569981440010) (lf 7822194189957278826520) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 663623) (lf 8486511179185817124916) (lf 663623) (lf 663623)) (node (lf 16040911023) (lf 1103512759717183496) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 1144008871808172043) (lf 7305766421785276301338) (lf 12013723795)) (node (lf 12953460909) (lf 9371927857734559154200) (lf 12953460909) (lf 12953460909)) (node (lf 6510223377) (lf 9150539925943575281722) (lf 6510223377) (lf 6510223377)) (node (lf 1153058410315284664) (lf 134702523777060) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 828750302635262088) (lf 1116994970222805003) (lf 909835983359918150) (lf 828750302635262088)) (node (lf 12953526453) (lf 1035951066443415580) (lf 12953526453) (lf 12953526453)) (node (lf 52232909840411) (lf 8412670172889455689804) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 1130525565549002822) (lf 3277079) (lf 3277079))) (node (node (lf 12013854883) (lf 1117010364392734806) (lf 12013854883) (lf 12013854883)) (node (lf 106115691389105) (lf 963864885371519020) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 1026938369899003990) (lf 7181492323) (lf 7181492323)) (node (lf 3391835) (lf 101164197216264) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204359) (lf 3309935) (lf 7231790286609372577804) (lf 1204359)) (node (lf 15369412773) (lf 1026943867054456843) (lf 15369412773) (lf 15369412773)) (node (lf 13624713411) (lf 1116987273641803820) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 1144034160576118874) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 139275) (lf 102263909990428) (lf 101165002719252) (lf 139275)) (node (lf 103915728511147) (lf 7896026202248525037592) (lf 103915728511147) (lf 103915728511147)) (node (lf 58829979639883) (lf 8412580088802280210486) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056437) (lf 138001058529300) (lf 2056437) (lf 2056437))) (node (node (lf 7822230218758660702340) (lf 98963160465419) (lf 101166076461092) (lf 7822230218758660702340)) (node (lf 12282388627) (lf 981883680853491740) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 9371972912422530613306) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884563640382) (lf 138001058709546) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10477894764999764770828) (lf 105562445267008) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 105015911276699) (lf 9371756731943835041836) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853205) (lf 1026932872340865100) (lf 14832853205) (lf 14832853205)) (node (lf 3162411) (lf 6272523563778688778248) (lf 3162411) (lf 3162411)))) (node (node (node (lf 10000343173) (lf 3359103) (lf 828750301761896460) (lf 10000343173)) (node (lf 15503646887) (lf 1144039658134208523) (lf 15503646887) (lf 15503646887)) (node (lf 125907840311491) (lf 8265006135112823734324) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365720617126) (lf 1117019159479009382) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 927837190414745734) (lf 7113768971) (lf 7453178242589612261398) (lf 927837190414745734)) (node (lf 7449485359) (lf 8043645190834743672856) (lf 7449485359) (lf 7449485359)) (node (lf 44535388921869) (lf 8412679167994082541622) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007269) (lf 1130512368188047382) (lf 2007269) (lf 2007269))) (node (node (lf 963853893275631750) (lf 1026920779927552054) (lf 101166479114282) (lf 963853893275631750)) (node (lf 9002857884217955877012) (lf 1026922976333217820) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804116066455) (lf 9150539929242110165056) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249067201) (lf 134702926594110) (lf 17249067201) (lf 17249067201))) (node (node (lf 35736342749213) (lf 1144026464867303500) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356244535) (lf 7822284272944942678060) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195727) (lf 8412697198885266473044) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408183) (lf 6125012661583527231496) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1630343) (lf 83572212072472) (lf 909804097522712588) (lf 1630343)) (node (lf 101166211170440) (lf 954846689523630104) (lf 101166211170440) (lf 101166211170440)) (node (lf 127007486173379) (lf 8043744285419708792884) (lf 127007486173379) (lf 127007486173379)) (node (lf 876589) (lf 138001058430984) (lf 876589) (lf 876589))) (node (node (lf 11879456905) (lf 963864887586111532) (lf 7010510430214329516058) (lf 11879456905)) (node (lf 16040583343) (lf 9150539907251877609496) (lf 16040583343) (lf 16040583343)) (node (lf 6375989323) (lf 8412580091001303466042) (lf 6375989323) (lf 6375989323)) (node (lf 16712130775) (lf 137999044706330) (lf 16712130775) (lf 16712130775))) (node (node (lf 101715094462613) (lf 981886982408585274) (lf 107764488405060) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 116555346771996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8120885273) (lf 9150593972437638709312) (lf 8120885273) (lf 8120885273)) (node (lf 3178765) (lf 138001460822078) (lf 3178765) (lf 3178765))) (node (node (lf 123158188531856) (lf 1117009265149542484) (lf 123158188531856) (lf 123158188531856)) (node (lf 1144019871287689398) (lf 9150503889449974857772) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 6510223393) (lf 1144030862041235540) (lf 6510223393) (lf 6510223393)) (node (lf 3227975) (lf 7453232278088559411208) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1155085) (lf 1026904287253135384) (lf 6272613642368306118676) (lf 1155085)) (node (lf 783720904639398026) (lf 8412490000317058220056) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 581641) (lf 8486529193584326639668) (lf 581641) (lf 581641)) (node (lf 140203773452463) (lf 1130494775330652172) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1220629) (lf 837768490630152203) (lf 855785095008075808) (lf 1220629)) (node (lf 12953460909) (lf 9371954879332323426328) (lf 12953460909) (lf 12953460909)) (node (lf 6107603027) (lf 8412679170193105797178) (lf 6107603027) (lf 6107603027)) (node (lf 2089211) (lf 1130512369127571492) (lf 2089211) (lf 2089211))) (node (node (lf 50031738724379) (lf 918839886160166976) (lf 111057654382666) (lf 50031738724379)) (node (lf 136901614280857) (lf 1035953265466703900) (lf 136901614280857) (lf 136901614280857)) (node (lf 1558295504352788506) (lf 8265105227498765598796) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3277083) (lf 1130534361642156102) (lf 3277083) (lf 3277083))) (node (node (lf 8338730055520019054755) (lf 1144031962425442390) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115557171377) (lf 8412697176895033917484) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504007363) (lf 9371981935014948159574) (lf 15504007363) (lf 15504007363)) (node (lf 3539291) (lf 7453340364479616499720) (lf 3539291) (lf 3539291)))))))
set_option maxRecDepth 524288 in
private def p34988 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c241a2828b1d6239ec09e80d9008e499c01580991d2608ac08286130886377a981c69f0d661abc37f8ecd23aa4c0664682030c2a38ea97fc303081d4bf6101861519a14bee3318d60a5f31a7c35986af0d4e1bfc66c835b06c2092430a86631c754bde1c88311061a4bc297ac25704aa3b4c1448ecca5e34bc4979d2731dad064e0778192a5e31bfc38192ed24e60f8476a92ef86d60ddc61552ed85be0b4494b52eb86220f141c8526781b2499a41fc841107e48ea974ced10caa3b7292fc0dd24bd46668cc8e4ca5cf1c1434652e58d5e1a9c37f92e38c7a1a02970c4f30ba1493694b924d24a14b7e20d8012a5bb1bfc381834f07c94ade06b92b6a5ab016c96a52d18dfe1c0c96852d5869e04f2963c30d25a93ace9638eb103523aca96dc7011e52475c793475380f60b5c3818281050a0a1c0f18752a5b31c0427084e51e26475c78852d780a602ac3d781328e9b1d343d482e8a5ab0ca49028390a5a721043e152d187c20dac1f252cf883e1342966c70123ae3dd2965c7030dfe0e041b883dea59348dc37952c7835606c4765529f8f424a7c17351c5807e471291cd2390de51d8641d8760a58b0d0c93747598eb220fc39052c39eea4a947c452c180e601540f492ab257f09cc3cb92bd90761e8295dc05525554a9627792a4a5731d9441c875ea56f01dc01e8094a56b13842728f70a5671da405552b190561f7a3aac75505cd4abe02a80571e214ab60f18284a55707a411852a9883614d422d52a58e021bfc95252a780560a12952c53b0ba949ae03c926aa54702ac3b2874d0f520b9a950d1d71eed000e031800302594a7e41d87aaa53b20ac3ba47af8eea20ac3b447558eaa1eba94dc1b1036a3b1294cc07100e63b425ccc6691731499e03b92668eff20743bf52978e0a1a1a92ec7090e0a1c0c37f80d924b94a5638181f505094a4e38186ff07ee0d341ef51cf86860f9c8e747538576015438186ff015649a43b483e70ea60f7c3cc8343045d4a460d8812ca51f0b6c1ae51cf85ca473c117528d90761df2945c07b05ae4a260f78284a50f20ec3b352858e061bfc16883fd07c1497e38487050e061bfc92f52838e121c1438186ff07be0f941688416a4c31acc353805b00ba0d7493052818e061bfc1fc83e0a4ff011c04a479b81da04f23bbc777103a1e6a3b8c12d00c61dc441c875aa4fb0c0c20b527b8e0649d603d9274a36701f48d952798eaa1e72409c83d102549de3ce80ab0eaa1db2935c7030e0249aa93ac2d7050149ce3818701032301e40c8527180f249aa937c1e9045d49b63818701032149ae07a8194a4d30b9405587a910721d92933c0450129499638084e309be498e7bf91d71f0d498638186ff01720f9292fc0b101be497620b83e0a4b7156c53c52598e061c0492bc0790329463e363918ea4ab1ac4353846708d213bc2a252538e0a1a12928c7030dfe493e16f83e0a49b1c14925c3030d19492639d86730e61481690287c283f31b0437c41f783ee07e435d52478db647f2922c30324871d24346524187221a642bd523f82720d7291ec17f034148ee3638720a3eb47d43e15239865648de41787b3907a1eca919c6c324651d5e41887570faa0faa91ac2e107d548ce189833aa4631d04917c6e123e548b637086bd0e8a0dbc37c46f78d7a1d0437b522b8dda48a635e87410de9489e34c832aa44b46e4018522383920684910c6c101fe149290fc7590fa1487635e837f0df1486e3eb83eca4331b4c390521783960fb290ac7590fa20fb2909c3ed069248463e887bd90821ef2907c6bd070e1be2906c6bd062a0dfc19d520b83920fb2904c5010af51ed63da83ed0eae1f52903c83f240b21043d8520386160caa900c6c1062a045419d51ff82560d228fec7450d7a0e0c37c4827904e1a6a3f7c8330fdd1fd63fa88410f0147ee3fe88090f9547e642087f4a3ef1fd48fac841105947ce35e86f4a3e31d5c3e08348a3df1c0c1d383a9064209fa8f6c78523d720cc3da42f5860e0bd405f51e9805600b430151e783fa0b6413f51e585aa09fa8f1c5a70886132a8f0c6bf0c25477e36983c3068d477600c802d0899476e1d391cb00f607bc16b827ea3b30f3c1d34333866603c408c519d884a46728ebc07d09d2109425b51d58d860ddc1da83388dfb1d0c37e51d3a01e404c23e900aa3a30b9c8e7c795239b20e43d443ab8e060ecc1d551cb8e060eaa8e4c6ff0e7e471e1db8716a01f123c23b900ea38b016406e816500d5470e3f091c1903a1dda8dfc3b1062a0ce28dec07b0756256a8ddc0b7017600c28dcc1f103e61aea2a1c6e90a86017c2748466a36f017c2748464a36b01f473891b389d612da8d8c6850d1a0b4c8d7c4f3017d46b62d284cca3571aa435a8544a3531d1437e46fb8dba1bea27cc4d509f1469e076811aa34b169426851a38d7a1bf28d0c6bd0db61be28cfc6ff0e06349a108c10b042200c28cec07d09d212ba2a4c5490d56150a8cdc7050e0e17c28ccce6b0aee39c2114c6c3043e186210ac229042a00c28cbc2d90501202e41e880aa32b1ac435191938b4a1c5a8c8c6b90d560dc411f835ca31f1bcc38f882d231b210441f518b8d561a8c3a183750df103ee07d818ea31314242858030a30f0c441df838ea26345b48b48623226146160fa82d50489460e2d685010af135162ad856d1a89) (ReplayFast.packedGroup 6 0xa932c4e724c94afe38086ff0e06332c1e08c929e6b3cd41a28eb8a50f004c05592870e9d1e9e40287a6a51301ec94452b985a61a0290fc1ef243d1f963e787e4a55b01dc38182a105014a5695c80aaa4ff1d9c055526d85a61a12926c07b1061487e381807b053a0a0a90ac0eb025947561c68270a3a314042d6857aa39b0b441f0519f80e609c277cc67524a53b961e083ea90631c0c4184a6990861f1641e87c4839b014406581ab039a04b43c6d29d0f19294603b80db055249fa4b7c7950fa920c60fa82d505091fde3fb8a9318b6040c59247f78fee04040828b5e8fef2b740848a688fdb1b1c37947c390861eb641e87f68f3f48543e14795906620c23b6c76d015516d69358ed485d320f43f642e5828e0caa0d6c30d0655064e0c982e9035a1e5493642bd87ce1c0c15e41ada43e1c0c76b8a51035a0f9c15ecef92596467a0d6c193243e3b5c52885b505d23b4c15e87090e0a1eb420781ad1da24a6477282ad1d9e09540f48e4d04e603343cf91cd05c906b6174896f03591eb638187ac94a306b41748ed3243e3b5c15e8193068608ec767896f00aa3b4494c81e9257e49ba0d6d21f05d2064c52881ad1d9d294676b87950e121bfc3828703252a3b945288bb918420f045e5836b081d29463848a509dcb3b5c38485b514a30ab41248ed48f5b3be467045b58dfe1c0c8ea8bb8835b064c1748795243e1c24382822d035a0f9c207836b07060e042da47958e1201ec03b82b111e116d61748ed3243e3b5c15e81930b6a08cc3ca88390f520b9406a8ede8b6b16d41748ed3243e3b5c15e81930e121bfc38183c5068a30845288e451d6204f401582851da20ab4960821b1dca190c71d45b585d23b4c90f8ed7057a064c3848703177225c464c8d25068a3ac409e802b050a3b4415692c104363b943218d1a835b3b3c1748ed3243e3b5c15e81930e121c0c0d68ecb0b6a467c5dc897512e633841e18c9904663b543cc837110561e8c13a8ed1050a07bc15a866f81b207622dac1ad1d96487c76782e91da63b5c0c986b30d4e3be41ac83710b6a03040ec45b59df20d0c15e86ff0b6a0f0452a91d10467015438182328b6b0154381899f05ca1eb44158799046749bc11792ad1da106b690f924d1d9e01541748ed31dae0af40c987010dfe1c0c0d683e901a233844ce8d551ada0b9493483c50f5a134c2da882b1dc21e64952823325ca19bc773524d9d9e3b5c35986a70e063ac41b083451df2326290fc2e924993b361fb8ed485d30c0c0c982e90c274bb437f870307c10ba617d86131dae0ba437f8c2107820c0c5e5461385d21acc35386ff24d6184c12683611d9a3be417b91d598420f145d64ef98dfe3be41df83c51ad93be637f8cd907823282766c6af0d3e184c128861524d61acc353824d06c23be47af91d51d9a18246684ecd85d20b841888ecd0721475618182fb17953b361f5921f0f85184e93582e90d661a9c37f835b0c260bdc6108ecd1759184e35986a706b60ba437f8613194235b4766c3c51e81184e35986a706b60ba437f8f4107820efc66c42e98e060bec5dc41938dfe1c0c174819325da184a0c9c2e90326467c34f86b30d5e1c0c9398ed71daa094476686151a36080c61a91d506ca3384965c3c319310ba693982e88f5748dc19442e99daa3b4c0c992cb1dae1eac1748ecd05123b444b7c2d9252d0ba60c992cb1da61c0c4ba82870492095472680cd25de3b3c76b8ed3057a1c0c4b9896f233e0ba476847ab857a1c0c0c9897312ea25bc8cf828705023b4414492f51d9a393412480cd1d9e0ba60f482770f461e84415883b0f321eac93783c305d14b2e143870324f64bb49398ed11daa4b2c94092dd25ea2ad47658eb1029a39320c9d27303254b4637f861386060f820c9c1931da90bc636885b10e41064e0c992ed25a1064e309819325ee1f0c42087d105e23cd497882511df20fac98152f183263d02178c61303263b5c14382f11e424bdc3e188410f620a2497892f9861a0ca2309d2730c250bc603c870305e14bbe0f782828c270d0c0c986ff0e063b5c97683e483270a1c38486ff0e0a1c0c1de861303260d0c1e283bf14aa29446b692731da20a0c140802b03ea0b34767840f068a0e0409e8eb085e30a0c01592588327184c1de92f70f8621043d882870e121acc35387050e06064c97c83c125de4c1c03c926b06b6328420782f105023c7a97cc613077a4be49359306a5df1a7c35792ef06d60d9462183290402185498052ef8d3e1abc65092ef0652080497e41938c260ef435986a703254bde35986a725ee0ef430983950622064e186930724d64be41e093090326092497783611941064e93580790e121a7c38086b30d4e1c0c1ad8c2b03260cea984c6b30d4e4c2497791d506b630aa984c7090d3e1acc6218ca106ca0ce2983c2870e0a1c0c768807b05024c16166926785b21a2a309c26724e6184c93383c1260a3b5497a824904a239347678ed300a203343a6d26f0e9a1e52982cecd1daa4c0e34f86af0c2a4c046508cd104064bba980c36b06ca310c1018d60a4cf1a7c35786ff19b2499c766930306ca4c02981c7090d3e1acc35786ff06724c02933ced50e0a3a4e128868c8c2749cc1de82870e121a7c35786ff0e0a0d0c1e283bf14aa29446b693031daa0924128837707023b3c7698413191a)) (q (ReplayFast.packedGroup 6 0x4b041414e7d8ed220ac3cc8051005e078c118861b24a904c60288f351d72054409842e780f61da441587990eca20e43d4875b059601443818f3705ce0a1c141802b03c607bc1178eff06860d143ce8ebf028a04f2173c2cb05cd05f603d87090e0e1c0437f87050e060a041428287004207bc15a817d09de174405f80d90be105f63b288390f520b2c1738f36806f01ec03880510156060438182cd243e3cf41408285050e00840f1817d1a0600dc7b84d038e0e1c0437f870509de174405f80e10be100de3b3883b0e9e1d9441c875f00e2014477f8e87006e340a0bec07100a202ac3b3883b0e9e1d9441c875f1cfa00dc7808f131cfe106c0be4f0180a23d9273ec76710761d3c3b288390ebe01c40288f011cfa106c019817d82fa021a7b7c2cb00e206cc38086ff1e124a6c79392a509de4ab475b4f3383023dbc7c38f3309aa3e3a799cf3300f620c478e83bd259606cc03887010dfe11fc7bf92a509de3b24956c5d501d60d1429692d69edf13cc7b7924d05ba128423f8f26a53712047984003868a000a930d25d1ee213547ba525d89ba135c7c04f6fa5ce3dae38086ff09e6175429685d1036601c438386af0d4e1c1416986810c7a017c95285f101c202fc03d8f291e123cac75b82c709aa3da6075834525ad3d9631192769e7b0b349564d039a06021c24d817d82fa004a0c0c18124a53ce67bf84751edd340e0198088830710147a441818e0206040c1807d23ae13b425b8f77083e11d47b5418383023e0c03880511f12033c26a8183056e0b4c16f82d91e7a3d6c79681b3051a4a8a0c1c1811f12033c02886ff0e06060c6818f2d1e7202a40d9929b03523d6c77983e507c24a141a1835507ce3cf43a68f169e731bfc340861b03023e0c26a80cf00e2014423d8f7709423c5c16092e49a071c14381807b05020a1401080bf039b0c04346418383023e24278847b1eed06060c182dd05a60adc05e80b50aee06d40c080710e0207346818487a3ae12dc20f84871eea11d47b4448788f6121c7b24d0380a23e0479c8f13019e13640f480ab0eca1d9c41c883b0f521e84173865f04ed07360c182d90aee07320c1c7070e02340c0c1807d24b9060e37f8d030302060c2bb87070e0a1c0c7ab8f8107c24b9c94292610bda3bbc940c5dd12cd498617a83f724c1340e0c08183250215dc0da80710e0e1a9c37f87050e061ac426984f109da3dc47ab93071f020f942a592fd1a06033c1a180eb0a6a16bc96b8cfd057217b49428f38a50315dc0da80710e021bfc382870325ba4a0403e930d096e3c8401183e105ea1a32940c6ff0e063d5c7c08f2907c2033c26c807b25014b7603886ff0e0602dc26984ed1eae3e0479483e1019e4a0641882811e261d4c17b8f3883071c1c380818300fa13b492ed3110965060e0c182c3250215dc0da807100a21bfc97e8f81019e1364055876910561e6492e86810c3611ec7b884a11e260d140f48234a503016c383870103060b0c940807d09da12cc25b80bf083e4c4c26852818aee06d403880510dfe3e0406784d901561da4415879925021a0430d847b1ee212849558f12a50315dc92ecf8109e211ec7b841838aee06d40388183261a073698192da83071c0c794807b10620a1498081e3261506060c0817f0306497496e81cd05be4b7c7ad41cd9d8a1bfc38192df1eb60f941f0834307ce073477992811e9d4b7697a92dd05be3d6423d92f6a5bb4b7403e870109da12cc3839311896e107c268802326214c4e06d92e6a5bb4bd42bb925d030605fc37f870325fa3d5c16f83e507c20d0c1f381cd1dde4a047a4525d8306060492e92df1eb60b7c96e8f4ea5bf01c4381838d1e5a01ec41882d9261a0a1478b8f8303c607bc1638f05006e3e2402886ff019e135493b80ab0c361d9c340883b09e21d3c96f8f76a4bb1c0c02d92f526264bdc16f86ff07c24b742bb87070e024c1c03e84ed096612dc05f841f060e4974268531586aa18f2989d2f526260b7c23d8f58a62715dc983807d0e0213b42598707096e107c268805b26231c1405f930f81b61a32983cf5705be4b747a452f58aee06040388703071a4c1c97a807b10620b6414281e326164c36381807b05b20a14017870109da12da985c0510dfe3dc47c08f1309e2033c26c82c726131a0430d9276a60f0e34981c5770e021c0c980807d09da12dc017847b1e560b64142530188f63e023b7c4a11ee909d63b780aa801f19540078274a5fb3b142bb8ec09ec33b242708ec0800b001416182c51eaa12847b04005a49a3c8479384a100091d464158750a4c71c0493152f78e023d547ad91d70aee3d5a97ad2db0aee3cb2974c149025d340e35885ab0d4e115c2a587010dfe1c0c6878d030aee14d4760475d83264ba477340058586001213ac2750cca1292250c6ff0eb9003e161838d001e00440c484a104ed4bc68eb8f82a5df14d496b41cd829a073290ac14d24294ad695a8f7f09ba3e1a976d2991da24b960f49276a5974b2c16482cb1e154b2e78e82c71ec14a869508f82a5830a1c17352bf8caa342a93bd2770461209641e88250d35356638086ff0e064afc1df83c31a1d327638086ff0e0632746ac83c519b91e76028803700c51dc60a680cb0576000a3aec6330d0100161658f328007014400188050f3a08bc00680050ee1000e028875d0ef2) (q (ReplayFast.packedGroup 6 0x343c7c486550cd23e0468491d709d6003c32040c1800a033c06180cd0182000c38087031e763d64746848705a60e3403b895f017e136c1268f4c89b713c43ce87010d5e1a9c3818f151eca18f468444d79ab232720bec37106b100de16f83e506860f841f380510e9900ce1c68345192500169738033059e001426980370ebe00dc26984dd09c6003e38086ff1f123e0400785d0806f134c38086ff09ae136c26a8f1124c61744250800f1ee1001601982cf09ca00140d98e7f1d6500162728033059e493437f8703006e001494283e506860d540be875f8ede494a0bec07100a23cac41882c501561da4415877500a23bc490a8ec2800b00dc2728033059e4934001807100a21d7c3b7800501561da441587751eb205f479589ab1f1d1d7e4b8879d1e5620c47ac875f13571c0437f8703071a1c6c68748319f1e1e762788f74806f139401b478f89e63e220bec2cf249a017400187010dfe1c0c3af85d50ba23b24007817d071a342c4b186551a063dc20bec52d00a23c9c29d817d1d6d1d7e38087031eee3cb47c991d7071a4afc7c144e588f6494c2728eb9006516ee25f89aa89cb00cc272929308f6494c2788f468b731c0437f87031a1e34142d88cfa89cb494c019924d00061c0438184ed09e211ec7aa8f271ed63dc220cc1b3036a3d6a019c033040f1c0c16892d082631bfc168870307c20fdc9428eea810f0b04937403389223d6424880030e021acc35386ff0066134c0438f3302623dd48eb92a506c23d847c792d9068a332c3358cc6826313947c7408789a61c0404392651f26139427092f11e01021e26987010596475c7c484df1f0100ce0d98491000601c40288033010e3ccc96580ab0ed220ac3ba847f1cfa00cc248808700063ccc965847f0e021bfc2ea852d0b5620c4743408780061c0435786a70dfe1c0c05b80bd09de13cc275813112e23c547c086410c4638646848e1b0caa0f047b78d5305fe0a02019c1b300e201442488033010e4b2c055876b103a200c7c78f890366000c38d85bb0b72000c38086a70dfe1c148f985571c41021e16582d300be3bfc78a8f2b058e07a420c403383661244001807100a21c0437f8703016e02f47b492cb01561d9441c875f0eb61e3c7c48f8f0e36343c1c68f2b090e487c142828100663c0c00d802b03c60a1c3ce8207010e0514193810102323a9a7b5c38d0ca6342a7b4c49109e200dc7ba4f658c423e3279cc7dd1e6f20ec3f34f3580f60b3405f44b380fa12ca799c7010e060b2c169805f23ae340c7b58f1d871a258a788c70109b213549504f0d81c202fa780c7010dfe1c0c7bb8f7f0e36343c50b838d1e4e0b3477fc70300f60a0475ac301017d16ee38d85ba857b18847af41819d023cf479040039d6a1c040c086ff057a174400192e70e0e1c1473f85f08f5f02ac3d7812e9d6b060400182bd25ce1c0437f85d10e0e1c142f8928509263d7a759c1790dfe1c0c0d48eb31dda0d541f24e7fa50a3d6264cc701096f01f425b42bd830213cc92940038302000c06080cd0186033c79d8487071a3a3403b82bd12e21ea49668971077a16ac35986a70e063dd47c092c31d0e3c5402f8361068a0b9c64c86551f1d25c62778f748f53017416780be890f3a3479e8f2a85971abc35386ff05950af600180cf006f12047c6400f80fa1c0425b841f004612cc16780bf01b64692001c00300fa1c040c084eb090d000e01b81b30302003c269925d057a3dc49528ec102a2000c2508f8709b63e02250c2dd0941000e76082c300063c4a15ec181006e003c92e84d3071a138426a849f057a3e3c16e876e857b1c0c4ba89710e021bfc26985d1077a1acc35382bd05ce4ad473f8f1d254a0d141b08c98857b0ef42d587090d661a9c38287031eea4a941b082bd19c2104c0ea8ab502a23a1a173c6af0d4e1bfc16986811a0618f2007c037058606cc0c0807100a21c0437f80ab0ece1da441d882b0efa1e843f3877508fe0b9c0078f71254a13bc3d48ec085cf11fc01b82c300e206cc02880ab0ed220ac3ba81810e021bfc17385d50a5a3b2477f8e7d1d6a20c47b892a51d813bfe75c92e69d931c0437f82e70baa14b40288e7f02fb03ac0be4eb9859e1dbc25084931ef53ad638081810dfe0b9c2e885d70baa14b401b82c300e206cc02880ab0ed220ac3ba876710761e843b288390fd60e342d58e7d03d209dc24e883109f23a1e9618ec29cff3dfc9528ec8906306cc0388f688833014437f930885cf13bc2798f7e801f0e3416181b300e2003a165c2d325c504c62798f8e806f06cc0c08071006e125c09882cb261a0b9c93184db25990b9e27284d71f1d0b2e24b92db09ae3caa098c7010dfe13ac2ea852d00fa12dc20f8419004600bc8eb83bd00a21c0c0988831261a0a1496582cd01561da441587df1e720b2c1738f108597014422d84750c463c32098c49708fe4b6a01bcf33006e136c2708f80806f3ccc16581b3030201c402887010dfe02ac3b4882b0eea00dc92681311e4e4a9427787a91d6d04c6926929a806f3ccc16581b303023dbc01b847f030206cc165807100a202ac3b4882b0eea04c473ec0510e021bfc78892a509de3ad43d4c5d501d614b40bec151025d04c603d82cb00a202ac3b4882b0eea1d9441c87a9077a1c0437f870302fa02e405e85d50a5a0b9c95281311cfa) (ReplayFast.packedGroup 6 0x754557812b1d7502a635886a70a961c0c97e85771e2e3ddc1a285331921018e35886a70a96134c95787070e0a17b405092fd00c603ac7898f711f06030c06540a18e021c0c64985b91e2e0d14762406389a61c0c2bb92fd1e2e3bcc3c780eb068a034c64a80ab0ece1da441d882b0efa1dd40c281c3025900ce35986a706c2000c38087031cae392c7309199006500d616986b30d4e0d8400187070e02396c7908f291e123adc02c80df068a00d427880bf00ee251c49b84cd093a24ca01aceb70e021a9c35883c91e4e152c79685350aee32f2006d25300c6016c00182d3006a038400682cb017e4a9400b80a901423932054c0e100b6058403540a180061c0438191991e3a3982006c03500061a9c35884f309e200340508e4c801b13c4279803500061a9c35880a9001a028473840a980061a9c3588e6b01431504054400d89e24abc269803501c2018c01b92990aee003441d8767100202ac0508161015214b42db85d706060782054c16100b61acc353814104ae0d62050c57709e6000c38387010e0a1c0c7308e6f071a13dc2f38d04801b15dc27884f309a602dc07087070e0a1f9c0508161001a3d647aa841b094612e425f8e81007a026417b85e703c1003627987a10efa15dc3808703071a003432f8d0a81431e840018e571cc207a41c6865304ed00d6169805b006e000c38387050142064c76e8e4d1dbe3b2c06f80d3006a0b2c05f92a500ee06542f68ee1099a12742ee89ae81430b4c031803725321bfc05082cb0d024a9430d80a91e2e3e0c7798f8900aa07a426a80d324ed02a63828707254a17b422b82d300b6000c38180a923324bdc2bb80df071a3e047779281017d02a63828707254a17b4169805b00061c04054838d1cc23d6477680df0bba280c05f40a985a6016c00187010e06258c68280bf01be176473740a180c600dc27984f1006a028406180a91de6034c3c740c39f02034c77740a9871a1c1438385ed0d4e1ac42bb85410b7102867ac80d31dd9018e0018e5b04ae3c7a01bc03705860b04785403781863c8201ac4f1255e13cc2699299000602ac01a8303006e018c72682571da9018e26984f1255e02ac3b4882b0f3213cc0318f0b1eaa0af495540638686000c26b919904ae3d242bb8f4e806f134c27892af01561da44158799016e0b4c01b82331d9d00de26984f1255e02ac3b4882b0f3213cc35986a7006e0d649378f0b1e263c5c2bb84d6801b0034138403789a613c495780ab0ed220ac3cc876710761df42798003006e0e340068257045e395a006c00d03d2062478985771e2d00de00182571cc100d63b5881d1006134c7948ed11e4e3cac7968ee90aee177429785b6800749cc01a83c7026249cc17380cf014202a401a800300a21bfc3818ecf1da600dc03d927b05ae0a1414383e107ca078c8e740378006033c05080a9006a1bfc3818063006e3b421e4c4f30595033e9398035078e033c098c2e702624a5a067d273006a033c1e3c6ff0e060b6c1f2834d00063b52067c0cf078e49cc38180350dfe0adc1f080031d9e0aec7668ed2878f49cc17380031da63b7476783c709aa3b7a1e3c0031dba01d401a80510dfe1c0c05587530ed2018c768882b05be1e6496283e485cf00d400186b30d4e1bfc38182d107c20f941fb85b506b904c638091d7000613b464c802d083e496476c84751db500d601a92e6819b3b44329819280c7000c3ae4035a4a6000c9798003019a00d403182d300060654173813105960f1c02f8d031e210f1e37f82d3006a1a0430d8063019e000c02886b30d4e0b2c02f8d031dfe0bd400284d706c249ac76782c725d90b9e22b813105950656383870100f201dc03e8e7b099a16ec76e4131860a1ea201ac063019e000c38086a70dfe1c0c35880b709a613b427984f1000a00d423d8edf0f1e3e04935819500ea3b0c2a580e50a6a37a467d83c705cd00d600184f3000a13c426980b7019e0b4c028813100e60b0c055876510721d6c01a42e7878a4b5a061c2c71e11018e00192f3000603340678063000611ec06184a124e63b6a061c6ff05a6033c03186810c36030c16182650006064c02887070e021c0c16591d705ce01e403b8ecf1dba133426a849d12ae26fc1e492ec85cf1c0406780630596475c02f847b05a6030c16180730006014417380bf000a3c4407080ab0eca20e43f5848709263e12243c0cf0006064c24e84f909263e442ee8ef4819f000c06780cda4e63b7a031c00309e6001427884d3016e030c161807300a21c0438180ab0eca1da441c882b0eb61dd401a847b1dbe1e3c93581951d860394077853525d23a9a01ac00300a21c043818edb24d6065475f80ef1d4600d40a4806281970d1497740c38006030c92692731da1030603c80c081870b4c06182cb00be3bfc79584931e61030e06182d3000602dc27684f309e2033409880cb000a0b1c27140c38186033c24344e380ea134c001805101561da441587df08f63b7c3c78f6524d64aa4761413180061c043818edb01823c9a066c0030e021c0c76780c11e11032e00187010e063b7479480c1a54e0652002c1b703763b149358ee08007001406680cf1e76000c00280cb0261003e3ed87d907e1000e0018005019a030c06780c1001d136e17980be801f1c0435786a70dfe1c0c79d8f591f1e121c1c689ab1a16)))) (q (q (ReplayFast.packedGroup 6 0x137c8e1813292e300f404b495f8a1a13924abc0f5031917be2c680fa8bd317bc38685e89083057c118483d8a1a16742de84e482ef05dc118483b81de06323aac7550ef118be314862f0d7520e630186ba90671b9c29444298852109c35d48318b4a132a096c7df071d021e1a280e7010e1ddc09644038816100c38b482b8a0a1282414c5c70e7a209e33c852890471aa4236482186260ce21ffc3ff0e2d207e372873d0b8a149a40ec04b01da0cd40af8118902f1a0c38b43f785a20fdc1a783dc901f016c05f480d8b4e1c5a404c3e30636472a1afc1e704e60d7c1044807809e1132402c79308a1200e16f91ae90030c341c747fd8b4e14923f8c3290f661f4c1f542ab85561c5a1fdc3fb0e2d1fae20e844c8fd300bc22747e78e1e1a323c6c78d025d1f7e3a786188fb700ac11547bb8f760f723ecd1b904551f3e278841d08cd1f3636186bd07111f0630b87b08f770b7c29447a98e5a0b7c1f147a1805603dc19d822a8f3b021c3bb86148f37107422847998ea20fb23c9c42308421aea393c2df0e4e0f8a3c8c73923411e3e39e86e50b8a14a23c5c7bd0f611e2615c828903ce4a7c13947838e82468a1afc7530f450d5e1ab86ad06bd1df602a92768a87150c2a24211822208423bac07323a9137e26f92a88ee301e48de476f8e06476a3b5c1ab0ee11da6248900e8ecf1c0c8ec47658e0246d2117c055045d0226037808884e701cc139418780e2061a0c4c0710311129603a84a488b7015c22d423580aa08d2099c053026504be029812e825b014c09644a380ea128a045c06f0115129e03a84a683031af40c0475f9066209a3aec8330f811d6e41e87828ea720ac3c947518fb61f623a7c7db0f991d363ed87ba8e6f1f6c3c547359012201a399c8090ff91cc640487f08e5f20243c446fd9042205a37dc821101d185e42086168df3210440646f5900a207a009c83b00251a6e41d87908c3320a434d461790461a6a009c74f0025021e02a80868c2b03ac02992908b771b748f941f98dbe07e22dcc3b1241916de37f92488b6b0ec4900459b80f6479a2ccc07b23c9165e35e86fc8b2b1af437d433380960cca2c9c6bd235112be03e84ae813b01dc04e409980ee026225ac6bf0c290cf6361833c867f1b0c19f44b180fa12c2122c07d0969017602e8244850b01ec142427d80f609f213fc07b04fd0a0603d8280850701ec14145338dfe1cda297c6ff0e6914ae37f8730874f1c0c1d345298dfe1cba293c6ff0e65149636085248a471c042ca44f98e02165a27bc7010b311396380859288cf017c233414380b6050a035c05900d5025e03b8096812b01dc04a409b80ee026a09fc05b027d138e35f861889af1afc30b44d58d8214aa269c6c10a4d12863608522890f1b04294433b8d860cea1a0c6c306810ce6361833888db1af437c43ad8e060eb21d4c70307510e9638183a481f701e407d418f80f2063a0c6c079031911ae380859a88d3017c234446580be11aa20cc05f08c9030e24b80c2882b1b74914440d8d8646fa204c425236d0fa602e91848793000c73843c7800639aa173c0031ccd0b2e0018e4e858f000c72542bd8006393213bc0031cc109c60018e74827b016c0b1813c82b7016c0ad879a846703b4118c05b0279081e3a3868c832b1d1c2f3419380b6058409e418587720ab20c1c4090e2d060636f86f4828305040cc819720450506822819b210d04c602f846c819f17442e9850d0b3103363868715081d032e20a870f081903263e787e88187081c002d273000902ae0018e5e800b4b9c002824f0006093472f40a9826a03f2050c07b232d018e16c8680806f0354951403580aa08c2010c3e924d100363b580aa800b4b9c9298703001a01ec16682851e7a000c38386b30d4e1ac4266802109e613c40028ee11db63b5c76e8e4d1d9e3b7c73d8037097e0d84758854b068a14d46524005801a008427884f30e0e3cf4266870300f60b34142826500061c0435386b1000a39847ab8f5903023d6c7aa8037097e15dc75e854b0a6a35f2010c70300f60b3414280211dfd00160388005001a01ec166870305020a1c1428f3d243e4abc1e49261006a00dc0318f131d823dc47c08e891f060b1c1a280eb0a6a032496b406387921a9c3598361255e01c479e870300f60b3414281e305020a1c90f806301d602842bb82f709ad02867c48f771e0a3a3c20d8039097e032404480130ea21d8a031c707099a1c0437f870325fa3b0c73c84bf19ce36441e28ca6806b000c01a8e6a806f00ac01086b30d4e1ac412b83590a82050a01ac0031cae39bc7298e49058e00e425f80c9252a0222006c00d24a6001601b8ed7036e001401a8eb0806f06cc0d884191d7a00d695283c8801b0034929403396520f0c59b400d801a033476e400d85a61acc353800d06c21c1c38086ff0e0a00d401b805f08ae13c40198d030ba201dc26685f100c63d642478f5e80c71c0437f8703071a24b44be896312ea255c1e1849d0306254a019c2d30d661a9c1b087070e0200cc06f80bf00ee13340318f5725ee3d642dd8e8080c71c04381838d125a258c4ba895725fa12741a28f12806f1acc3538361006e4a641e4803300c6095c7a040638d621a9c1e4854b05961c0c1c6806301424bf40548f131ee23e0c1a2853519210286380870309ae324c67d80a1080a) (ReplayFast.packedGroup 6 0x17142f44f339e7a3cca790c025028608c47988f2b1e7a25e40ea8f2081973cc479580cb004a050c1188f311e563cf44bc81d502b6259c2b1895b0a0a149418180cc9e7b1b7c79cc74508d93cc679c8f3112f13ce67a38901125a0c2c0128231024a02d403b80790d9a0e041ee89531e720d243df875d0f661f5419583ed032e3cf27a3c02506f608c27a0d0771e7b06748194f3b832e066480e4f3992a602d41ee8025028624b41e1897d103e259c7958f311e6715b44bc4f31804a0e1c1184f2b92a624b4012814300fa02d41ee8005016e02b403c8f2b12f21b7c236870d0e861ce40ef896712fa033c0e483c3222213e4796c5af12c53cae4a9892d004a050c05a83dd1e3e254c4968025028602d41ee80ad00ee01e40ad81df103e25f41e18f27a1e2415c0cd909c9e3f01dc78f8f29077e3c9a794d057033243fa793c3c312fa207c790c56d12cd3c7e03c90d321e207241df83c312ce207c4be4f1d8092026278bc7b305360cba78ac1fb03fa1aea789c6bb03fa472a3b6c07305721db2253c4dd0836116c79c84a69e2316840914f0b82220d02784c5d90bbe445a782c3a103193c0e367871e88cb13c4232427d859a0a740f7827c9e0301040354eff8e8e1a1a41fc83f10593bd639e85e69de3016c7784ef39dd602fc03c91ca897f12fc25d901e8f871f0c2bd4ef180be1522777c4f10a51047e025811e9ddb1d0c38b46718caa19c2775c07b05ae02fa774c0e701d6405a3d7c0530f5d3b86027803083cf079c147919e9dbf1cf42944e498bfe364637586ba8b0713a42c14a4981b60262522d1eb0fa928ce1e58a2386360e92505c37f067527be0ea89d58b4617c22c9c3830b2526d610b8338933304541bc833a92d71d1438b49418b461c5a48cc5a3094123ae37086f682471434291411d8246006408e48bb8d6a4782440c2d707c5215635e8ede88ab2154522874108a9160e212846688ab250407f8583149201c403a806f08aa288c440891913aa167c45d8a0b1cf61ffc39b81a4910326d422a8a231c9223ac4b5888110aa291435e84a10d621c5a22ac9ef1332220442a8a450d7a1c5c22a86b1094227524f7c5a3123227524ccc8810e2a266435584a108aa27524ccc85523e62912440ca33110227542218d9092d725ac1db87cb117626643978ca691033b8422ac855148a1d0c440444b8896007422a4941928227544f78ee18ac2288a76fc7410e2d3b6620f844c9daf47cc735c6a90969329635b84d693df21545228743128226d64ea888190aa29142a789ef0ad21b7c907888092332154522870d0ac2288c65285a50b3a1fe44da8a0b11761fbc21a84ff0a9e14744f7810902061b7c48c921d110125064a085a71465250676a8a0b0b06292429285051cd627bc39985b31092160c52486d10d56215452285550aba288c4408743231611b44a0838513320f0c3904ed58b3e141c2924ed3862a472a2c0c5b30b013b3628384869d970f041c94ec9844a0cfa42ac8550ada288a762c6ed0a953b0e376835a81970c0c0654e4b8a0a134a42ace4b10aa3af2760c3b5043e0d0242ace4b10aa01b43a3868d1d7f03848d885e69d7b1d1c2f84e4b8e1a329445d87ff0e661cdc4248e4b0b06292436386850bd2199c2d5871c9d770c2c75cc3c30691392e038806f1c95108635a84b523c2013c210844c9d6f168c75ac5050a493ace1da87169d630c4c19e4ea78886135a751c7c723d606b2747c6ed02720d6a746c3bd074d3a262fd91e09d0f1bb409c85449d0317f40184e7f8e1e1a1273ec7490d0939ee2d7857c9cd701c403a84fb0a0e39aa73cc699072939d63a4927c9ce31d2438b45838e76160a72dc5fd0bf600c2684c50709c9290635f871692d701c403983b3077234222c1c58314461a1472d8a41136a16944b54e5785de3ad2519ce5b136925ae72b87fb0dfa1ffc3a786ff00e201d403986670cb2197c32d869711d628cc1ca86bf12d639be1d987169cd715fc5054e678cf602fa730d2d30725397e4b783ec9caf160c5118ca51cae179a72dc65d1481395e03880750b5617042e28a0b13de14042c04e5382120692725c1bd034535f61cc87169aa7087c19c4ca580e201d42ce85a31949160e72585830f9622ec037872f00e2068c0e18881037a329c4cc87151c9223ac17f8381082d160e2c188ba994b282c64989d48b07160c4cc8ca70e5e1f5c3c091f9039232941de83ec994b392c652807100ea149c2d5857d1482282c32e8d528b07392c38a8ca510aa01c403a806f00e635f4293852b0b5613cc729878123f215f450585a10b0a160c4da90e92072199416c8b3711d60bfc2094e538e2a01c403781a5034606f40e18413082222041bc8919021227542d389b50cca0bfc4754e4b9c9636466c88a329c97392c4b588bb0dfe01c403986bf0e2e392447583b9239224644cc830d194e393e1ca8e4da5a61e02725c6ff1b2228cc35f8717076623ac724c65f1481364632d8a409afb01c403983bd07260f3c4b54d5985fe1a2a6a9c5a1136934264b589191a0b0c341ca4d0383de09fa67dc2f7081d329e038806f1939329637289ef0db6155c5224c9d8392068a649c4ff0afd1f8e3728532806b01543f192b124f24acc0048034966f01dc06c80be96531c542654aaf8b4213da4dfc049012d26be25984b7083e46924d5c0530a6a)) (q (ReplayFast.packedGroup 6 0x1ec03c838104a20ddc4458119124a040480b9073051641c209ec8f500ee01ec2f088f5076e01dc03d8251056103361bb89248197009411884bd070212f405a80cb019a04f40c983e50e7e00940a182910dca3cf4462894b142a0c440bf83910f961ccc44f86910dae15ec52385ab0ce614a244fc0cb027a03340128143097a3cf4462894b062202d40c983e5052222bc50a4849824a0d222f0c2f7055d064e01282310286064c79e85e111891cd639f85268bc301dc03c899321e2056c7944193870a064c46244bd827a033406580250462050c05a83dd113e12f40c98387118912f67a389a3118a0c44056807d00f23d7c3a7839102fe2854286883d155e3d5c23581df145a26f442485ab03921cd42f084bd221d3d7e03c884b1eae28547adc17f21e1261e1dc89869eaf01f403c850d052211ac52c8f4f8b5648627a3c7411e55227e0128231028602b444d894b03263cac38687431eaa077c44f89368327058c0af893a827b033406580250462050c09e8f4103261ce41c38f2a8327252c1df89a2827b0334065813d0e8a1cfc0c9413d804a050c11880cd027a3d1a0a0c3b702813d1e03b807b149e0c0c32f88f51e670edc15846518dfa1f220c9c94b078a296209ec3851e5503360128193027a0ef4118865106061c5438680cd02c6104a798c56d11c91efe03b807b00f240bc867819d20e1194679980cb004a050c0c9813d0f7e0ef40568f410522207c32881df1e6205fc7a383bf133e3d2632f88d69e8f01ec03c88d11262251c0e4826b219d3d067a0894f078224c27a0c3bf1e770f144d34f3380ee064c38a807b1e4f0bec15847d594360f1449b47bf8e2a01dc03d889b077e228c7608f26827b064c3ea813d0f7d3c9e4e188928f7f1efc78fc8931d83197c46047bf8e2a050603b807b138504f63ea81930e2a1c3406580250462050c09280b5027a0f94148814102be056c20b82ff0f7e3d5c759cf6111a11efe508865f11c10fde0bf8a10852301f403c850d0b9211aa0a0c0cb03261f5438a80250462049403b807b1d660c44366814105620fdc49a8f4d069204243df87b30f8a0ca41c8838f02fe0a44470859f11b924d6466865f12410fde03b807b05620de41fb88f11d82198c51b43f78cb6197c76088e88283064c05a80cb0faa04f41f28eb3004a050c09283f707fa0c4403e8077126a3d943df817f02821f147a3838f0ca63d242cf8a109d671c5403b807b1ec223444e1c2f7056104f60128231027a1c54386815f02b6104209ec025127604f44c9c07700f23c9a49ac6cd06911f560c980cb0faa24d44984987842e0aca49ac71500ee01ec7b088d105620acc170820107d61f4c3d992f9042e23f23eac1930e2a032c092807700f60c44366893511460d243df875d0f8a1f548c383eb05c20a341588892926b02d41ee80cb004a08c40a180ad00fa01dc49a8651107a077c49d815f1e5201e4878493b80ee01e415ec9150579194678f8650926b1b3418888af824a3aca44fc079113624c449d817f039243520c9c02502863d540658231016a264c75a8193115e194444f83e513861cfc0ea8f58913f00940a18f55126e3ad4118889f078a286c40f89c2913f01dc44f891503aa270a48acf3b2106066c820489f80ee01e483b9033138606740ea90d48ca3032c45789370d9a0c4409280b500ee0f744c783bf113e0d2479d83910f8a1efa0c9c0250286264c75a80cb016a01dc03c819307ba194444d893102fe24d440f894f078241dc819819d21aa04f48784651804a050c32883bf078a3d7c7994651824a19440bf807700f241dc819819d113e159c4c346518d9a0c4445488a309fe0efc1a487bf0f8a20948c386511181064e01282310326075475e48b5a3e2211215ecf4121a9064e4c980cb1eb601e4012819302863ad409e88b502fe0af42b6891500f201ec872807720620ed41a086c3042e2394145840321dd22d67a788b49eb700940a189931d6a032c49a8749004a050c75a8231024a0e047ad83bd08220ed448a8f4f02fe3d9603b807921a640c40ce9074922b01e445a89cb122a05fc08490749eb71b341888f5b1d6622d27adcf4f1eaf1b341888eb382fe0e448f887c6932700940a180cb0462049405a80ff02be056c4c983bd07ca0f74941873f1eb23acc08a8f570ada24ea7abcf4d0ada2452759cf57004a005c75981209eb317142f54993804a03fc0a18f55019604944c98f59126e3c7c1da89111e9a0f1450d881f0ada280a7acc0cb1eb23d6c44d4f618cbe251a7acc993004a08c40af8143019604947ac8f5b82fe3d6a7afc81f134d3d6e012823102be057403c8fc3092a43d27acc0ff1eb2228c1da88991e9a0f14464881f0ada22d27acc07700f60efc7a6913b20ae22641dc82931125264e4c9807d000a3d5c38b4f1f82b60094118815f028624dc78f88ae9eaf009400b86c30d8204824c9c56d13253c7e78f898e9327056c012823102be050c7ab89930e8e22d24c9cf1f0e921d1c4c94f578e8e24ea7aac07d00f2143427b4f4f8ac622a27a6c6cd06220cac3c583489387270c2b18a029e93276c2b18a28926b24d42b1893a9e673cc42b18987077e24d2798c993077e24ea44fc6cd06220efc90940cb8196227a795c6df08d93c863af8844819700940a18f311e5602d406583e51e423d1c79989669e8f) (q (ReplayFast.packedGroup 6 0x3e160a691089f070f0c90c8f8187d63dfe3a8884a9eef0ec438b4895879e0ebc209485b912a216a7bac3870f213dc62fc863c9edf0bec13f4f6b8dda10a20d9c1b10366484a7b4d21107d907fe35a86b903fd3d96142827f1ec30c6c7afc3b3074d0e7e1cf818c9e9f00f406b806a9e8f46ec2334f3989e2119a413c73b104d3cc6373852a9e5315dc0c44f1f81b20252774c50f1db310b435d4ec1859e0a840fa827e9d6728cc35d41d783ae17b274ccb37135d28ce276842d096128a62e28ef4920f28a43e548a5875e28ca432c86510e629940828b5c90e704040848ada90cb2a44591810318b1216e42d88730212219244ac907112a04144524907820604044834a3180b604fc01280be94531ccc2bd49ff8af625763fa81a292b71c0c1d7871691fb19cc371852891cb141446ec6ed0d7523363a591c691531bb42a247358dce0f4c39a48998bf24782443c4b523c2013c76c48678dda15023eac319021e0cfa3dfc5af0af11e361e183ec82ab0554062449980ee01ec11282b282ab01dc03d82f7042e0aba066c21706810316062815511a503160668eb309321d2c062878d08da23c405b80b50dba1b6c476868107ca23e433483c522b51e36066874b016a01ec3c688c104d611b436d83e511920f1489d478d819a1d2c79580b700f21e342ba817f08da1b6c2ea90f30f7e09ac4fa85b314a91efe03d807921c91e36066874b0f7e1e34135807d00f228442ce87d48f7f1d2c3df859d00fa01e43eac4f70d5611b23dfc74b23421f523c6c0b500f644ec8d083e4818b126406280cd11ea231420089bd010a1e341358a4e8f1b01dc03d904c8e8b197c47a4499818a126436cc6d911e916de37185b68db3197c52745038cc628f224ccf1f0db2140c06684991e7a02dc03c89e50b9a1e3224cc0cd09311b6606686d90933126424d8f388db303343a2850308da1b7c36d89e513d216bc4ff45038a5a3acc06680b7016a01e428185cd0db21b6c1f287bf21e6455c1e287d502fe23223dfc7bf140616c450d47bf8b5a16cc518478d82fe43ca36cc0cd1e71140e2968745019a11b424dc0b700fa01e435586db0ba611aa24cc0cd1e7910062d288ae87ef075420b40c5818a197c06283f7115e3d1a1fbc0c507ee10042d283f88803197c51443f98cca22621fbc563018a198c03e80770cca197c44c8a3713b6169c22184ce818b03140a54267843e12d20a5c8dd0ac6052c08341cfa10241d40cc901a829723942d283f6818b234406680cb018a15cc43140c59126064c470817f0296099c3ff8f31028a064c47083e700ee01e42eb874b03aa17ac2d5857b0ab6140c81890d3217603140d5878d039d099e0c988e102fe0c443a792eb072223e41de826711ca207c2ad88de84cf175c798414b8b4e041e13488da819b032c1c180cd020e099c0a088d10702218c0a5856b11b9052e0c988e106ee23341c0886300f2224c0a5810102fe418409588df0ae23adc47243f780fa01dc13484cd11b509a632e88f084cf041c0a088d2838f086c157418386160404195414b804a005c1c083770231041e1c180cd020e052a0aac65f12e9052e012801707020ddc43581190ae2259c2b5895b1d6e157c4ae410786ee0e0445480cb015a009400b8119020e10141fc840103b63b040a581551ebe21d436085a3030505560128017023201dc0bf838d038e4074145909a829702b40ed840107f210140128017023201ec03c814b11fa21a40808e9920e205fc49b859d0305052e0128017023201dc03d8079029605fc79481c720320a540aa41c790ea064c43b81011221055636c909721220d141249092829740bc85c90e321ce0d1414a90dd04924362083c38106ee032c083814b04d623020a5c85f004a005c08c807b029641fc0a790648297217c03d815502964302083c0250702005c1bb8119019601dc03c87bf04d6041c7af8f61205640b40a38886820f0e041bb8107004a005c08c87bf04d6071c7aa819313ea276c2a98886838f009400b81190f7e09ac1fb4107804a005c08c87bf04d2099c13580cb1e9e009400b81190f7e01f403b806d00f23d7c43a85a30b4e3d8481c902b205a3ba402981ab028e21ec4388867038e041c24c819310ed126624c849b250d3d86145828f033a434412890cc9ebf01dc03c901705160a3c839825120dd3d5e82e828f22453d3e1fb85a11e8f19944dc4f2980ee01ec825819b2129264e147828920a92426824828b223922be03e807709991efe03d87bf115e06640cd907e915f1efc03b807b2032065c81e48a9816a01f437f83e500090fde1fb88c09133197c4dc419380fa01e42cf81928db31b6444f83f920d121d644c88a910ce042443a48a982060404484489990be226408288a8913f418480a819920c51b66832838d20c104f636c91fe819b25e44a5813d118a05fc50a889f0b3a167c51689df019a0c4403e807902120cac3d8918d0a9a27ec148850d14b211ac1e28f4e913f25e409e88c502fe28544a580b500fa01dc03c8f5509f213dc4fd850713be227c2a9888b0a9a28b40ea85c107ca29641e28914913f009400b812106f2046a2f0c6c10e2d04f609e88c4897b01dc03d82b08327141c27b414380ee01ec159413d827a050c03b8025002e01ec03c838106ee222c08c89250202405c837828f20e1050e03b8025002e) (ReplayFast.packedGroup 6 0x37dc5b48d0102120c341c787c723d61fbc19691958c1a1472096c30d0daa17d40964993a36e31e43a38993232946de2a68c649ce30edc73840af8b42148c28a86b9015e3d7a8dace030aa23912057c27b04f202ba8b9c54d1a9545ae6e58ddd0aae36da057c4ab00fa12b42d083b3015e1da477951618a9a38028a8c8470e3d44762239115844e135a010c2a70041444e3ca87ec854f1d1c88940af815e024415351138b42179a884c75f1029432e17f9092a117013c15a4f0984020cba782c5270d3a2712757c6471c4500860108015056d3aa610d84d69d4b1f148c34ea187824b1a613c21b09c527de2b1854d13ed005600a8c268d071a0c344827d09691a0e387868305b24a2415a4e9b843612d274bc32f25f204245a04e9584360ad2613c70f05f60ad40f785de802b09ec0c585a109a212b403e8c270b42134438784ab095a0052613c44701a71da4018401580fa114400a804f01a6393a5bec1c903412dde69d8b2f8cb634f216ac1c9223107d60fa82d50509289600c818c939f02c4142802b0319271638b8993853e1a32458c6db0a4d14ce077812089b3155c56b42b785f61a32153c0310373134402780d385f20ad201bc65b139d00862c881790b4212ac256870104ca01f424b828700fe0a9415084c7054e024c048801f132600843858a251c9e255c06a84d70be61adc35485f9210e0adc16c82d50a660d846138e95006e3a5c4e28cf10e9237246e78cb31a72077c33483c5222645ac8a8916d037e034c26c92a2806f2cf44588b7d16ee2cbc33483c522d6432c8a8916d09b206e401b4e979ca61e1c3c086fd25a619646828d130cd2346274ad08b1b95309e6188c7918ee31f4613866925d61946328865881ab3c140dd908b01aa394c3c0865b25a634146884a25944a196c2718a1c804301f438082870e2e1afc80f8e4f1e0a00840ddcdc70cb6372a010c1790d7e407c132908b1e12008408480d58cb62dd2010c01f017e0adc16c82d51076077c7578e971d523a947508e9b1d2a139c02a81bb01aa0082784c01f1e11422e5bc908b1a293c1663a865b18f1393e13c80be93270a84152807f13264424271817904ca444434687491e0a196c5ae8cf31c9e34ea782ccf516be34f4727c30d1c9e327200fc2d71e0a007c05f511198b2196c62d510980fa062c13d803113ae196c27189ce9e5330d464692eb1855264e150899302421a343a48f2899c32d24670908b82120c3472781a49e53077c2ec4f098826103c1c081da932700ac0c585df850a0b6434445d9932617642ef8f090a36422a4c9cf29132645ca858cc351d963232844cc830cb6322a7accc430cb63102794c51b2162176c8444ee78ac6159454a49938bb644523d0c0ed0f4124264c989089357143474341b7837226aa043c1b7010d3b7635b91109db703848844089807202220dac1b51e51239636088e49da30b4478647758e7a3d622c0c5010b010b0e161877489bf015c26f449b8dbe126a4ccc3b513311d9e1e192188ecb0ebc3b3400380061d92767c0710e0201d476e91d71db601cc768924d1d9e4c3477386af0d4e458279ec73f223912661dc849884d3199413448fd8e7623f21c2c3851e793b3604b80491d9946be023822aa35312cc2588507083e121a8d0d18b12d1466612b8688a32f148c35c91caa31701c40398d049d9b00740228ecd0489461627982d9017d4586311864108a9457635683a4a2b701c403a84fb0a0e15fc500514f86360d6289ec86702b5448e36e91fca23b0f4c7985117877a3cc2888c3a7075a0ecc2cd510fa02e113a884c40503bd43ce35b863ca1df1ae41ae50e9862a0ec41d350e78dca14342e48540a1b3172409150d78e7a149a86ac04b0241434652f856714d543362d185249c871b5436586d11c85430607085e8a07b474c23f903ca1771bb429d835c92e3035c4b8509d807e03b40ae811aa137141c29150978d761e4c84ac6010061424e3a4868aa1230f941f183af239516660fa8598a10f3c54142507f8dca1502419c3e110660f7283bc4eb0b1e1742420c0ed0696210234dc69b0f2d40ae02480948f5f154c2ac855f1b991d8e81586f28ea71d8c3a982088f4f169c243422f8f2e08ba0d5c1ab01a21eba3b6d19f0f4e1db283ad29d025d41ce12884b4a0e312347b1506f8b421332833c6ed06c127de77889f6a0cb4784831c6b5090d022614a8088880f1d1c2f643ff880e0ffa82ec05f00b61ad4354854aa0ab1fcc826c74d065d3fce7f98ff5091645727f9c47f08e23fca824c47f092245823b4c05f00b21da482690492015413623e847f2025079e16081e6a0970b0495d504980be40f241fc83f0fd93fde7fa84771fed41161ee8ffca0870edc15a40c381860f1a820c7b3240540f6248849522f540ce36f902d8e8647ca815c6171059407e50e865b144940762fc84b4a0371ad43548546a0331d244ad463f8f660cba31dc63f0d5218ea80bc5a71d69405689e828b229d403e80790d70336410a807c19d032e40da7e1c73b0e2d3ef6363871c9f6b0f0491d4f998f660ca27cbc1b1254504a60948f9903363ef2094c19d032e3e5a093c129024e4a1a7c9c3870f051fc618587f09f2314142a34f8f87c63e3636d8f898e7247ca7c3c14f1f69051e0a38fb48eef1ddc0a6815320cd1dde8408149218504ce11a87770265))))) (q (q (q (ReplayFast.packedGroup 6 0x148c8ca91fb81de14928cac5a70a0e148c8ca818ca3eb15b42ad8deea3cb1ce44585195895612b403e87692161445e22184a0a22303fc5be50b1831609ec2d38e4f0062024422284d0a12705fc68243858dbe0e148eb922d0a8215242888230a0f700ac0168285017a12da663ccc71bb91ede01187b69ddb1af47764f598a1e00c2794c2e107e1384632d8dd6998f196c6ea4c7f8cb6385a5c3c65b1c292e1617d82b496ff12dc2168ea8967f1b4c1e1871e8f6f02ec25b436d885a12da010c02121260dbc1b647638bee1b243b14683a40a20021b7cc3504ca125c3288c7f06de196c3db868319e6375c5ae817f1a0a1f243e587c50dfa1ccc3e9857d1cf615fc6e386950b4a101c32c90cb037a1c6c1f68b768d07194463f836f092e099432d87b7186a07d48eb84ff170e2e1459f830d0d0618ec5bf46838bee1b3c3414b87892e099432d8cc7252234742b18d211a211ede61a81f523ae099424b8dbf16de341c70b8109035a1edc37e863b238e38421b7cc7f0ca2099424b836f170e33d46ef8b5f02fe34143e587331cf6372c690c5a503292e1e3288c7f06de30d40fa91d704ca4a446908b8117122e2c5a08f290c8618ec5c34f29a1962d2474bc3c10fda47d44004d21892e04246638d209ab347ec6494d2189fe475c6938d251a36356441787ed0c8618ec6904d598f660ba48ca8e96998f05fc64991fb1a090dbe61a81f523ae09946858b711b82384c70f810906de387464386430c763862643c1ad246e1fb21b7c30d0e820cac3d892d310020ef41e083c51aaa331c1db82ff06de103a63fcc350e7604b416b8d59106530d627682d924f90db6849802106da19463288285017a12dc549c42d083e47823afc7410ca24c14142465183fa19421b6c1f504ca125c88892910ebe2a4c32d8c3318da2c8c642817f19261fec3ff86fd0e9e471c1c9839525d631fc1de83c10d2e0c2461486eb188219641ac83610e360db44ab811d10ca41ea549cc3518de2c94643817f0ffe1cdc3a790b11e520e4c7ac83bd076e1d2417f8413081e06f41b681a102062a4a643cc3518de4a4c592475f8e7623f4643865b1866320c6368b2318fe05fc27f85f70d92324c3fc87fb0ffe1d7c37e874f062219641c98c290cce445a643cc351902322c6378b25190e05fc32186c923c94a4e0bf8c92a5231d049828741050a00bc941c4b7250313b4342527d850a00bc25b5113a226211293dc1390a911f0618587c1240549e635a86a90a8149861e19203240e1c7a8a8c6cf0cd2471c93086fd077a4542930c4ff0bee1b3c8e3881510321d7c399830924c2324a93bc0f5031d49be3da9202a4d715442a08df6a4d320bc37952659dd212da931c56322c149860bc8f5ea4bb17e492652598392069a74ac2f71d29495636f8540a4a7377c2a68e02a49b1b7431b50b38d7a1c0c35d8f5f0dc20f8a2eed08f216a17748595093a426424a924c2fb0d1547c608491f085ab16bc33482d49f0716cc7c1521f80620c8c90ec5110d7503ee36f846d0a92150435c80fb1ebe0d3c1f152158db6209a909c4ed24230bec3445055a0aa14728e9c8270e76474a762c51102763b1252ec109020a2972849c2fb212548369068e2ea3e307249018a4507e1424e01091f12125483e1ce8526a3e30a9425b841f23e148362d78e1ca1270ecc01084b7004609e403e9093056948062d99156a3ff0fc44b786f2a3ef1d0434651f189a2479e386868ca3b700b40c747f58cb6476c8f38dd71b8e2d743fa8dbea3cf479c72985d916e9479e3c091f91926176470351db9ab62d1c6b28d3b23b635423facc9d0fea39ea8f2cc9323ee1bca8edce7b23b31fd472951d58e76149c8e9c69d0e2d27fe346873b0e8e474c888865b18da31046428b2313fe31d28e9cc5b18de2c946218c79191a27fe27f81c90b5e27fa8dec65b18e944263a482ff0d19424e04880be92d713b484947ef8d7a25aa3efcd05240a4be2096c73b0a5d00862d080210a46048c27d86a30d561ad428a80af025a0a8a341d109238d0a8e2d084ad0e0201f424b82a30d061f7c8de87470e82474c88e87ef0171474e32d91d31baa155c6e351d38cb636d23efc7010b4239c41328cf51bbe36dc69e83c110021b443a7884b05e21c7c6e586670e8e0a7e345829f0e2d1a0e03e9111223a02e4328c1ef09690a8e132873b11fa1c5c293852905460ef4333868323a6196c25a8cf30ca21f7c6e851d3896a44428e7c4590c491a0e62d8cf51b6e376418688010daa1f1c3af85f5096a374a096c021015e168429185150d6a1a8c09186830259471e2fb86690cb11a0e2d084ad0e0201f48db911d017207bc26b84c70d0627128dbd1bd0e8e1d0432d91b7238e154471351c78e821d1c2a691b6a3870f0468e51b79bf246d62b18dea932707bc26b47ef83de135c26386828ca333fc6fa88010bee19423efc30d100217dc36a87de825b008405785a10a46048c1328993025a0cb68df87490e8e1d043f791b5065a2da46808def236e0f043e287d324150cb68e183c110021d3c42582f10659470e2a88d24a37f1a8c8dec5a10e0227128dbcd011c060f0440040b9850a02e401847efa2e63572096c9930d6a1aac35184fb0b423bd439d812c865b1544717412d8b421c0413287170a4e14a415183bd0ce612d4196854d1a2a38ac0968e24865b) (ReplayFast.packedGroup 6 0x1b2480f8669238e205437e91eb108e480c38f83bd1eca158c6545029a0fa423c0cc90289013197413d870d0fea40dc3a486bf1226099424b903b05f6202281dcd3516ae36bc6cc8da70212471c40d87370a9a2df46c28179024540de2fc84b523c2089c20f91bb0961202640490358ac62d42404c8091e13158c6ca480982120ecc364901f0cd2471c40a881b0dfa47ac39b88470e3e0ef440481791ca601fc78482b4a03f158c6cd4f0585fe3ace7388e99952612c2489c7470b3a39ba42bc5870d7e00544898e6f0b3a215a738c4ed0d15244e3a388578cba31442b18c488feb14540c585228b0f44242c347658e921c0c1e791d50a4e162435687648b0f005427483b31226161c42b865b139e196c3308dab21ce1fd242bce711ba638e442b850d0dca49aa738ce710cba35da738c65d1b4215448738d808b0f1cec38186bd0db622c442a8529073a161c75949ff87ae1b9c29349f7989619746404913802a27dc489850d04f2005427489ff0cb6150443386ad0d3a1b7c1f18f5f0b1239bc3a38e618cc23932727d2270a3939366d58ce18ac6365a4ffc9130a1a09e400a84e90a82219c356869d0dbe0f8c7af85891cde1d1c4ff865d16ff38e4512c5631c4927fe6d085631b25244e00a891313ef271c32d89cf8cc235e24e4c557123e372a4e3cd770cba374a489c01507661c0c48988550b3a271c32d86611b0615346cb49c7938e19746fb854d1c49271e6c9854d1b0127163308d3292270054489865b12ca1fd648f87f492cb19846d549598cc22d52489c913123f1d1c2ce85e692271fd4713854d1bf1215e71c85511bed214e32e8da090a31ba431b484f8e060c6c724484d9902198462744e9884a13a425848098a461ae47af47f58ac615446f7865b1bd51e6632d865d16a51d7e32e865b18951c9e27686808ca3475c0168ec5096e14ce05e83e289931e64425403784360ab200ac015076600dc2648f2686df063c40442aba2ba149a01bc3b3002a00dc155836f0752472c352831b1cde1c9c39d83e305de1a22262c4ff0ec50dbe01b836f031d11be32d8e2686df00b490984b685570ecc381874905fe0ab4158896b09920aac25b86a5005a0cb60c783aa806f0ecc00a807d095a12ac2d09197031600dc3b482a79cae008410982ac806f00541d985a1232e062c0bc84ab095a01f48848195054e00dc4e3801e806f0ecc03e832d006e0ecc03e8e5700420ab415881f100fe0e941de865b16ba34ec9058c9d0eb61f4a196c9d7003d0a9e2d083b3032a1c0c42a82a713ee407a153c07d002a12ac2d083b3232e062c256801e85471fb418587aa853f0b7c34541b980fe3272010ce570062024c158401f9cae0ab41588093041600c200ac01f002a194400f8021002a06e41b787f4803f007c2d087010042005424b829f0d7e1d1c4e2429f8d7e06e4132875f1ce20a7c15182a7130a27244ac88a72316393465342a780e201bc15388b301aa2592153c2a70ac6230a153c07100de394c3c092d32316158c4bb42a380e2249c47f890305460f047308780853f39c4038806f04ca1cec47e829f08aa199c2fb865910361cdc3a782a32316227472989588547225c4898ca7120506e6038806f123e22fc4ec897301ab394c726918a803f0a9c01080150b4212ac88481b9003e148c09184fb0d461aac35a8515054646dc27d86a30d6a1aac28a82a300420994196891e803f0994038806f01aa01f44e78a250a66077c00f84c50fea11bc32d89d088df196c45b8a3f132a11bc4b447f58cb6245a262c07100de294c48f88bf13b233844b9846f839204241e090828373168439d81b9237e148a0dcc0150e02168439d807d0956273c00f8f04815f47646494015802a0a9c3db85a504f2101c9098e98802b06e438683a10372131400a8b7f015d06e60578015242612dc216841f252902be057801523ae00842379213037212dc04892ce88df01c403784c9098a40dc81d846f206906e600a87b704f201f490980be815f0054057870d037200b425b83a189da49220dcc015031d02be00a927d0a66442494983a107661c0c010807100de125c909885523aa12dc20f84d1054227fc3fa8a2713b2158c526401584f60ecc381802100fa12b42d080af031606e435f8717002a0a94263809309ae00c482e8851109a15344274015802a02ba0dcc0af0316168425584ad04f60ecc010807d10a600c472780930371214e429865b10ad39be3818e6ea27b44f42a4529f817200828cac6ff0dca1aea83dc6e90c8102e68ca9299186a169c05c84d105421a2205cd195253202e494d807d0f6e46240f78c35098e4a7a05cd195253241ec61a929b0b4e01f4250841f098e02e40f7929f8d0a1c3c5c25299a32a4a6413d807d0f6e4a6c8c491178b4e445a94cc5a70d821c0c1d987170e8e09ec03e91950f6e4a6c8c485a7232a09ec38183b32536215494f9298a54b0434054529f8f6e169c03e84a10a4a107c018810d0cb64a7c950c56d0ae62be294fce270ade2c0a94cd1950e06169c1d9885504f64a6294ec10d00614a6e2d384450126134294cc7b70b4e01f42508525088a107c01880ed0a8647d471792978aaa380294ac4d7054a13428fdc07d23f61282949c1df2523063c059802d096d47ee20f91fb006149f600c818ea46f107c250520581de04628cac5070b4e)) (q (ReplayFast.packedGroup 6 0x2fe400792609bdf4b445fcc7ef1c9a168447e800f25be160c5fc873b0e061afc38b92e91f1a37bc2a78e008df31be44164bf98b421cec38186bf0e2e4ba47c6865f0a9e159c5fc52e98dca4b8e86c83990a4d4b7e007866b0fde39340078c810eca4b8c2d0873b13fe1c0c96f92e9116221541cc852309f6042447e866318362eb42fa87c18dae1f02974c73b0b42198c60f85e725d14b7e08485a10e7627fc96f8d6119a238e490188b10f660ef43e992f307d94b8e2d0873b0e064b8c45888550732148c27d873b13fe23f4084865b0cbe4b3e9678c1317561ec42fb930986161b5c30b52e38e76196c97192e4a6070c1434651cf9da21a2a3f7ce4d0b4206543f751b78bee19a48e747ef9c9a1fbc25591b6a5fb197c5df47ef8fde003c97e9303260f197c6ee5303801e4bf432f90349d03138c25a84471d014bf65f792f58ada2f9a968c00f25a12fc632f8bf0a5733ca4345526d85c21a32930d261255a198c6e9526197d2494e32d8bec9c2338446ef5235a4da1a323f7ce4d09561fbc8dbc741082a4b148b9d2b90d191fbe00787ef0ace2e2458dc65f16351fbe72685a1032a1fba839c65f18452fee839846c973b197c5ce4bc586362f06375835c8fdf003c72685a10fde1afc80c8bfb17824bf45e24bc19c9a16843f786bf2032159c5fd8bc1236e16843a086bf2032060432f9172a36f197c6b54bc1801e39342d086bf20322f343a081810a9a2f025fdd2f50212003c2b38bfb0ac246dc9298741246a1d0432f922f199d48d636983c3240649843d986670fa648d434352538cbe38ba8dbcc0f0e82153c8f986df17e52fee8db925317f54c0636f9228a4a7197c72287410302494a5fdcc230e8215340c08bfaa5eb003c980856125e94c062b08b94a5fb197c6ae52f58cbe31e2978c253207946de718865f182119b62fc86eb236d19ae335865b25e919ae58b8b808357198c60f40e78cda19ac07381aa8fdf1fbc00792f125ef2e0497ac66316314bc63f7800f25db196c58bc65f162d4aee06d86888fdf39340078c812576168497692f10fde04242d092f50cc6308460f8bad0e8249ac0de81c90bda303297ace3b1c7233443a0926b25e706f40e485ed1c491fbe97986630e06307c3f78bcaa5e71c0c71c87ef1ac14bc697786632462307a977d2311c714bb62d092df032a4bae2b189c8a5d3158c60652df8b42158c0ca8e24a577003c7268c8125be196c97581090b424ba432f8c1917564aec93581bd039217b460452eb8cb64ba432f922f182d4ba63a092e58cbe305a96fc00f1c9a4b7c32d85a125c7179c96d52df8e8e4b7632d92db8ac64b6632f8c0899034b5c5cdcb9b0cc6320226dc30509b52e665cc8b9ea5af196c32f8b96a5a32e4432f8c5a9bdf37bc2ce8ef4a59f480c5d54765875e1d927b2ca931ec93936726800f259e2fb43328d78a59f3934007865f0cba2f42966c04701394ace18583289c9b003c95992cd152612c427692c5211e4b3c27692c525021d1c3328e4ca59f4a042b1874718194b3600792b317b93b662158ed8a57f1c3434252b3801e4afc54984b109da4b1495992c78cba4b1a965c3031ce14b1e32f8bdea58b1d0434252b38cbe4aca961d01d0c76091c34452b38cba4a043a392b2a583158c60852bf801e407a95dc703178e305c3f7c3af0fdd46d62a891b4a56b158c71452b38ac62f5a958c65f0cba2e3a957c1bd080d4ab632d865f17d149f632e8b56a4df407c5ee51d3875e0c6c1e583a69b3f1bac8a74bdd9b3e198c3308bdc9b3f30543328d9ea11f307c3328daaa0fb1d04940501f8cba196c32f8bd8989f38944e4c6631819247e5cd8665189d008e0238096801f0ecc381807d002a003c48f874110aa16241d491cb0636272490a84b10046395c34649c9a4fa44241f1491f923e0ecc00a800f24fa13a438189c923a641f480f865d1aea155c8738d709393247c1d98015001e49f493784e92212423c6ee89c922ba36da847c015123e003c1d9803725550fbe3a68751076607241f783f106120b848478328a557197432d8d76a5530bec15652a785c20ab26f7c5510ac6439c6f751d380fa16748e984b10046395c1588b37080d4a568cb92938ac647528dbc23f0c794576433915c923f247c1d9800f236d45762a083e322b946de01b91b6a4fb02c405e82ef09620ac400e8096a4df1ae42c883aa806f0bec01b526b878649ba913c669167d0fbe39b875103920ecc1d583a502f20ef464e83ef00fe0b8415851b7802a46dc8ea91d99c4a19846cb51d58cba196c6c951b7802a46dc2b191bf92ca38e24acc959170127164e28d60a36f00542b191978cba196c6d0516b8cba196c697508f84020ab20f9c42d0b0e12c400d81f30166025c159505d84f20c6c8594587885a180a007c0150b0e4174007507da1ce45aa820c1090ac60fac66790410fa5417617d873b1ce212c481dc42d110d3d9694084b0801f00542c38f09001e1afc4898f651bba40d62b68dca9ecb3d9480fc65d1af53d9632e856d1ae93c263a082b6801f161c00785670d7e244c782c5611c5d3ace2b18b7890af12c42768688908f098c404c9710569003e2c386bf1226005442b88091cde162432e827b04f23c1424b8eb305c20a7480e800f206a2d5a007c265108e34d46d78d991b4e07248e3800f1035211e784810904ca) (q (ReplayFast.packedGroup 6 0x12dc27680bd1b82475c69e89d70e8e1cec6e58ddf0b5e2fe465b83e3078620fc8b4861d22d92fe62b8855715ba49ec6db47f98b5e1fe44228e7b17e348ec0bc8e8c802b03ec0eb8dd3002a198c5f64015802a1efe00780fb03ae35e4122841f085a19848f08dd283af003c3df81d7152612dc4b5c30312d5264e4c9827e97371ab431e47bf8f7e1cec00789d70f7e03ec0078b9b002a4ab2426c73b250221325cdc73b250212ca3abc7570de51efe00781d70f7e1d1c4eb47bf801e075c4e48b170f7d2dfe32f8bee962f475c2fc92c323c213b421f84b68f7f2c5c07d800f23ae125c00a8a9313ae12dc38780bd0cbe2f9c5f58be50b5e16a442187ad1026460c3df91c717c613ec132915c962f03ec00a8bf093932a4c122488787c60e921d0c667070b0b8434541d78cb6075a155c31b0759075e07d92ab0cbe00545f440fb801e03ec39d89d701f61cec00787b700fa075c458921507b22fe405f41d781f61cec1c28c4d01f60e1400a81d705560e8497d8bca8743075c1c2801516fe06ac00780fb03ae0e1400a8b9b23ae0e8425b842b20fe2dfc93189c887431cec4ff84ed104e39c409686e505c20ef4931904116f10e160eb800f01f61cec1d08bdc83af03ec39d800f13ae075a155c73b001e0f3c155852f002a2c5a0ebc1d701f60e142d28ef489fb13fc27e8de683af221c0eb4b1789da12ca443c00f01f61cec4eb41d781f61cec4ff88fd001e475c1c2801503ae1b6c90a84b7110e2c5c96b4bf9860a47da58bc65b162e197c0848bf509fa4b3a443c42b0a81213625b841f005e1cec3db807d025a14a41ec86ad04fe02fc948868b2396036c38a84d085571cec1d783cf0a5e0aac276867b109a12da1c2c00f01f61cec2598e7105f6407a07dc887001e37bc1c280fb25ee003c5fc8887801e367c3a389d7070a367c4438747189a2f72443c8871b3f0e1407d8d9e932717f44c94d9f96f2158c5c44385870a03ec0078d9f25da37be549907d096d367e1c2800f17f3005458dd07d09650e1600783850e8e275c1c28b1b0e8e313480f4bf38cb62e0a5e6c65d18a12c6e1c28887801e00544434b1585f6081a511c04f08a1221e3a383a1874212ca1c2c0fb070a2c6c2b1865f162917661de8a228b5319a4367871c870b075c00780152076091216ac23f1b3d075e0eb92dd0ca10a7632f8c0483af005494a40fb801e0a7407d8a93096e13b496292810e8e159c78240fb81f60a7400782d50b522f740eb85d90cc630342a6838517ed17662ec8e24909b00bc13f45d98a9a0e146fb45a98b52075c5ee45a996fe4bac0d542d5853a003c07d8b9b0b52176483e84b708561bbc08491d705aa21343318bcb021230340e4854d24d62fdc4338bac909b21346b042d5a0fa0b54259484da5de38946688765839249aa2ecc5d90e37307c3318e388bb32f742ec8d2125d517666908a248b5338ec3318c2081f7003c00a8245085a221c00783b3002a091401684b3017a13b4865836f053a0074090818f083e10b421580b323ae1c0c3b2884d02122f342d487471ce20b848df90b301f641741ce85d917e610ec85490a70e3642825f9ccad1a6636347c18d828bb3384c6b08df71f0633422d4c5a903be21542ec8e2e979b003c14e8015096613b488c86ef1cc228923b2ce3b0cc236b216ac5a517f2101a14ec00f053a005416a874903ae1d944eb865f0e92196c5f992e48ecb075c3a489d725b9075e1d7874900fa16940eb9019080e02f44b586a507fa47bc1d2818f005609fa2eec27f07490b5614e8015001e475c2ee8765152612dc05984ed20fa4a04961874703be41cc32f8c1d181e301416a8bcc8ecb177414e8015001e1d942d284070ca22fe683e84b717f226ba3b2c7650cb64b9432f8bf3981215340c08bf48ecb1d04328c65b25c9177614e8015001e196c2ee84ed096e007454992db0b4a26bc78f84068bbb003c8eb8765053a005432d8def152612dc05e80b325024b0c387874722a2197c0ef810923ae4a0c334902904fe0dbc19191cb074a03bc07a8651215642d483585dd0a6a2fca814c01b0056048404a818f20514a0e2b18c0aa2a3197c9604def9bde4542926c31b031e472a8a8cc4d25b537be3a392da9b3b158c604429d801e091414e8a93203d0a760078245083e10b401684b309da02f48eb84970766432c1b782650cb637bc9418e71053a135c8cb924d1c9a19746c591511b394a0e3a387410cba15846cc4def896613b4122841f085a37bc88cc7470d09393632d865d1b4537be8f0929283af12dc00e85a5135e075c04a4c538d3a1a8431b4727a46a1c9a5fcc01d1e3d1d9600787650fde00545fc4c4d8b4a179a5fcc74917334b5c4ebca9325051fbe3a492cb09650dbe0c7836e8ecb003c3b2801523ae197c96b8b9f171a2e4c54984b7016613b494092c30e8e2e645ca81df039216bc88c4765a3ae125c2598245017a13b4016818f0cba1d7c9588c53188e4b0c1d98c4d22a209941b7c36f0751003e381807d001e393425684ab0b421fd43f7873b13fe1d945fc8def25a21afc38b92e925be275c69e8cb71b6e156c9798ddca5bf4bf447e858300fa197c96f52f391623a0434683bd04020b843f852df8ed21cec38186bf0e2e23f45898beb17c611642ad8bef11623a0434683991da2435452885ed201e42140e48be6a5a3) (ReplayFast.packedGroup 6 0x213a05dc00f0b3e065405d41bf8386068205dc00f0d82167c05d87411cde06fc00f8f6517b906fe05d800f0b3e141c291870310aa0e648f284ab0e82105442640bb801e167c3609019001e007c0df859f0d8202ec39d8f651cde2f7205dc01f001e06fc2cf87f503c625fc8df83b309d2167c28387f50d821c0c03e91d90aae3b54250804d083e12c405d80bd016646ec766827b05660ac48ae8d3523720b845b48d4b1bee37f43628643092d25fe007801f0b3e1fd40df8bdd03c7167c03e81e3083e11242588769006202cc76689c9076625fa4e4d08f0ada0b22263cd330cca2f2a164cd970cca30320f1c07d152612c405d89c901f6138a0dfc00f0b3e141c291801f0d8206fc39d8a391cde078c153c2c9189d078e35481c5888647820dfc01f001e141c2cf85230ed212ac25687f500fa0a9c0df81c5098e078c164c56d0e35078e1d98e5721620ac20e2cb51001d06fe48985070b3e1da46ae8e311c5e31e47128b790c92128436386f3105a1ef48c6882f1016289c25584ad0a0e1b04381807d08621114263803103c60c845cc8e2b0ebe333c1858bf9167e1d9c8ef81bf038a139c164877c973317d4307866304022e6460642a78a0e167c3b48443054e226424384d1008a025405880db0d021a22657c66317952e763818d7c97330ecc85882b2939300c42fe91e0803f003c00f874113922c6e2d185e693932724007801f16362df62d3907d096e10ac91b49c9801e167c00f8507246e272483e84b09393003c2cf801f0a0e1d043608e6f16fa196c32f84151812160c92a855517e921368b98e7e872f04040e0926a803f003c4c9801e86df1ab4413401f803e0e5c1b782451526465a1cbc01f001e0e5c3f7d2990b4e0cb46d4439786de2e7400f836f001e0e5c360873b0b4e39bc4eb86508ebf1bac30086ba872f196c00f836f001e0e5c94c832d195e0ecc48985a7090e03fc6cc884d1c7a389c6b18b830eca334a1cbc00f12260dbc00f884f25c90dbe00f836f072e27243af436f872e007c00786c10b4e0dbc39d8e6f17310dbe0078913003e3704015802f096e02f43f783b304f60dba6f7c59907492e7e32f8b9e9b83003c00f87ef2532169c03e87b7253646246d4ccaf0941366618d924d01de472a50ed1cb074e0b5c13f47ef801e244c1cb801f109e4b5a1cbc01f001e0e5c3f789138d82169c80c4397801e264c48983971439244e32d89129b2b093c344432d8d72142c1964913801e007c48985a7072e1b046ca873b1cde275c9764d95803e0e5c2b6800f16ea22cc427929f109935f618d88e49a6b1c0c0158321212e0e9437583e2872f196c1cb4579831e0eb21cbc01f001e0e5c25985790489264e2d181948af3107c21584ed257e128224bc1c923fd0e5e8eb800f0d82125c2d383971cde1d1c39d9299109a264c657856d1c0e15e441787ed1957123c244847d22dd15e63d68cab09f614142bc85b31bd532be1d984c71e4d32ae3d9875b0b4e1344243807f01fe0cac0d2830902f20eaa4c9c56d1c5121361d98036872f003c2d386c10e06244c4c9873b13ae1c5c32f8c090aae21345fa84ed0dca12dc29383971dd1264e0078913109e197c2b68c0892d7156c6f549138b4e0652427c5a713ae110c549870f09a212dc05e80b31326025400c836e803f003c360859f2032007a2ecc04d089d007e00785070b3e148c0bc87f5003e213c6558195258e49f46be85d90cba34d22ecc6c11cde1cec4b583b3092e244c3c387810dfa463432e8daf1b4e19a48e38b3f1e0609942ec8cae9afb19746cc4cab801e2df400f4ca98bfa083c25a42a7876642c4153484f803e003c4278b7d88862d46283859f094128e6381873b1afa149a50ec65d0ada2d42427c84f003d25fe109827b0565213e00785070b3e148c32e865f143a25fc5de83b30942112420f91fb0962084c13d80b3109d287632f865d001e167c0ca8a1d0ada2f5a50ec65d001e167c3fa86c1092e0ecc737896b0e7628742b68d9b1b2a28e432386f2947319a432e882f105a204c8c691c7167e3c0c13285d91951287636386c91b5125ae80e8213206d244e5be80ff090e46a4224841f237600862fe82130969007e32d801f00424b920f9c6e90d7502e61b882d48043007c007859f0cb6197c2b681951811007e00f81f3095612b4007859f0d82244c283852302f21fd405c80210cb6358a010c46f17e601f432d81c9076628e472b802105620c8403f83a5193a0ef4397921a803f07cc00780b9003d1e6618d83d50749007e2cf86c1095612b448987f50ada196c1d9807d143a007a0f9d1970ebe003c0f9916b001e1b04489896b0cb61e6465591d49b3f03fc76a4cab83922fe4626c65d19552fe62cf8507244249aa4b5c00f0b3e1b04737873b1c9907ce8b5859f0d8239bc39d89131c9a07cc8ea484f9d9a0aca0f9c65b03e50fbe375909683e7167c283852302f21fd43cc831b0b3e1b041d985070e0601f40e481f30dd6213c35d84b10c0202ec05980311d9a03ec15a82e107e21f4c3ad922283e70c6c1d9870312d60e941f781f3077a212c47282f1162f19746c0496b86361c0c13d858711ca19743dfc5571b01075e0e4878c81f7167c2838015809e012c243400f801e03ec0eb80150f7e37bc6ee47bf801e005454984b712d603ec0eb800f0f7e005458b8dd91526)))) (q (q (ReplayFast.packedGroup 6 0x151c9888544a6e70c1412d537182760d729b7c35b04920d829b6c72324394d76128935ca6d704d41ae536982723a1c35c8ec290a3118c33a8850a6cf0bcc33b86889f03111c7c053658dd608fc3db409981ae02629b1c5fb08824782400c26b10014d8627184b50bf611329afc4491f014a169428004a6bb0d5c12384b526b71adc354835aa6b30d741ad823b07c14d5e32f8be2a6ab18c435d535389fe14729a8c5ab0bd52a5e1e08a96a69f1bb409c8546a69b40742fc823f269608843f5534b8dd618f29a4c1f50c7219dc1425321863e495a6b7d3211add09f613e85de885f143c21750a786364bfa721c6ed214d37fe7218dfe85df0acc15a82ef05093ebe1898e489a6f159c69b41238b7a048a0a3c7771f92051c7d753478cba2ef29a2c28907d54d0e2208509090d4d06332865f19d54cfe332865f1a654cf603c807b23954cee67186889213242489c904f052a446a996c07d26594ce63878686a66f1c0499b4ba187860f045d053378e46237283ec6ab20f94b3e31d92cf0811237628688dca66b033c27c5333809e4782998c1ef05054cbe18a833a9bcf03d41184d859bce3614700532d883e00c2995c56d0ace33c2994c2d705094c9e64c8004a63b04fc1ae4e4d8ada3932858c6bf263a1afc90e90b08f6b1ed4194532585be1a02988c4ef08cd308e9888c22a6471b4c75d53219a520efc66d531f87820fb298ec31311b94c6e79c8688a63304dc0b7478ba5661e2c75d4ca38dd61c8c35d4c9b9936328a98bc3bf04d633620bbc17702d934d62b68d34a62702c41f053119c8a09ac694521d8dda4872781c4b50d6e0ce26b4c317063200c2391c31d0e45348e607856117dd338e05880b30d011c8e18f80308e3b1c7439186cf1a460f046b44ca399c60f146514e2b9e0638ac2b78dcca61b1f5419f831700614c2e3768511063e1aea766c5671d99152609c8e870a92143c23352ff8dda48fa97dc13906ad4bde35c835899230f041e18c90a5e739c469f85611abd39c62b38e70a11f0f041c74ae5877e2ae2571cae315de16cc5724aed8ac2423a2d6caf70b5a2bb2977d1550aee43c264dc3c30782326a975c0f101e61aea341d2f907821a0a96cc30d061632526ffc6c91bfd322637987ed1911444e8898fbc879b0f3405f52cba5b215442b58ae8a58f4b2c2b492c6a5d346b44d784a923654b962d585e8a5bf159c2b98a76a5bb159c2b98ad6a5b7156c2b98a78a5b336dc2af8adc97c7159c2ad8be2a5a3159c2ad8db69a6f156c69b52cf8dd218e2965cdb90aba2b7a963c54f15d54b0e1188546a5831d0c91752bf81620f8a958c23706b94abe20e84689ceb0984780825a9b0b12746c2437786ee39d2956d23706714a7e1e183eaa537171447e52999efe1c7a264c3c309922cfa816c6dd20594a5605985d4a52716ac957529187b219ec2954b7d87b22df41d247598b561d62941c5571b692f563308bd4a4fb19846234bf9a1522fe293dc74905ea105a931c6e90d7642562ff9094a0d7180483552558ebe00c22bdc5b30af5494e21e848697e313fc2bdc82f105a1eb48c68bf10af549361b5923b8e924bfa579c65b15e548de106821d0061488e1c08e74a0cf1bb483352218a1e392290dc65f1ac1485e60b865f1c71485639d86730d09484e331865b183d1db615c876ca3ff0c1434451ef8cc6494a8efc56b0aa22b928ecc3ed1a7d47563c5832aa29f4b647124def863637bc8a747c38da214042d987c30e4146a61918a1ca3070e1c37b516d8ece481c9594ae38b5e16c45714f138e063c4c50e516b86ea11b28b4d217148b2914195515d89da3b6425b515186fa1e42865c5450a8e13bc2e850b584a612d22cdc7030b3542ce05985d2a163143c10a50ab8a1e4652854c4eb0965429e28786baa143197c6e550978a9e15a4572508f8aaa15bc56b4881a39622041d3507f89d612c283ec50d0f6d41ce33c8684a0d708e431e506786e248fa82ec1cb07e141063728b78a077197c5d25037a06e199432e8beca06f35e432f8bd0923f4ac448f50298272419a80fc01b005e11326c8c04304b91fbe35f85f91b210b263f782c89f0308842714f65887e135a781c5691c553b362b68dce853b0a7470e4e8d86161b341a34e718ada34e2644c6c919112dfe5bf8ddc9cc3398463d856118b939862b6856718ad39362b38cb29c572bf42b08ade9bfb38ac2b0856d1bf938c662783a49c5738c42b38e2a9c6336cc2ad8dcc9c57153c6f84dfd8aaa36e26e0c56f0aaa2a32634cdc118e616b46344dc18b6216bc62f4da9874e0ea403d8c4e9b3301e403d83a89afb14148ca4d358ae6156c5724c4f86420c8c0184bf9a3ae08c42a54bdd879e10425ccc2cd04fd2df616c852a8b370e942cd86ba96f31cfc1e7852694731afc38183210bfa1aea4ebc9d70cba197c5f049d7984219946d649c9849211b24c9d2c7211d25fe375823f0bf218e2427cf810e3d21362fe85f91e8d1fbe32f865d17ad1ede31e863909e21062321c31b07ae0e9a1ccc7d307e1078e37190968177107c122401f8a0a4952007c00f1326078c00f80bb242612ca196ccd10cc232b200fc0bb03c6091400f8a9317b90a9e6c186611bed078e00780bb0fde078c00f800f01762df415341e38176275c39d80bb001e169c22181e3253612843db807d065a09ec8c441e39226) (q (ReplayFast.packedGroup 6 0x1a9411d817c904f1e6c41383711ea1209e5b58769104d2dae3528713016a4cf41ee4827a7761c2c41388030d09209e66387110e16179a16ec2dd18cd0b7e458878e85bb1af43608b6a85b31b3472f41638b96209a043c1450e160bcc34382d905ba0b7c7978f1904c23d7404381631d8d080e36186bd0d82398435f8d2304064f2e6ea85611c4d331e36086bf198e4f2c9dec5672779331e36186bd0d8239846638dcd02122dea663c5610d7a1afc3608cc6a7971b049e4c65b20694f1e3858685246a016c34e86a3236202fc2788540a77b15b46e34ebf9d7e21d49de479b88fa123c24a84890d7e1b047b38e6d1ee6010c3cd53c58d7e1b043cd4cf785e61a1a65cc6bd0d8232e46f083c519ed4f0e35e86c10d86317456f810116c14f065b08105164d21d636086c310e931463308c50a77f19ec34353bd80b630b29ddc70b2605016e34e86a300b6017c2a353b9a67a032a75fc6bd0d821b0c75f8c6716d736e40848b6aa54f0bcc11d82609d7f159c35f870b0d8236d434682fb23dd30b6388870b185933b60298684985b081c75f8ebc967315ac5734aff83a617c2571c6c10d8630b459c810919d916b657185ad15fd0e8e1d185ef0b353a9675287d28b170efc8c383eb04ca4a9a215c42b0b1612da16ac3d705a94ede13d83aa8fd3006c3f4536da3fe02fa821c22520390b4e10d904280af4db4018405389e60b4a028c05100a6015c7dc52a58a0e0c6c0c592a4a76b14149a753938d821c049c94fbd8b5e3ef204cc715056100f601e8098a7674c9c20f8004a5ef141474351819d6e168c818c04d09411d4e1e28311071d06760ce8753206120861b28820833b06748185129a2a6188489451798d564bda876c07300e243b289bc6e920d64e84018513585b20a12899c36b047e096a7bfcf7f0f194216810913522ee188c8c05021a04244cc30e9136a043188430f917883334084842819920f140c681f819720611d4e0cd90d2811328f447a8203124900e601c82950ea602227c3c1591f0d4ec60158118a75f00a422753ada5d604622f0c5a30bc14a7680685772011418600c929c87230c441c84fa9a0c205347d453a380e601c4817529d805a113a8f9c0df0d191df6017802d064a1e4a008c5a30e9606f42f8400b801600443be51d5876e0bdc1564ebb876e0e0491d4be18b3a170429145bf8b7e179a588d39b16212f5e2cf90d882eb04e40ba4bb3822a0d025d2c6730c6d236e97c8bb291b323645e98ba50ab62f7a46ccba517be19243238bd917b6226480e8ca90442236446d85670ae615b45e88a7517ae110494e8eb6977b013c1154ba59d762f4c8198bd70f064e8c5c7838706e60e0c53a8ba5177a0c2c7c68be1078645a40808b109d771e0c75d8bd1070e154c53a4ebb8f064e8c5c793ad17ae1d0c8f98f8d0d561b143708be1219a2e9407f830b070e0e0c53a8bbd0256475475d53ad8f064e8c5c78f8d17c248c45d2830b070e0e0c53a8bbd02560f0c45a53ab8cea18e29d1d3a317be1d049d18bdf06fa468a411c37d043e4ea419c870f104612d29d4c6b709694e8e9d1864717b54e7e1bd939ea74f35a4018810b06754e961d8833e86d31b841b453a384ce49ba1b4c3690ded4e862ff84610c794e7e10f8ca9045212d419e8423009a042c018442d8d6a148c27b842d20fd3c867908720a73b1ae4356854494fb4e7453e856314ed303e5f78c0f0aca2a0a9cec5710ad62f9a7d7c6c31f5d49fe38a8524a32f0ed48cb51bf8a22151a1b1c3632465465e1b1882088270edc17f874908251d861888c9d077e1e0496983908807013c99640f580b636a407a803084eb465c8df40c983b607642d284028117106c26e805700ea06c413a927f01924af43b084a3233e05fc045509b8b3e426a862c73b0a4d22d636888b505e13fe67bf931e9f0b43147c28ff8a73704249015399861a0e429cbc5a70941185e1868616a72b167c27253938b3e1c5a9c8c73b1e614e3e18883bf068d4e361dc831306ce0cea74ac3b71d292f7639f8bdca5231cec9484377876a0dda044c0c70111048e2ce8122a65f0ec4997538b8b4628a20d9c6e10e8645aa093c053024d06a60d481b293df1d2c4f7439985323c5c1cc42fd85f6085c13142ed85fa0bb405f53879e9e051a9bfc73d0b3a4dfa9c2c03f00d526d61dc89b4a6fb1b8c33f852aa47b04240d651cf87721c5a733c04d08991cae395873d0d091cae3958f8d19ad1cae733881f0e561cf42f885a326f9399e395872d0bd1330691e8b7da3da06b24a2c52b05b22df41d480f9031d1cae395873d0bce4e1c39e93850b8e4e1c39e8947128a33048e7852a99831cac5148cc1128e251445881d31ccd4e1e36d8cd70dca4e1a9c4c0ff21994e1e2ad8cc09cbf397c37953838e7a1bfc38b4e678abe2a92458c6791ccd1cae2f1873d11624e1c413872b0d0922c62f185a3196e4e0c39e8947128a14bc4588cd70ad62a940e98679017d4e1e2f185a3196e4e0c4a38945017e074c5529387198215ac9808cd6a70f154c65b5385a3e6335a9c1c73d27060a7e168829ea7071cf433d852ea7031cf437f894085a70b4c786537f8b8217b25eec3af17b92916522931ea2e745cc342537d996e154466042678bf2099a81ac56720694dee2d79218899f01dc03e84cea6f301e403e84f6a6ef04ec80d53758276) (ReplayFast.packedGroup 6 0xa2c1478fd0801b079c03e807700da01ec03c8ed301021e2c42c894b149e268c3e387dd019625e434183bf1f8a3f9c7d28fff1fda3edc136826b04de031c26e841b036203ac045800d250e12743bf8083030d1f7603b807b10c61f7447a901d04923f947d1828b1fd51f1e52789a3129602d40138a4700ba1e5c4bc88630e891e5e34183bf0c423f6a3c5cf8d03ce02dc05a85350d021d0434344a3816a02dc340802700ba128c70845358e8214d21a2c3450946290a341c07b00f23fa43cb8fc68947188425145358bf21b7431e89c920390a5612e901d00b9020629a8741010206d676e879081033b8c77387c7078206d4143829510461a0c49a820101023a82341c07700f62422040c6d3078201f403b806d04020954125916d0f161a0c8a9905722aa44a4040429580ee01ec4a3826b209e44e414a911b04aa44ea0dacee31dce1d043e383c1038e06d424d8edd08d906d6056807d002e01e40da88e100d60e1c97791568f8f253c3e381c711f11f1e1df8a5500ee01ec1359187209e44e43e3829523d6446c959821f12513b9e3a08ee31dce24b405a80271dba1e44236897d0dba0f0c02e912912d93b9e03d8079075a0ea435686b70e1e11b412a84b49dc73b4c4cf81c71e913b7612a8ed69da701dc03d84531e660312763c24b203914d65278745038f01dc03d81c683cf14d40f34ebf87660ac2702c3cf05ee03125cdc0b5173514d629a8ee2973703141ee47e18d5a43ca3eec63b00f601e41d68edd173514d63a091a31c0a466224dc07d00f21aac24d859d09ed137e03d807907ae0aaa253c0b5016e1a02251c0b5016e1a04251438d871a254c49683c312f9128e05a802700ba01f47ef807b094e3f8430e8a42868b032c05a802700ba02dc03d8681068a128c25386211286292c1e2896c894f3f5432a8fe089473f9c32a9000868b02d4013805d00fa3ffc7dd8fdf20420d144a141e788fa079a0dac0b70ba240cc2ea41278e1a0602040c1b101d6106c26e85350aee06dc26f84a70fba1f849468f37238206d40c384a3025e09b413780810106049a67dd31711f127c617d82ae93db0f0c7f849c380ee01ec22980c5076e270a229c07b00f2114a46fc3b719f521fe11f863d0d6e0d62431c07b00f20ecc1d44453875e0ea2161c07b00f20ec476942919f3e3f3c14a8fe283cf0a440f382c30ce6114a3cbc38d1ff90b0e1618a4e88a701ec7f4807d2012404432a8a4e858701f48048a3d1d8e10044de8453086e400a0f3c6dd0dee1b7403d8fe900ee448c1c3837d06e6079c126824910fe3fbc1578fd30512218a0f3c61b00f23f1c03d8fe9016a005c0138fdd0c7a07a482586b70f2e4af40f38fd304560a1c1d582c32089079e03d8fe903d201e47e380771f4e02d414781e705860e2c822487f804a0dcc1c382311f7201ec7f480ad00ee09341248fef055e3f4c14488d10256237c819814f03c23f2a148c9f11dc6191475f80791f8e02d403e8025004e0e0c1c3837310fe08c402e893f1f723f741a2812b0c3e3ff44f6901107c60a443d4929d140d3b8e527865b1479114e0148017137a114c24e819314293b1e52c8a3d05ce02dc03e8029002e01e45168ec7019e17442d08193137a114c4ef843b20053b1e03c8fc700fa403494e85b1142a27ec286846a9d7f1e4437b80b7016a009c370868100ba3846808861f1fb927c652380250e8248c44a18ff5070e220c1188fb9025606044f84e05816e02d47c684150d01378603d8fe900fa40248088655149e49745214cf78e1e0ada663c02f005a0c9265cc23f05f6096c12e83711e9e32463f382b4991f169c22190631d4d319e0168513031a2aba5f9c3b316d609ec7184b6b8062062c6d44ae38892445242dc2b301b6025a413c5fd04263a9a3cdc3b9042e0ab23b8c3c125324c7a2f5ce730a37146c7c540dd81ba3c022dfc70b0d19146e23d8f7883d7202c7cc86970c1d07960f281eb06510b7636692c92565016e02d88750d821b0c42d851b05ba4f0c2b885bf020230b45ad45bf8d821b0c42d8875185a315a28dc05b0d821b0c42d88750d7a16fc5458ee70a3516fe02d85bf02124f0c36085eb0e3b15b456c45eb80b63afa2dfc6c10d7a434228dcc2d151d0b7635e86c30ad604140818b26810f024415a405b8e26331c02d81d52445016e663879b27761c4434e870b0d46209c16e805b0a361a7c05f85bf0a8a17ac0b080868d3f1c4438585c30bcd146e35f86a50e261a7c360807900f6005c01484511eda3b8c7978f5d0a360e343b845bf85ba331c2d585bf104e207c3cd86bf0d7a2dac57186670cee324463381bd0e3a2fcc5c4471d8d7e1af43618c8f0e3a212c3a890890d7a1b040848cb923b1323e35e86c10d86323c0848de099231afc360856722263842633c7110e1617c2571c70b19ed16fe16e805b104e331c9dd86a50e261c2c99e83a7074a16fc2e180bf1e6a499a2dfc7110d3a1b0c3518545026e063c00784e485bb209c16e8cc70d4a1c4c1d38769074a4cf49dd87110e16179c388870b15c602fc2df84f3031e1a2c0158f6e95c71c2c98242dd8d7a1b0c16e882727761afc34e870b0ed22b8c702852b1162319c32d89ec95c71b0469b882719220dc479f83c115c532463608d370f3632447ae4e058d7a1b047028e618ace36ea633c6bd0d824b447004b6b8d3a))) (q (ReplayFast.packedGroup 6 0x782094c0b501060314013805d001a018412f821f042e0522045c0b505860f74013805d016e01f403d807906fa1e4412f8159042e079c3a0846d0dbe126c2ea8681210a022c8988577025223820dac0b501060b0c1f383dd018a009c02e800d00c2291c4a1837d077e097c144821711da09ac52140c5810603140c4c37d0b2905660ac8f3b1261056613683bf129d031604182c3001a25e40ac894b031218ec0da826f018a23d45cd89a3077e293c135828980f612048a1426f80ee01ec10b89b5049a0aba0dac6ad0d6e18da0c4c08302b20b0c03b807b130e252c4bc80c511ea268c3338673149e2964135875314d22cfa0acc365062626d4133814882a70bec3f384bc8293140c47a4083801a052404187e7097a054a0abd2d31001054e00686d9029305640ab923103120e1c0da80b5015a07647c78017004a0464118807904de3e34144828b0292054c85b428b911e0f0c434428980f242f449d814910bd09be03c848120f106d6012923103120e1c118815702b201844378905015a009400b80790232076445181011f5241b20c4d23102ae056405a80790f2206241f181b512a6269c49883c521e106d62ca8159016a48c43c883e30312055c03080b700f6009c03c805d04c2097c1708201036a0bec340808b03ce09b467d897c84db0f041e1892c83cf43dc31090de836b246c0f38a4a82af05640ab8f75070e06d491889a70312254c05a83e1016e24c437b83c50dbe126c2ea898b2402263a0dac0b502ae3dd40ac838703120f8405b81b504da24041e086f70dbe126c2ea890d24022442136c1b502ae018491880b51eea05641c3818907c202dc03e807b004e1bdc36e86df0936017434085d504c2097c170820103ce022c810838d0fe244c42bb893683cf25b44a183c10fe106d60ac81571eea0e1c0da8189816a01ec03c818907c60eb41d486ad0e1e11b20c4c07b00f2062415541b5870e3dd40ac80b507c248c44be894f077e12048a941b1861a29120abc159015a07640ab4159816a01ec03c922d23fa270c35686db2121055e00b8025023205640ab81e682b3005c0128119016a3e340f381b502b2232445192310462226c1f183c30361056603b802500f205440ac889f21020dcc11841e79f1a02d403b807910be223c918859310d20f8c43783c3057906d6012922d070608c43bb41b180ee24548419069029a217a0c4c6e1016a1e4423683e10e1e031a0b5c61f0c421dc40a690c880a31204897400d801a48c4028412992c609ac50840c786364cf2045c0c70c3e1874892405183ce022c0e38051016e02d45278a4711ea04a40b5897904d6062434081998e761a320b5c051011605ac006418992f2268c05a807b0d0e1cec52c83e10cd20f048a3416b816e01ec03c82ab0636137c9929339239504a60459242818f452c310912681170034918808385f61b62040c07b00f20c6c1d54051801a19b40f3400d83ce0034028808104a64072040c30301024074123808a810340742db82510a6a252c4d189ed14b1014600681e7016a01dc03d802700ba0144040808302522e6c0b580c704a206240d88199036a0a3c46888d30f2e235a0dacfd30c423f320cccfe90c423f520c4cb9b00f625b44a1899b148623b413583bf1fcd05ae04081291736079c0068051016e02d434084a3068a3782094c1e7001a020c028807b00f204a43e383ad0e821ab435b8bfa8253079c05680b50102003404182c300a2009c02e8077004a005c03c83e3018e09440b58f75023207640c4899b117a220c09481c11f55062603b807b00f206c40cc86211fd23f4c0c48fb0833301dc03d80791faa3f347d68189851e04a4449416b81021b62063c1e7001a014405a802700ba1e445238fd90c423fd2041c1e7001a0204028807b00f2270c06283f51c0a020c8e5408185f60032028c07700f601e40288e951d36086c12b86b70d520acc1d5870f08da0202028c25304ae0c0c25a86b70d52014437b8081816a0f74013805d1296268c4bc8a47077e44a2028c0b500f601e41d683e30f221b62006c1e7016a01ec03c800d010209b4063805102d60f3c84886ad23fa1b620b5c26d018e0b0c1de80b507c605ac39c81b482d702d4013805d00ee01ec4a5892511ea291c36b830b02d6080412a92b30f621ef41a38621202a41620b5c0ad00ee005c03c825b00d605a40b5847d118a061e8078198818f01dc03d8ebe80a3079c006808104da061c161838b016a009c02e83bd038e097410080c71296249447a8a470dae0c2c95981890f620b8c3de884900a1031e7c680c680a301dc0c4805103633e9c3108f9c83133fbc3108fd680a3014403e806d00f601e40c486211faa3f7c7df8fb305160ae426e8f968313014403e807b00f240247f48fc71fba3ee416081e9051606c407588f1233e1db43d2849f0efe0622136c0b500ee0f741698b9a830f02d4013808100ba00341de81e700ee01ec16180c7079e24c4482899b06161b5c0e3825d11ae080419487b10f7a0d1c3108fe91f4e0a2c7f740c78102003405a807b00f20f8c848808389461ab48fe8a46810300340f380b50106022c0e38ec70102490c1f1408197360f3c4d188d70f220924040408b816a01ec03c8f710fc21b8c848408383ce17e400680b507ce0f8c3718ba4810301dc03d829101023e6c1448fa08103) (q (ReplayFast.packedGroup 6 0x1ebc30191e900360462070c7412491032607080c888231b8c2e3867d0a51103e39f8411081e014c295499b90861f143d69240910713ac441498f803600ac08d498b805600bc80f8e8108a120160268804930f47cc035498381b2026a4b6c0491009258e3a5895a8f771eec293495381620f724a7c0ad03bd251e11b92fe928703cc7ac414b86f6168c08a85250d721424285814a80c7018c99283a4926f0c4c7d79254926b198432e8e3a92630edc9c9492d9cb6089426b4929808a025a48dc70d2495200611287151002329419f42158a2a144c10a480f8dd208fc91f92fb0272429c35c86b30d4a1adc2a28547262613bc23080bf19460b44033880f04b12456372873b0a552446332866117fd24362d3885492131d1c8c949018e8e2502474c6610cb63632470c2191709235e1df81c105b1234e282850926c9234639d82f3277d23269599207167d22f61dc8d69067d1e9e22287a691470c4c1b3811106791a4e18983671d1d078e37f85051d6a4ed42508113021a118439181e282af228c3648e0902ae1b34661897f1c0e228c3498a030d96378c3b481570d8a198c5fe873b02c6395c34548a38d26055c3c786cb0d9a32f4362873d0a5614a44f289e30b8e0f6c9b6469382ae1b1c3498e170cb6387a44fc5ff08c218da407c04b008205ca349c6c70d9a332c364897f1c350736189836725fd055e36586c90d9a1b1c34986c5039a285c6f48ccb1c36286c4078c731c3e227c35f85f9203a2264100804f047e1e5c10793a1180e00c4391813b243a0ca49b787030f620ef40ab8d0e913f1b1c63f480f8d9a1b1c66583650d8e1b2470d86750cee1b346658a1b0d9637a450b86c5062608fc1ae93a10276203c91b937291370ee476448938772085c41041cd8ce60732445c4d1099a220e20f84b690df074c2f442df87a6207a0e6c6c91c12386436486cb1bca1cf45048a0d05be197c0e68c008f5f00b400e81188ae31ebc437856b0ae236ca437c7af1be21ebc2b28db889b3136457e8adf0a9a2baa431c31b2641136626c91df15b113662b184d886b71aac35c835a90b31cf44148aff017d05467c381509093141488b480188821124290930c8fe31c042d087e18d86473a3eec8bb09a515ee280857a8a630d2429892188f8f196c68a47a58cc63042111c223022e0cfa3cdc70d09951e5e10d901c8aef03bc0c742ab855615dc1e183c515550d8e1da83628f170c549d24585883a106202fc585031d00d602f80bf0052119a005c0350016116a31ac4b709621684291462d8c5a18d435d47898c564d52099d027091e4092003c007001204ca3bfce2f0ac2377202cc05901be02fa3bbc7931dc110ae275842a8ee33a8c9cc476d8e7622c434547458dce0f5c1d88dee8e4b38ac38ec5670ae61c7236bca5f14c6158c5354683867248cc025811a8ce3198453a466d85f61e6a0e7cd5b0ac634ea0cec19d039d194e8e18d628c4334ec1e08cf28c3b165430e86630c3f33546b283bf1a3d187633185eb8bd6327c1e28cde8bd70f0c1e08c968b2b16545d18bb1078a2f3a2cacba1175e0efc5dd457785562b9456342ab85562aa20a8cfc902a2430a29acf8721fd140e64d8d6e898719845ef44c194fa303a25fc7231d8512ee25d84bf1626041458644bf8202040c5c844bb94ee296c0848a6c894712fc852449f893e42b42609024893f130c25d9022893738bc2b28ddc87eb03443c443ab9182276c0848920871b013409042b381060aca1a3c3470c3e18847be43479e361874787434580924f12171c5eb08f2124c73242d3883e1142162c2c50ce10aae54b8a98852317440a680be82ab32ec67c83bf1a81054e370916a829748dc19e400d82a6071c006815502b210040a5828b8cbe40d2144c50503e5054e14481530cb6198c478428982a623a432f8a3684df08fc130419b8336235a136c3671d610506056814103bd09a6330865d146d079e0f385510ac627a20f3c9c10aae272a0f0c6b50d562e920e3c2fb038d06d603e807b00f20ea41d687150d7213da0cdc8a3133e263c4c1895304d601f403b807b00f20214828902f093a05fc4ba416b804a005c08c41598b4e110c2674083802e009c041415587f209a446c41499efe1d9a062c193004a005c08d400d818a0034030408385f608aa006c00d0b4e22ba006c0830292003405b802911fa119a0a4c083011603145278725056e1d12045c73b0d09020e0628a4f011605240a685a10105053638080b700fa01e499a4149949e28b452c80b7142a17444ef84ff0b5e01f403c8149118a05340aa897902fe194c87d4155918a277c03e8025002e01ec03c82c3018e0ea48e589250242252c1de830902121b4c7908657215d05364628077004a005c03d807921d6414c0bf819b12f242641618120829301f403b87150cba13344de40c5801a02dc0148415260204c2045c00d016e00a40459033205a04c2045c40100c1020e32e89bc80c326f432e8a4e80a30c0c103400d810600349188365062626d436c400d818a020c16180b5004e017409483dd001a25e44a9896d06fa1e444be826d225100360418129018a003403080511346022c4cd412985860552028c0c5016a009c02e80830586032c0068061015a0f9c1ee81b50116252c1df86d702520dec445805102d6188452c90c9025605344fd910d103e) (ReplayFast.packedGroup 6 0x2527ccc5a51a4217c497480d91e3e38447cbc01d23653e3e0e08aa89f0f0dec20640b987ae02e27c1c5c11de93dfe0858f7c9dbf170476f4f7d8ed24ab27b8c1151da93dbe21e9396908b1b049c048438d724332264c31511010b9618586d307862cfc421884509921ecc3ae82e506913d761df9345230d3d661df83ec9e9b1ae419d4f49876224224ccc5a31d79246e08a89990d72246c2924f3f85ae303a79dc4430b4e4192799c1c121193cae35f87031472487a790c7411dad3c6e36092eb0a3e2bb278cc5fd03da12d26cac6331b293a5667b82ac98d707d41564c6998d23a5463544178e161c4c20b4f0f9c2a16bc7134ef1810a04ca777c5250e0e18b269fd01d08a134de69b8d4d0a9e34fa773c06f00ea40e2771c0791d7e15da3e1c17f0f853b8616183e09dbb0ecc1d24ed38dda151c80d86b10d72015a721c5a309a915c68c4848680af390c02b44d98ae21362764cbfb09a503f60c880fc9d7f1c0475f4ec78e7a4df275fc6bb00631454289803099bf1ad466f438da1aa0e3426b418788b2061a139c23704b107a60f482c104e503361dc80cc968b13b42584b2b80f64612019c03316562d1274acc7d0b663182406c6c110193a360078bae99f333e48d54e2b87be313c4404e1f84a61a32029c52b00a6149a70dc7470b4a386634684cd01b6384270bc6ad0d6e18e2708c4cd2056132a261c4c31b42199460b44c38cc6130a704d213242d3816331866111b137fe2218c269bdf445c35a8ea69bcb0c7c0544de39ac6196c6b54de182fe332a445c715111536e61df879f19951d5628287549b1b1b9420e8c0708cd1d5625093b50eaa4bda2edc5db0af935be09c83711d851f1e3e38d108eab107498843918a0a3ad49da8bfb083a128215dc017275d053e1e0896e825f2dbc32d8b7081d71b341df83111e9a0cac3d887b30f7a4b4c3e98e8d07220fb41f582bb035203ac0a780d10eaa04ba6b2c3bf05b10a7e14f83e09a830f849b4496f87da25bc3f6493b9276231268fc0250231343e68e865b1a49342609d80fc99f703b49ac4cf9a622406a554c17f148b0424522490782fe13fc4838390897f02d409c89451d6e31749da8167083a12fa16dc35b05b62aa25a6c0b5097f1c8c25f4033965600ca59ac20b043200c2595cb3516562d3225fc6ed251e12fa676c0b507c12cae1e28b2a98bb141448c4b7d82fe04045be81a095bf06f49a8410395be4f04081810118b92b7e56f8a6b02122a5266fc0fd2129332e1df8390966b0f041df8b34998f072498f476ba1c6433c86e90b90ed63f023bfd3cb0cb61dfa65dcaf90cb62bea657cadb0cb62b72652c3731e55326e63a8b2303923102646c71518b529165be8a4481c3199c0704c7998f20652645c1bd036131fe2de8d2098f32d040848cf498e71c7c333868498b714342e48c5b21b131be32d8cea86bf196c0ca42b985720d7a633ca3309c931960cb931e8c3f4ad46eb45eb8bd6187a62dc6e512ae1512621c3c1273130ae6798d110ac63472607c6ad0d4a1acc35c9086980f172c7774c018d6e1ab435986b91e2a4d225c3cb871c392ff632d8e0697f7043408980309423381c32d8e0a89c31b3c50842c589c20b12144c6c105112f7e2568c6697471ad45d149318e9224c2475c37511d5227e374889e84470ee41114bdd8b4e494a5ddc6e927412e863778ba088231cf42084baf8b3e34220b1c6e502c52e9603793a2928b14148c0439f87b2251213ec1ef04f903e607c839e9747144c83e47a180321e8246ec70111b92e863638dfe907b20f49634b858b4a17c2426c5fb10992c9639d90728ebf0c743af4b1388121332586c0d9137d2bfe2829395031d2bb6025922480bf03bc02f4ae58b1e46ca554c6ab21dd11fe554847f08ee11c48024aa99552122c241900a955345bc2489002952f045475a4195832a2aa464544e98b92167c87384e91a1107e60af81f8832b1d04592818118ca48a454b8c43032a31e436d86e1191a30ac563c5b114f92aae1c08bdc881f1cfc2074a97952e2aa60ca856d18f12a6637f8fc2952f164c6454a7d8392052209ec311027929de13d91ca94db16949c14a6983824c7a525c5a51cdd24761c38596880b1b243794195880a322c525891d032914a62f6874703a622c4294812d0d161a7437382d107ba17b42d287471cde003c41884cd14c7012478f4a5ba69a2262525c5a30ace316a202c91d0e8e4c0491485971f1a081c63286e10bce17a464682e1185616742028c6f1f06310a480c6c1120117b63a385a50bd9248641d84f6923b1d1c3428a4b09e616943a3891d1242296c3464a4b8e8e24744908a4a94b7395c48f4a598886226252ac09125d1292e2a185f0908321041f483a4948b04240d04a438896114402491ac946f1ba42a34a178cb632ba508c5f70cd2189a506c60105090abe15a82af076644d241ec55b25b9150e676868c87df2bb484b8ad90aba36ca0adc50703261c043608eb70b7a048c41e918101de3bc420f85430bd2056c4ab913d06360fbc2c14a098bf207ca501ccc7085127b62a380ed2585279636f918290830b6c02e440f881e149a0afc5051d6a1284026844f005a108c20f841d0a8e057c96a82311082001447249e3862642c24d5c5c913552726303882493870dd479542f187820bc24e0c23f0c621e240fb83248cfb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38167f78b15019238126e8c64700ca19242b38dd08e4f1d1c88c87271c353abe3248eaea023199c9c8500f8cc2196c6d2500da3d24c2a805c163142d402626d825ca007364c32e8e24a00319746b04fffa1d24cbc0bc91109ffb19946c04ff1a16638427f7c6470c9201942b68e2287a31d1c1e843cb9cae1a321d7c3af079649326cecd9d17d13fb6282854a9fd7426c27589218a0e167c49046378cea118c31b4fe9816617427f3c6c10d761c1c2924fe58d821c0428386ba9fb71b047d18ca29f4f28dc3444e17926a368a6c8d2831b8d31ce13d82ac87ab0f5405f4a37a5ce16fc3c4413f86260d3c09f80ed067525b61378fa691bb045c7ed46338b4e117c29284a1087a2fea22fc5a70a123e8c5fd844509a9105e265896d09990f4634680db25d10d8e282910f09a50d4e319862b146e0d4c46e92e084df40c429240dd8e8e49b41f540c98e8e003448c40658dd6003411f80c9177605f4032836b06060d8c884825b04de0104391822b06b20d7483583d108be118c05f80dd24be105c3ec49199a42150c79e4065819208fc00680650e8e31cc31d8463123131ce469806495db19d450bc4db0d190196064823f001a019431d846301f7136c3444065819205f438e867300ca4b8433a85050d8208fc5dd800d0e0203ec76a875f0e4607cc7dd862f26ed019633a85050d8208fc5dd86eb001a15142a08fdd0c5218bc0328ca293371c3434340658696019248cc4db0d0d234e00686750de3136c1034537928a113c62e445f8d6a14dc9a540fb801a03ec5a884db1b210dde576848686cf013c6c840658cee19d400680bf09b60194137417d847e04e41b8906725f63fb45e28e170ce619dc1f040c99fd60ddc064817d06ce156c7f44367847e1bac1b3417d81920ddc7f0899b1fd2154448c8fe681930ddc064855b1fc903261938fe10e8e1bbc0be883d0d82168c46990cd09421ebc0269365089e1abc064417d9fd63f84378823f0dd600341b88fd502fa0ef448c8a1718e6212c3a883eb05c209bc03380691f7e4d949a5863908be19dc05f4c738e8e31ca50bc567142d24661b8823f0dd63f54006891881931a340648f3c9fbf196c5af4377847e1bac1b58303221244cc13780411fda3f7c06e837704553fb61b5830304de44cc020823f0dd600347ea817d00d23efc1e893ab017d3fae11f800d0ce623f42db83db0c7613bc8ff80be86cf0c4c1b283669fd319246314fe78c9231627f2c6491a8d3f8e6a3865b1a95285e3248dd68f570c3410087aa8f43285c3d04bc78a0e2f1a7f0c56d0c9225aa7efc02b063a4c721b3c36706b24c4c8e68e7490ff4d9c1f0417d86e208fc375800d02fa21fc70b84f10cee02fc26d806904dd266e1b8823f0dd63f54006899a901f0dc4407499b8d860c4c451817d1f7e266a48cc8d3219a24640898fbf26ca10749a54fdd8c264c9a7edc10f01a53f662ce8f828abf157c2a88ada9faf1bac11f83711faa1b0c45189369fab0c7c9b54bc78d821c0407d87d88f43486c5e34367881a087444983b10d860c6c381800d0dd608fc1ae87a11efa3efc214934a86c70c4c1b1836701da0d724cdc613269610a49b248a3843a228a1b3cfa9232d08461dc8313271a0d9c108833887ef2cfc1d0929e83e7250c0f9438187020fda1e2c3c526f616bc0bf899a80233adc07f80109fa716ac58d41a183aa3cf2008c01103413cf63a38b84916b09948ea412b825622d2452c10924710fde3a583f68fc316943f04735a4ee0d821d1c3cf075e1b9c39a8f3d074622927e8c5a3219a1aac948885894ab171c52a495d92ba15fa7e7c6e50b92149a7e6c8b10709301e60385409f9714147dd4fc79f461492419c0b103bd14be419852e9f8b02cc0ec4f698b9602fa763c3db1d8d04f61df81cb1ed204f20ffc23903fd3f0e06f806a91a71ad44694fc1931e0cfa78dc0db01351da63b48f1a8ae31da42b84b2b8ed22caa769c7691da53b8e3b48ee29d7f1da475f40318ed200c266fc76919bd015e3b480569d931da47644f2b8ed23caa1c8c769072112fe3b484be95db1da457640538ed2014a59ac76916692fee3b48bfa969b1da45a64e2b8ed238aa207c769081d14a63b485288a871da42a144db8ed2136a0a5c7690295078e3b481e290031da440048bd8ed222f210ac769042924b63b4892c93171da44c549438ed2250a7dfc76921293eee3b49262901f1da440749378ed224da42cc76910b11dde3b4877688071da4201476d8ed21db25f9c76917e5328e3b48ca296d71da45b54e5b8ed2396a148c76905213ee63b4921e9f6f1da489b4e318ed238c2616c76918590bb63b482ec9f671da49cf4fb18ed24e9a458c76911613ebe3b4932c9f5b1da499b49e38ed2278a1e6c769079935a63b48d688e471da43914fab8ed249ea7d4c769246d313e3b48c4e9b531da46d44e818ed23a027d3c76923f53cd63b48f349e1b1da47864eeb8ed23baa768c7691da1395e3b48e56966f1da459b48038ed2200a17ac76905e93e963b491b084231da410840bf8ed202fa7d1c76923113d263618f489f4306f40d3478f8ed21e3a7cfc3d7103d1e3e2e2878f10de22c2779c769062a0ec437281630b8a207c948886f1de53e7618a837b136935be18d83d71add29563b484010e76395c3458a5511613e6e142913505ae14aa7cbce111f2e) (ReplayFast.packedGroup 6 0x3a060028e7da3ae220c2a54c678586319a73ac8dd1f520d02735c31711ba1e9c6b446e387620c54206876f05861b0c3718ebf031d38de1bd8d691c6d39062848f7c9c6f3ec40158f7c94931c3c15642a9855229226fac37b07623dfc99741ff83fe3e8a1c0c5630aa2318217bc3b705ee0e026ecccb50aa232fa6d2c3b3110136465828aa307862b020ffc27b03fd35c657288809013196c6ef43e985f60ee433683e9042e20226b3cb2b0d1131ae635825c9ab70ecc01680191c6209e405f491591622452600d1b51b2128965128dd297e738dc32d8e409793062c8d440a9808e02a25d5c7031b4927064e08bab0cb62eb24e0c65f0cc633421d2c3e3062a0ec42068d030749173e18b8fc08b7b1d1c1fb425b877219b410b82fb07d20ad412e825b06f63d3a064c5bd1635022e4e080c9162a022c2e78dff07930bec67b8c2704360adc15a873b0791173e2b68eae81932704064808b0c8e4d7c654800d1f46173c88b89c094b704dc0724a518b3a29424e0c9c1162a022c32385670ada37224e0c08b0c8e2702528c6a914b527062b38a510cbe3762469cd670cbe2f2206cc0d905611a06224844101a5065e4908ed481f3170407c90d681d7110418b88dc81171a0458a86810f2e1a0407582170d0203ac1dc808b001a1f540cb8703062a088c7f083638d823f2a0cbc68101d60ee417d866d18020ad40fa815f9e9e0972075cfe101d61a04469808b001a1ba40af820b043248440cb836308c22eec24a847d0492092c7fa41978d020864105808b0a0a1ba417d921500ca1bbc1c48197005a118496141978a0a1ba41d987030d82003462787890c5e39d495f8bf301ea4b847f6415f87660bec03286ef001a0ab415a827b032e2f8c4b8826323ce057a0cbc3891e9e098a075cfe10c921a0490a806511a617ac17d828701161bbc2968cf7138208042b68d5b199a2dd47148c751a224b640758ea1032e1ed21b1cbfb06c52f8e28285a71ede285e5fd8eb493830ab40fa825b177609741c4806702d20d8a469d1090d031a043a388d30d09227e3a38a168d03032404585f9038a10862b682c881931084064926e884315b4324914e82670474099408b9ae21e5c6b8901d043e1bbc2b3808b1bfa03242ad868117c5022e6b8901d0ace226402786bf0ada37d4064844d23ba108444f8bbb0116091c97389c081171d1c6548703203a226402785f90d7e00343748fb901162eea702c65f032937d681a865f17cd008e01182ac9ba30ee46004da59e9249ba600c6c3042e3e741bd866d18020ce26b8c6490ace15b46e98dc701924aaa67dc0b1047a39d21f2c3df07ca19dc73e4c6786f61b0c3818315081a4cbc106821d021607ce7df81f2983715cc2b38ada879b3efc31c4379876a0de41e681d11f552fae33a84630c752ce633d86e70b462162431c86306c1296e35a85c118ce3b7a404c80904b900de67b8036942f003450b4a518c8e2faa045c2470d190196032808b0cf219ec39d800d11b1257e975811a91b34c0c05f48bb8a2202ea433c73b201519ee1ed867b27210d4e2208352900f17244af46818cca35c231bc21f10410fee654822101a501a67d1806887e717ec2fe88dc878f0fcc1fd43538bf211247ed406997f64332032c3c700ca01a43a3868506a60dde2d184f30bcd0d4e3a3868522e6168c1a9800d19523e8c02893630cea18da1a9c01908920ddc1a945cf8b9e36943328c1a8c6f1afc00685f91fba328a1bbd3630d7e00348f086b50d5e1aa41bb43c780d21d1c15b806500d20f1c34087270c6d1a0603280690e8e48d434283c70e4e108434084f109e6219a31bd2d10b9f197432f88d8878f1bac44c85f9047e296c21f87b7203a1d1c3468a511132013c37685f90c6e1afc00683c71f5a26bc70d44af9cd633ea1e4c9bf01b64cea121c6eb0cee090c31c40a9812a294499d4069815201a40328ca90dde00343928d3526c64d7c7d180d301771bb49ba406980ca32a40068371248a02ec9b1935f17f6034c09a80688177019437780a9017610846fe81391d0e4d3c0729311083a47821e3d1e1100e12d21aad07f001d008e01182b086a70034271817d896a112472d40bb82fa02ec69a42f5888622ec88b40bb815201940068ca91f0202ec09d82e781a6396c163c43f23c1090600684e3087e3a02034c17302e201a40ef417d80ca05f43778dfd001a06de9b184431e7647842fe8bfa82fb0194054813901771afc00680e523c210fc2238ca901763b4a072c5fb19f102ee2c1931b1e721a1418282fb0e1a3842054c6ef00ca226480e80bb1a6a013c2fc86eb001a37f49b187b70e4609047ed80d31f462fec93980a8818702cc0ef40bb8dde019405d8899203a013c2fc86eb0d7e003431b80e502fa0d4c9b18505173a3eb42578ca30e0a4ecc989868d00d6030a072c899088605f439240bb9132407402785f90dd6186c1a1800d05ea2ce46e893630f6e1c8c120824b1fca3f6c06985cf01763be49d983c701ca0f2420c835505ce06dc1634dd194b62ce644c85f9087e4d9217ac7490bf21bac006863705ea1a321a9c6eb0d7e11342108bbb113e11841a98540933347a4975406580ca3fbc6e89245133101967028dd11fde019459c86470ab637d24ccc00d13323f143784b398b461d522afc55f167236d25f4cbe90cca35da80ac7031e91)) (q (ReplayFast.packedGroup 6 0x2d1e2b6855b18c12c3e48c86cd0336022c37988370ea220b48c680c905ba08045a38b0f171737bc3a38f3d080206f40e983f707e23f347304b0f85ba08045874b47968e24641e49356968f022c48c8b470d9a1bcc41787b3240603fc16e820115752d1e32e856d0ab635fa587cdef16131bbc6fe4afb8ada156c6f64ac388022c5455243c98f2e0f2255dd0cd0d6a12d21c0c38118aa155c62b49d38b4a274c3a38ebd07ee06f40e98dd711624ae22dec3b3267a16f45fd4919955a2aec3a3891924dd2aee58a8aad8cb629762ad856d1bd5241632d865d0f7e364a07cc0f90d75117e0ac882708be445a0dbc159036d066e0cd80c91a8a29744828a8d843e2004271801700521004226419b920a29746a280c91ee2168c08a822309aa110c0cd814a80d332a49af936300d124166a286cd01161bcc41787b3162a241432f8a8c954b386c54fd119040e13b426d4a8d971a2c3c9cd8bbe920b022c6a28a5d0d9a1bcc41787b3151a1ad4284850b096a08041fd92b312092a363d9865d219a445c07f920318710c0636183b9019a3e7410b82fb136a242408882b50602025a0cdc2c303352a2e0458a8a8a5329542944a8b8d9a1bcc41787b30cb631045a3939b1a75297632d855b1a8d226e36686f3105e1ecc52e48019f66087c9d4422390021264112822311364d0c2248d68951304541bd80cc839f196c0e745bd864209ec2bb91ca8a3300bc17d8b35076631ca064c519019215cc55240c98a32022c366857315861bcc4168837231a1d4454480c915ba158c57d8a8b0b7a2c22545c08b0b8a207c1de82d9037a17a2064ca890d9a1464045857315861bcc416918d105e1ecc5458eb701fe480c0648194951715b457d4a89827e146628c85731512159c54e4a898a3215cc5448a8b1092197454d4a8b8a3215cc2ad8a9e951314642b98b8a950f196c6264a678cb6333228cca670a32197c96f4a678a3215cc5338a87109229d632f865d14e92a1e32f925a94cf14642b9865f0cb629fa52ec0ff0cb6480c6204763844a407412d46d78ab62b9a28cc5190252096a28cc08b0ae61b5c5448a5d0a32159c54545198d9a1bcc41b8751105e1f143d9830b05ba480c100865b10ca1afc28c865d27362b242d28cf70b1619d4556451994be407428c876314cd29763668a8715760c2c52e92389513349c32e8a890ab62a344248ede9a4f1b3404586f3105e168c185923901fe3adc26a865b1a4e110c32e8acb8ab62b2a693c7b30ab6349a36bc5730dde0e24366808b03ba1bcc41787b31d5e1b5c77c8f3f27363b8a79fc08b15b207248854ef9950e4e6c55d4eaf9d5e3b9e38682b68abf196c2af4ee38ac62a3a757ceaf0ada2a3a76fc65b15213abe36686f3105e1ecc90180ff1d6a34d2737c9cf1ba539ae2fc82889c6311046b44df5a366003a180c0b10602303c15647679cae0ab2264c7470802386c1039119246a0c1427680be84db47a48ca40c9a7161d1c75b80c9163616ac2bb876704da0ec426449999332046a403c65f268d17b60de85ec8b07439c2c188069ba31cec7374d8d8cb632d26b6c2cf00b934ae32e8d2a962f196c58b4d5b8cc2360a693cc6316ce060c5734d238cb6197c5fa4c6789f614925f0c65d20752eb63328bac87e73a9c0ac83f297bb4d045dc43f387e6323a5c5c65b1545088e1dc87d511ae135c35b822296d71ae47354aed862a37d2574c0251ab503962fc80e494ab170452a4a379b1a4aba490c0271241001e052800681f31ab407c42c78bf60b1a518c0711dcd0e761ce8f3e931714245ee45318da214c20f1c6c103c524de3818fb883f31b7c0fc492d8d8624da341c3130d05248600d898a800f028c00341b5836a2daa07acd9901e923f62ff8d229003126440048d7893224b234dcd991c61082634d82088dc7011426846758e8e39ba30ec3b3110d17fe2b392f487cb024c47043b58ae63aba09fc5730ab62ba2094c1291ba204fa1bcc093009a134209fc12905f60de40948217027e1e2c18a83b9056a3d3c022825d02361a240798a3686f304a417d813f058604a410b878b022e07fc18a83b9056a3d3c7d3825c84db022c5848b8b19b235b446b8d2682cb2484258883b1fd503e635c80f917c104fe09483b9042e0bec6358f4f056904a61339245025204fc90a826c827f0c4c3758365047e0d641ae861302ca3b4c09f887e82cb1bac11f835d0ce623f433d863b217613bc8ff8a3082532bb41bd8165076a04a4181923b07ca0de433a868887cb0c0c1bd83b524763b7c1f2416595da0dec30e82c307620c546338df5265e1034017802d003a17fc3b786e3074a02f433b82f3047a063c4cd92cf04c200c427281650ba63cf493746e38bfe0074016802f0dc51876576837b242a187248cc40112313b8635c850b0a123ea419e461d87be022c30e91589dbf19cc3444aed99761d1c937911908022bb2757c55b157932ee2b9856d19751906106821d066a3f1a136c3130dd60d9411f835906ba1904206826d239a057412c464191460d94375823f1faa0c4c1ac8ed31f7e184c3618fa91d5e10a41d886409da702d47704eaf86ca48cc10683130dd608fc1ac86131faa228c3618fd71f523efc7718427143a190692786409d431c047aa850d1f7504fe1d8840d027e0c4c3758365047e0d74361813b24423ea2730c55b1cc1) (q (ReplayFast.packedGroup 6 0x8943799239105a20dc8c68751098a0eac043858b021214a43a383f71bbd162e2628b8116be1b3404586f3105e065416e830b0c0e20942a884ff16d231fc5b84087832a0c2c366808b044a1bcc41b875105ba48e410084c90212372c0e4920b0f1a0efc6ef8cf50aae021c6db44c99d662d7a262c6cd01161bcc4178195061648e407f82dd0b4e3ad426290cd09f62094303855b1bed13160ca8a5d01160b742d3830b0d9a48e407f86f3105e181c6338824844b065418586cd01162d246b082250933229469e4225844a0c2c366808b0de648e441780ff0f664334959838189f62722112c5a706161b34045923901fe3ad46a2419b819200cc366819b01161bcc4178381151212643e283b9106e1d44112858b098a159c67a44c581923e741c0449980660e040648a891cde12642b183011b2d1266019838101922a2473786610ac60c04712438180660e041e486cd01161bcc41787b3032a25649cd8e6e87030e04366819b01161bcc41787b30066065490180ff05ba080418586c10b463b5486684fb15761b3404586f3105e1f144ac88250cea181c68d8de11c250e061e48380871f2d549cd8d78870300cc1c080330ada365a1c0c6610ada38920e7cd970aae360a0cdc3c9006627120b3cc8f0886209c113857082ab05e47af8a8b1b51039e2d28a28806703240cd8381098a21242ca84c90192066c1c084c510921b340e7808b0de620dc3a8882f0f8a33dc01988bd09320894088810b0b16235c21f8d690672059c79e932a806703241c081cf0d9a022c379882f098a13240cd80e7113620b48c687c50f66158c019939b162a30c41c78c7c806733dc01982d9037a3cf436686f3106e1d4441787c516421a7c59e40e7971a212467b86cd0de620dc3a8852d028a226c0738155037a072479e86cd0de620dc3a8882f0f8a315c678869f961e0b720aac3ed0f1a0552264c4c50702066c06484c9109216564eb865f0bfd1326064819b070213140e7808b0ace1322043ccf70286021a264c6bf0e0633dc4848f9d10921b34379882d231a15b44e58c5705ba080480e8dc9010e489c6e7408799ee1b940b192911cae021c05f40e78d9a1bcc41b8751105a1ef48c6882f0f66229c58e8b6324060f0c94f896f167e039c99144c58702066c06484c513ae1324469865b0cbe3672264c6cd01161bcc41787b309923204930939b25d9132636686f3105e1ecc28285a70a4a03fc90192d6898b0e0436681cf01161bcc41b87510336032426284c906021e3c79e81bd07da196c2f544c9898a022c064819b0702073c36686f3105a463441787c50992234c2ca869f0cb617ac16c89d303923444714838f871e461a34fc08b0de620dc3a8865b03762d746798cc71bad165636686f3105e1f1439d87f10b2a196c34f85631a223784703469f8cb6274a2cac6cd0de620bc3e2865b16ba33cc6f08dbe899333dc36686f3106e1d4441787c50dde132432d8c2b077e162c16c820105ba326a264c6cd0de620dc3a8882f0f6614142d3852501fe480c32d8c3319363d62262c0c903360e0426285a5060219d43c78f3d0e8e31fc69086a505f61a7c0e9868b0f523694574818e898b03247ce808b03360e040e786cd0de620dc3a8882f0f6613242ca865b122a13149cd89d38ac62dd248accf705661b940b192911cae02fc04882b504020b742b18c748b2b33dc15986cd01161bcc41b87510cb606ec62c8b5d05ba0724905849704021e341de82e11bae021c48a44c98d9a1bcc41b8751105e1ecc36085050b4e14946e880ff2406196c262cc9b0f1a32121c7c64f167d073e04586cd0192066c1c084c911a6073c54b92fd0de620bc32f87c517620c441c7921513a613121c7c65f176216545e7918f0c9e0e3a54bca9701922efc2644a978f42073e0648381099233dc0e78499117a044408588d7087e38da45ec225067e22f4545c6b71ec922f61128499067e22f435b911c839f03240e783010991274e2d08c5a839f03240cd83810992073c469c5a7152d056e0ad8c5c900f14149cb44c98702066c4e988071092132473844c58116197c46984c51785275e2d28f3d18fe34840e98f9725d1274e58a86ef100e066c1c0884925e5226e39d82b6900f2a2c045819b0702169c282889b0a490e061c0819b01922c4455689d3100e1b3404586f3106e1d44416918d0e8e0fdc4eb4b11955a066c1c08b8b0d9a022c379882f0f6640dc32f865d1622247a5c5c6cd01161bcc41787b31d6e03fc901891e900f201c556cb150701274e3a389d28f1f33dc3c782b380f601dc15949d38dca171477987ba85670acc15843818842196c32e856d0792364a111c4ff2611066e36680c90116066c379882d106e46343a8838104462ab44e9890526ae08945c549d38192066c1c08223155a022c62689d318e615446914c738336022c064838104462ab4626926113a71b0c36686f3106e1d44416918d077229b432d89d30aa21d1c1fb8dfa989b2ab4358c1151daa1ac461cc7471f311ac686686b10d860ee44844aad8dde2ab46fe8905822a3cea111c2230cbe19742ad8bd2844703241c089051872088c5464c399612088e08a8222920b0e04064890506030dec18086b313692efe10f8f86971b12644004b0f8402162a48ccf9d01910e0648c8b0f171a2b0c17a8380971b2c3c32e855b1889) (ReplayFast.packedGroup 6 0x21ac42f8f5b10ed03ae17e80ea86931d0c23640eb8f0649140758033098e4c1c2b487a281d7117c0758843067503ae22f85a3021e045c37c84a1069203ac227841d065903ae0758d528df31ae47204349887a0d2229ac4752205117e92281dd08be02b41618ed3007e0af406280cb016e07742e886f90a6a3e147a089671e5a25f237cc86910f6223c435885f078a21da15ec0cb00ee01e40a382ab057a217a22fc6f908be1e0c392445f8f061e3c1a0833b08be087435c86ad063235a420e92c307011e3e08b810f0f1e083410f8fa91f461ea23c7c11706721ae46b4878f0f533dbc93747a380660eaa3c7c6b701d6135a37cc2170df20bf2395c46926224e7237cc03f1e9e1b7606f82b48daf063c44043ab87562c1a2d8ce2f0b623802366cbdf0b420534069469f83ce277c516854d13f5194612982708b73197c71f45b38cb62c0a01fcf0100d600fc1a045958852151a237c46f1c5d162e3e7903c87ef19447228cd7241a0fda294c2330a8913265fc802d0489128e81e87eb0917122c24a8489091e401224fc49f0946428a245c4c90916120c80944c9a00e12448ba44c7a5be2fbc2b48a82898b00b42284499a72e05647d143819a6a0e0222fcf4d09a5101e026845087ef2e246ee8d25120e38721f5c02d003a046a0edc0b103b50eae32f8a82874345f48bb865522910e3e6fc8e150b6638f21c0c3810ade1554575438195fa15746f8434996d63df2196d0491fed0c4632d8cd2860303fc2dc42d98cb6302215cc3390676012c8d3428d8dba0df423642259cb61c8c47241e98df21bca0dbca55080d06a68db8d30833715cc36b417b8b4a1b9c200867b10b1057e9748d20819339247df8ca2810f1b243658d4880d31b9c862403b85f608fc0af82b4806700cc01d8087019201a40db8567196d039e6218c650359021e019803b19a2021c6508661195a1cac66c808b0fda20dc3a887471e7a34840de85ab07e20e848894087806600ec2b68cce80d300ec0198cad175a0f2401d8033065900ee064803b00d200cc07389d717c101a601980690cbe021c073cb15007501a6064803b01ce06dc019865d126601a2073c0e7007600cc06483011381039e0458033007605ec543819b01ce196c4e08c29166232d466a8cf718fe348408486c7190e1fb466285ab2472325c1848bf081cf039c01d419b806605ec32d8dd882f703240bd8033151227020bdc03300762a1c32d89c101923cf40de8033127e327c2d186c1011619d42948cd50bd625ba0aac159191e3a9c08681131cb500ee01d80331c99021e5d38551175100ee01d82f5006615b4533403b80662f841e48a87006703240aa803b006605ec2008800806703240aa803b00660fe4400403382aa03240198087007623c4400403b807600cc0ca830b01161b34043923901fe055416e8201191e0eac552817a807700cc0ca830b02f6055430286cd0192022c0f482dd00761bcc91c882f106e03fc3d9875103360a5c1fc8665253e0e3c6d68fd12681066e01981950616022c3668087247203fc16e820102f6055458c810915762fb20bdc087006605ec0aa86cd0192022c0cd82250de620bc41b87c50ea224145df828d1a2a06a4606428d8ac6276c400422582aa00cc0bd80c9133e20020cdc08700661b3404581e90de620bc41b87c50ea2066c5ee82c9077e461c1f683eb03920a3458c41e9810e00cc263419b82f605545df80c880771b34379882f0f664acc41b87510f8a3d7401d417b8066021c0aa81950d9a022c379830b247203fc41787b3256608040cd817b0cca0a5c0f48c8f044a4e6c24b8dca844b323c26441e981160b2424b8b5483372f2c6ae85631a7a323c99f4155810e00cc366808b02aa1bcc41788370f8a1d440cd81e9044a30545d581a91a350896043803303d2066c0aa8bab0d9a022c37988370ea220b48c6882f0f8a198c3358bb90e8e0efc66583f707da05fc61081bd26fe300a0f4c19b0d9a055404586f3106e1d44417875b010e00cc06481e9170238940e483ed077a0efc68d837b1ffd07a60f4808b0cc619ac6068bb9039235920f4c3b10e061b3404586f3106e1d44331926f0cd630340e4878d18421cec406856323dd06a61df9187051a0faa0cdc6cd01161bcc41787b3010e00cc0ca830b05ba48e407f819b03522e049cd8dd31daa30e493741a98616022c366923901fe1bcc41787b30cc62c649cd8bed070243320cdc033010e05540ca808b0d9a0b740cd8b81182a389414b84968337198c0bdc56d181905563d080878192021c1808087050e00cc06481450336055454484c90d9a022c379882d0f7a20bc3e282251b96345418883bf1996461c9c78349035205ec0f487a30aa241d2112c08b03920b641df856319e9066e0198087033603246ae82250ac634f2112cd5d11a6155c6a541559232021e0cd828700661b34064808b032a0c2c04386050d7e117c112923902aa169401d867518f100ee36686f3106e1d4441787c505ba0c2c91c803b077e461c15c83ea82ab1b34019808b044a1bcc41b8751105e1d6c0ca82dd04020c2c91c80c90336021c22f84990212372c9058497077a0efc1708cf507660ad403f809302aa327224cc0330192066c043845f09910896064803303360654043845f06161b3404584991691021e01981950616066c36680c90116)))) (q (q (ReplayFast.packedGroup 6 0x136c2668b29256e023c21e80d31f5209ca12dc1cb057a49bc0f9825b0dde4f241fb425b880216944eb825b0626491421383eb080e0b4c26880450235109e37683130d8648cc19c87091dd2105a19cc6c324663ac4384900d1f51096e37683130d861bfc39d8163201a1a0c38a8c8d24ca38620f9d26f057a072c92281f30b4e096c69a81150672156c2b689e884b71d1c200814b04b6100437388290de10ce67708338855f1b0c08b810f055d07ce93782bd0dde37f42d28f3d08de074c451809503e5096e213830504b507360e6823b086d11be2af92ca88cb17142a44437a48a0f84349442580fa02b47084339a4fe48ca12cc31306b24914758840d239a0962188c6e707b608ec1ac42d3803204ec7618b4d07c109661ae909d04b10abe38a8709055e180c06986bb0a3e133a157c43d1db22ca2146c5c90dca316c38687ba83ff0ef43868526839749141b28032830b167c62d40fb830a1d8c07d4185a48a00fc1be80fb0066099c0c287271325061601f837d248a00cc4c9803f06fa03ec10f837b07e61c9207dc0fb162a061207dd245007e0df407d80330a060dec16981cb1c660abc132866d1845072e922803f06fa00cc23782d3248a00fc1be80fb0066140c1bd8311030a19b4132803303fe072c1f687d30f8a1d4c1464311a48a00fc1be80fb0066343a169d245007e0df423242af9a522c2c66d81cb0f3e461a0ffca6b154e3a94663413d9606334c68e813d1bf105460a881ff03962dea12dcce31dfd03ee15780fb04b50abe07d803f06f6491415783150762018c05e82d309da13cc19c802b0622173a175c9111b150abe07d831507620b0c01f92452332061410f8ca910820b4c804423d8aee28720ffcac502a22d2a0c2d245006600fc1be8e0881f70c541618703007e0dec36180fb047a085c17d8185055e1e2c7a7804504ba18c43c4862b03fe257a11ed24507620c5407d8677110e00cc01f837d1a06407470440fba42200fc1be9245006603ec80a899281f7491418a83b1047a0b0c01f842501f609444cd864081f70bac31d9245062a0ec416187d50dae2ebc27780fa884b00fc1bd837d0e490bae31d9245007e0dec1d88315086e4b3c21284091ae246aa0c2c27b042e0c54922861d05d60612232c0331bc510de6f388808673340c4434311975e1b5a11ec23d0b32221a17ec4f30ba90b4e05e85330bb90a361888cd6818b0314535403f851a0bf401f8a8d098d07ce8d282d31c2104462328684807f1e0c01f83b9248a044429a846a82230bf4146803f066e042c08881f302ba11dc25a884d203637f20f9c03f066e07cc23b8ca9067107ce01f82fd066e0a34088810b066210dc38a87090d86099c12f82391bfa1ba440284cf03e510de01f83b9086e14d49374437807e0bf4146833702224d8401f83b924dd0bf614684370f061ac401f8715051a045417e4437851a045429a803f0e2a10dc08a84d4851b0a342638535843e12d435b833c898f1e0c23b4437857610da22fcf5722890a363c1803f0e1e0a3419b845f009a11dc254cca9260601ac19c440787d6101a23bd245007e0ee4235445f807e0cdc27183b9248a1e0c235428d807e1c3c14692450772099c23544398086261a17ed24507620f7c019850305fa10de7708524884f07642f843c5889238c21a0cfc90a6a440213bc5b91839027632d8e3e80bf3d3c81e403f813a09dc80a809d062a1c0c36182c3007e2bb402f8429084e0f1413b802d1f3a491436b83410b4214e427243f7a77a4f2a02fc09d00be405413b405f878a09dc04e82c3007e2bb47ce924500be0d0601683150dae168428984e50682174a02fc09d058600fc1fb8aed04ee2efc2da924500be1b7c1fcc0330efd0f1613b809d058600fc576802d062a491425686d680bf0b0c997802f12860c5438186c31db21e4c2a0879b1102017c38b43a5848e1a1a066ccab019a45d423b917084ef00fc7c9803f013a2efc2da8f9d04ee159c2614341817a0e9213bcbe90cc2198c5e840cd890611c48bd409d813a26d435686f7013a26d435986c3019a242413b428390b60ab2066c09d019a00fc10b8bb3136a0c5c35686b907ee09dc14182fb0cda07d46fe825902ba432a179c4370872375213bc09d042e03aa04ec09d0b2e0bcc04e924507be00fc1fb86c324de10044848e370e02001401984a9135e140c95b8276813b491422f809d10460d0437b86a710aa16841fc85eb0cd6270493083c50cbe2ffc60c8c09176e16bc48343c59a3638ec71283c51c250fe633589c10cb6198c5dc8c0d18060f1461043f7843a3c2a1a0c09d104649ba19cc2631ada097a04ed245013a087c23542838d9a2f7c0128fb0820f0fe4083409d86720c5c35b803f06820444085924508be0f7c25a82bd0a060a0c5bf809d0d9a0fda04ec44b013a10e4890905b098e450221cc4350872368221bc437087235ea135c8f504d625e2263c28f11f911ae0198e0888bf49141ef803f022a2ecc19d820d043e1ae43568319057a117c28182fd1cea262c261445f8a4a1c3423642fd929e24ea179c21f1e050af69228032855711ac940863482a3070c0e08d5e81d70bec42340c595fa0724562403f88be031401f80df040d0316062840d041a0c544da9245074a0bcc1308cfb108103160759245015a07641ef82bd018a032c03c81510556) (q (ReplayFast.packedGroup 6 0x836022820c835306a4169c3c9084106a60e682bd007e096c0d482d30cba156c6c342d38ab6380a0d4c03f057a073412d8ba10e8e168c922808b0fda20bc41a882d106e1ecc3e286fb231a1d44198831705a606a42ad82d485a734cc1698cea862f073401f82bd04b60cc404587ed106a1bec5d085a30d7e19d42ad83171b050cc601f82bd248a022c3f6882f106e1d443e287b3039a096c35f85a30cca19740ca833b0cea156c19882c28677156c5fb43379a662d546cb8cc719d50b5616a8b4f01ce3112198cb6901ce0b520d4c65d03520b0a18bc65f17a646dc5ed42d98a0a3b2212dc5a30eaa096a16acce50cba3402169cfb515be4c7a161cd2b1a950ae62808616855f042c3b341cd87920732154c0e509690a56021903c844b49c443140bb8a0a110405d8197889211041124165832e3b545a8841f02c908f696d8665047909062b6824084cf14143768139219509662828eb504de096212dceb7128a141412cc7af01760462120c55b1be508f62b98aca846f0f4c373840e845300fc48f421fa632034a10ec7150569018e0318e570d110836141892901620a120f9c7351ebd07362b390368397167429141899af602145f740a981522fd20c2c793022d05de16c8c0c82971c34216413da35a2cdc5c2411b95ea127456a4117a37220e2023c0470551042e37f8f151f3503ee35b8cde81df03fc79d40eb839236e2054c6631ff901367138b830392358a01fd245007e013438182c307620c54054889306ca08fc5e0923310420b54076820d043a24b40f9823c815303ec90a803e809b00fc0c480a9009a00fc13388931c110136922803f009a03ea050c04905dd01362db936707b900fe01f9231007e454407d403f807e0b0c1d8804d1042087410686c3062a1c0c050805706ca48cc3768637112603ac806823d0b0e1ddc2d0879b0e2d02860268365007e224c3a280eb202a0ec4410821d041a48cc18a82c3047a1dbc2d0803101de3df42568116809b03ec39d82b701d600fc1d886c301f61cec38187170b42203418a82c3009a08f4157802f15d9013639d932f1d261e2a01fc0eb0d86028407d88930626042c0a5811b009a083410e813d039a03ec18983650676087437692450d86266415c803f0e0a3b0c92883a4827b1c2438a900d084a0dea026c0fb0dda0d9407586c31d62208412c87090e2a08ec09e804d1331046e07d831306ca03ac922821f096a3e0429a85fb04b60b4c08d414b814203ec08580eb11261c9c6fe410b814203ec075810b11260a52026c04d0dc504f621b80fa8217087c1f940a1830a1cec05089b50cda1ab418b8f9a814302a470480a10152042c36c8800821703ac0e58228814303ac054813d0dca02840bb814b021638240549245043e200412080771736252c47a8979046e268a0a5c1850e7602a41be8e08827b052c09e8dfc82ef061405485351c1104f6054813d01d62414704414b827a03ac39d81850b4a0cdc200880102961b0c37f89090b4a1cec0bb85e70662171c26d868b0e52457420b4177a48a0cf441891a5256e0dbc016801d1e3e05da1b7c73b236612dc05e86790a5d0cf6200880102960cf4016841f235a4adc5318176867b1144521821d236612dc1b7833c827b491405481850e760df409e80eb0b4a3e0c39d8f9886fb03ac10f8f8109510dee38a805701a6161c21184ca86af13f428e418591360614128819881431cec0504185830a0a560548e08827b484c09e4185830a0dec1b286e50e7612d4114816311a21ad42fe8a3708724b0c14a802509b50616075837b03090cde2e085e6853f092c14f806a815b02b4035421784960d5a0f9c0311da645e201fc03f062609641ae8337057103ae0f98217007e48c407543598ca638f219ccdf91baa15347134217a2a203ae0f980a91326085c1dc80ea862311641d042af931e08f2136c51104d907ce0f9836507d109ce32e8b0683e70df40f94237877e117a0f9c0a91325079e3f487930c05028605092750a5504f609e8d62825304a4562413d827a389a094cab7077e2a9a087c0d3128603b42a240a9815249144498032815304a4054822903e602a410f810f07e60af41b2840d1d62013421f823704b6200439381e684b70d9409c8b4d086d08de054810f043e0af41b28eb1009a07cc1f986370e1e1034922811b01da12d421c935b254e0f820f9c0a904520af4054821f021e0fcc31b870f0dde28dc0e584b510021ad4200934f03cd072e10f83651d620134189831107e618dc387811b004a072c0b188d88397087c0c2c3f31079043e05482290152087c15e83651d62043c08a804d26c1043e054821f057a0d94758804d03960c4c2069245021e12bc08d410f8152087c15e83651d62013408781850969072e0548229057a0c4c05486370e121b0c3738793043e0d94758804d089a1b0c026810f0a3e1aec0c2c1071cb502a609481cb0d860af418980a90e060b0c1d8840d265e1dbc106821d01de034c0f986ed1dd21ddc11e926f0b42132a08bcff109c902a615e83130396491493781f304b602a40138029016e180c7ee88e4815309cc0878117030a169c3768313046e00bc21e82af09a202a4410429fa6260d6211bc6ed062649140698f7d046e1c3c14f835884e7262c19c41858b4e1bb418986c30dfe19ec39d8163030a40344069265017e) (ReplayFast.packedGroup 6 0x16e42e781090b822d5a2e7cd7b0b8319740d945b9840206f424f87f326a606265b0832f0f721cbc0d3821b0311127e100904c852b0bcc5c18e151baa076627f810920a903363a38b1b1a4203342719361203a1f3c14a40cd8bd2081c8608303019a3e4c0ec40cd8e8e179c69085e9040e0bec4c18b1b0896167406684f1233a136c00b8025118a26f449289df0242042424f45b5840e0c1418181d88b6300fc0ca4591979a06522c4c03f06bd161e00d93b089db034c39192b089d741bc8d68fe8867f0a5c1f8422792fe00ca0efc30b078645a20c6cff905e105c617487b307d1052e08081c3198102b600b80ac81cf1d443a6874f01cd026e54982451526215c181809a825b089c10980d281370bec19f818d02961624380812d09d6255c41d84ed0d7e00fc1dd8855102e47fc129825103be05c40a38033013513ae4ab935c825b06340a5858909da04b483b8a9300fa1fd41fd433f831a083c0a585890b2225b20c6ca93096a138c11e85fd146612c49628e7f0166063422484ea831b12d45198a931cfe1adc271814b09da04b483b91dd1cce063419f800e89d706d44df82ef1325052e0a584eb0969052e54986b520fe052c15544eb89d62a4c5a244eb952601f434284b10e1a13ac291851507f513b603e8a9e825b2a4c096441388260edc011412d896241fc276812c8143013c0504367847e4d2c20e84db1fba0d9c65145779732499a2afcf390d0915260f7803f045514e6282844108923caa1efc409255e132a002c3df000914d63a187e0898b006426241a99bde06a2299cc8f035114c6964832e8a5f00ac00c822a862301948c74131816e00a4098800d00fa01ec5278a47062227ea135c26b149d147e71e83590f863472206c72301a6015c939840c87fb0edc1fe802281b31ad45718fa2804703640114519a37210da18bc39d05610b6e16d8316892f1bb424b440d863e1032284c5a30721140e370834889fb4adc78d92cd04c5026e5418ad5023a040c04d8ef114d50b9e6548f8105cd02ee3808b5105a602ea0aac155047913e68f084b5009e015a263c43f088e1c8a25bcfaf099912be8f681a683672e240848ddc819f06cc05b80b500fa01e44e187910e0a1c3438780cf018e350211bc3b7046d12a6282875f072112660bf8c70892f0c7c9b844778f5e262a237ced90489117e3fe844f09a5113618f80ed084910e699492fa886f3c5414143a18742034a216c5a70995109e2d88e44884b08fc5e04423809608aa210c31d128d105e4848651040d103e2798688881b144468443dd82c60f4e39d83ca874b169c3aa435b847e1bb409c92fb214e46442a285c519da203a18bc3e106b50abe8dc80d2847308e48d742998862183a134c667222616ac69041b980961f6c08c418f8fd22ef207cc03f047a03e413483a51b261efc134823d01f2312c0dc8da307ba0e946c985631aee26cc28286e70d8249bc67b818e83730f740328317047a03e41348d2f16a60e946c981c90d8e1fb40a78497105e33a418d81b917b20f4c14b8299159e0dc4823898321f909a601f823d01f20abc134865d1bee155c80142698cba0abc134870301f208f46fb926f0aa20ecc4808dd284d308f407c865d07ba103468d82af00ca27dc6fb8269126a2e0418686cb0aa248e46e9810116722c02206c6c70cba0f74206806501f208f437989f717020cdc68d440d81f20c5c11e8d60880f46343de8530866f20bc41b87b30f8a1d4407342af807e0abc203831700661bb419b85050d8203e411e865d04d249bc5c08cf7081a38942078e17031f058c39d8e5727260ab4085818f0c85103e0e4808b029e346c18d81b8881b022c360938b1d6e168c71d80ff081a321c68d440781f208f44fb433781f208f432e85671ba50abe18b823d01f24002106ccf70775073e10682ee81f300fc1ee82af063603e420386c10cc2019418b823d0cb649bc6cb8d3316aa0ecc0dc8dad1ba2190c2cf81cf031f0f5c2db8703201a063a0dcc1c907661b1c3f6896f092e20bc1de82e10eb63d7c15a817903710abe07c84070d8219841ee823d0cb60cdc93789b91b5a1cec373840f1b06141467b8163055d103e2ab8d96866f196c07c866107ba019418b87ed106e1d4419b40f9880e168c360823d01f2103633a926e81f31034203866107ba0c5c32d8195137234cc5aa8dad19d62ce437f86e701f22b4c47481c116f9103620385a30d8219841ee8065062e08f43f6882f106e1ecc3e287510cb649bc0ca8d3316aa19d40738cea880f00fc33084070cb633846bc440787ba1984203865b1b5a35e44dc867b0dce15ac2a8882915a6360c05f85c510dd101e33083dd00ca1fb441782e90f66196c0ca8d7907d72d541f4c109065e183472740f98d82141c52880f887bb0c5c0194085810a127482f43d38eb6070c0808f17034d0ec63318661171d0c5e8848316874b2c5418b41b78b4a06da1d1c44309310e86013851886fb00b445d437b8d8235f21b7c5091edd0d9638091d7250a1bfc277919b0ba10d4e01f87d8867b1b04777433b8bf2296a198c3a323a50c5e11e926e85d701e403e84f885ab0bac3318bd485a71afc38081930a0e2d443af8352847b40740d441cd8b96395a0d4c2d305aa073418b81a9057a2ce41e4823c862f0c5c32e855b13510c5e2ad89f485ab06a40e6938b05a5))) (q (ReplayFast.packedGroup 6 0x1d043a4846a826300fc018812d036a1e6a018c0e3025a1c3c2d087470e760534018843d03f611146278701007e3a340da813106c63fc2098c0310a0e111401f81b503c100c62d0813100620124266403184421684096870f026200fc071874703f61cec0a682e70e921d04385906f1c22036c058868919c608e40188321110e3a841b884d88063038c098812d0e8e1684708906f01b61cec0a6870f03f60b9c3448ce31f7e02cc3a087490e1600c41b3846a84431684096870f02621d1c39d814d01c607ec1738599044215242d0906f1c224adc06d825c8443166400d804f00862e6412e4131807e038c09687470e1e07ec2d0873b029a0b9c3a08749095a06d4007801b15ca04c450e41e181c604b42d0873b1c22139467181e083f700ac5e441b5825a1d1c39d87490e1e1c2c071800f0b42053425581b50ba5078695d84ea836b14342568ae5189e3c4c376888082671afc5044131863611aa096c1e1025a06d407187010b420984098822b15ca12ac09981fb04c61c5a099c1ef0265078607187010b4209840078e188263168409882eb0fea0b9a098c0e3036a083c09982c70b421afc80c822104f61ae428a850d0b1a10ac01891bb08320eb470d814d1f1a078426f872d006604c213dc5a10e0229049bc82e703162abc2558412836b04b42d081b50e020984007858f03f61c5c255826380fa104a0fdc7130d4a472a0dac5a1025a07ec0da42618d863dda0fdc7010736163c38b86c3001d06d6071812d026607f40fd84ad095601ec2d081b50856098c378826084c71c04342872d0e520e9c38986ba84c3038c09685a1095a06d409984ab0d1a45cc0fe81fb003616843808f350ba6036c1448d3f09a106d638082ab001e1a8c7bb41338aee09fa096d06f01c616849878e1081c70ecc099812d05f6038c15a82ad01222cac34540e381c616841d98701025a1c5c52087f1026606d4152906e836b0bec35283b305660ac476e809110061a1a096c5a10766038c39d8747029a41bc04981b5031609841318e57055a09ec163812c84f700fc1d9826101c6168439d8747029a41bc09982631cae0ab404981b50ba6062c3808855166a0ecc72b82ad041609ec3a480910e8e1cec148879907f109ee5f1847684c70bec207813284c3038c837813301220a846b341b587662abc35c8a770061038e09983b30b421c042c784ab01c609840da871684c30ecc35282fb1ebe472c775809104c106d617d80e3095a01f459a83b3056a2924049827b01a5038e099842b095a12ac2c7807d0e0216841d9802b00320c8c0da91cb1dd6395c04882b509a21a3438587490e761d1c71582630ba63eb4376813b01c6184408b825504962f12131c73b003200ac0da87491c561d1c0ee8de50646006401581b50e021c2c3a4873b1c5607742e992a51f5a1bb43088804826704cc2d087f505d61394289906f01260e82130c3b305620ad4268827b080504ce01f800e8207040c0994239a56e098411c82628bd717248f245e988820fea2f3c045240915e61eb831b0af117760d08c0088db15ac6eb41e98d9207a4313422b805e0074115438585c2199c42741bb837617a42f3838503760e1c8508be70bba11b21c2cb5b07ce0e1401f8c5715b2077408e81011e65179e3a081ba870b0e142f58d390376179c9188cb28bcf179c01f8c570376232410086091e42371a2f3c1bb214203845f34457916a34120ddcdcd057a06ec1c2cdcf2142226c5f341bb870a33c46e58dcd00ca272c36387ed106a20b40dd865d0df646346ba85e71b9217dc33485a90c4a16ac22b860f1d8a0b9a307d1b71b65179e35f80650fda0c6c8508be707661c0c4e586eb203a22642fc87ef04261ddc27c85151b6615ec6de43858bce17ac69c8dcb1b9a01941c28dcf1d2e193c30643858c1e17ac69c8dcd00ca485439d93911b920ef436483850ead183e2f58d391b9a199c3068dcf21422f9c4e5855b07ba36ca306c3c1062117ae3a490a1056e2f9a2f4c5931a71179e01f8c568bbb1aa474d81ba8b9f169407c45c1a16a1a321a4c6ad069103ce08e811901e612822dcc03f0231165e31786888b2344ac247912c8b173ab475587168a3b19cc4bf44af81160b72251c9ab0e49127e01f8c58888f019441f44358e1e08342e492e28827136c3f342778dc21af438088990bf2111c26386bb1d7e3c645d1409d813a10d471685611bb5027604e82771bfe104a0d3c399034e0cfe3c2872f23d61f5c19f832e886b2c5413b44139b4e197471f42ff85fe34142099398813b027471a4413877a099420943578202060c0e184ae852b0af408141d98b16122a0c4c03f019b1d1c69080cd01f2387c58d8189009e128a0c4cd210e8e033407c8e1f0915033606681890e8e1a3412885968313033410087470bce167458d8d2103121814179829506ae2d5c6c781d91af50d5e3308188852b06246908c5083130624690859083131d1c58d80cd0402179c2ce8d21052a0d5c0c485cf021210d45ab4189819a08043a38b1b1a4217a40de81891a420d5c2188899019a17a43338435137a369c24f88110ad211c42448ad503a622c46d58daf0bee1b3c3124357819a1d1c2f3859d163617a40de85b91b862dcc50a8109093e1fcc28e83570ad213ec57a8e8703aa074c6648d57116249ac71045b98e8e2c6c0668d210bd2) (q (ReplayFast.packedGroup 6 0xac08784ef047e40220dac511063e125c055862c80af00ac012802d17f647742628057203a0df202bc31f00320094015805706e2419c12580aa80af1afc263861100ad01f603e886682b317ec217407d838e06d40ac84b909be003403e8029004a005c03d802700f21cec2968719068648bc28e8f470e4a051409c8371218e43d489f916522c61854135879d083613743b987790ef63cdc37a87e5094a0b1422d865703d10a5614a8e9d1d3e1c5a15bc4d500863f1a153c5ef04de481429242a3854e0a8a04ace9501290a9e3d7811d2622141429442a3856e0472120d03d255e122a0f6c2a320c106866fc851f1c29014e7688052827f06840f6813f13de066e0f680610482156c01981a10b461b040cd8df71a96380c33086630522360c5fb882d1a4219d48c685ab1f6a34020cdc13f03da068403082410ab600cc2d186c10cb6197c6a38bf516ce37ec0cd86750522318c19b8cfe848304fc0f680330ab601840bd82a6834307b40d0855104820b243308ac31af10b2632d824183da06842a882411ba62b0c95541a1807e09040f6813f05920bf46fb81a11ab50bf61648241027e196c32e85dd1b010b2612081ed027e00cc16482fd0cb619740bd8d8085fb0b24019824103da04fc6fb866102f6360a164c033048207b41648df71c0636dc0ca8291105e05c45b442c98cb619745618d80848301840f6cb09059203fc01f808b23ea2d1c32d8a5d05fa0804197874d106e1fb41208a5d05fa485410081ed15f50b26164856d06290b262b682fd0632086c16443199e760c568fa865b12d50a9e58b82a68337045448d938d006504fe69a819b0cb604fa0cdc06103350b760d680ba85a322c405f852b05a21a2a15bc50513d9013e0278352854700ac0128633098908e603b863312e1017e02f823915662ad4116865f14e1084e01f838880bf08e4559821315722adc55a805f00c202ea132c0650de5084e44d8a710cbe2ad206cc23900c22aca02fc05f0cb60adc32f87c50f66022c01f81f301b21fb441b875104262acc53292f9190e331c100887315824754498826521262bc2109c65b007e022c15b87b30cbe017c01b80d983e629fc53892f9190e080407f82a30975017e01f80d90cb6197c37785d700be29fc260847708860884216405f81b2003c32d808b0766017c57885630b5e1fb456d91130f2a244c326803306361fe202fc3b301b20bec10d8c27203a0ad421f931b00bd0366381865d0cb60adc3d9808b14ea03e456788710402084c01f81f30fda158c16e8329105a2b2454d8309231a03643f78ad10cd216a47de85ab1d1a2b3215bc6c7011649a2079c0f309a90a2615b83150e8640cc53c84151502044432284591ef6458c42a923107060a247c68a84851329cc5378a790daa0f0c14443158b4a19c215bc743056d0bf66f7823c844308841aa40cf86ea033a07ec15901f90bae1b88420853f010414f42e78a1e16520dfc101037d049e0938eb485571c1415b42a3a03a14ca01bcca9006e0bec2ef429180ca1fb2070c0e1167d0a2673f83850d1909ee2b381ba841f0534884820e829b06548de814d18ee1e5c107414d829a083c0458f0918f508b610d8f20829b0a2463d80330c360a2413d8c7b191220b48c688350df631f461f820f032a19a427085a90cba18348c7822d189202ec1de800f029a1bb463442898e820604630855d1f262a3a13dc89b041f38145ca41f187ae0c6c2cd85ef0c8503c618a80f10d6e1ab435c870d071a14e425041ed8d9214c20b3c73b08ce28dc74440bb82ce345c05d81bb0ad2153c55889e519f9059e05d932a81fb169c0b340bb8176345c07e8ab10aba4c0467e40fd81763e4c68b40bb8f8e259c2b9855b156233f44248505047a02ec75a84a1021a17a205dc0bb192a1f1c424823d040214144b3870701fa04cc0f881ed063212bc61840fd81761f1c424823d1a26191c07e820f04f503f62cf8505005a043409b80fd0d5a1cac8df427b992a14144b381ed0d02212411e82010d7e259c72582d9022a17ec8558c31054634620f6c325022a0f1426940bb8f8e212411e82010a0a1afc4b380650dda04e49da80e501761c1c4f188e523724c2c6188309032e0ca416c874d08c220dc2028d12817702ec97b86ed0a0a0e441378755005607b40f192e10799098e2ce8eec84c339cc7bc84751ed909769228d628473196c55a4221801e37d20fdc73f112907ce0fd81f3151d07ee030835f152107ce6e081f326022a520f9c35f0ada2a440308a8e81c70ebc15e406181c616740308ebc83c32e245b9849d16ad046e08d8b06831315a46e1412da66612d2071c0cd158642a409685c71f1a0f24071820709b63c6c128823d0109038e3a3868d158642a409683c909fa171c44f8f8d09b60214071823c825b1d1c0c4812d016e17520c4c74703121a320dac3c9020d062656183c90b86041c26d414d863607ca098c2fd0d1504b694a8fa480c301843a380cd0a861a34006825101c7094c8b384911ff5021600688f5118a293c4de8085142903363a381890d0901863a38ed7007e1d1c34280cd00c240743a39119094e150a030c5b503a61d1c34288b1080208f403040318bf6135a007c0e3025a1c3c01f8131029a006c18d8a1d0062163c00740318b4200c4265414d8b4204b43a3873b029a038c38781fb05ce) (ReplayFast.packedGroup 6 0x36641cf82ed1ed207440fd409780ee00ec046801b01421b943608097015600b419d8936815701dc00d80a101a6396c2208ea8814301dc00e804905b1025e03b803b011a006c319827480371b9437f8505003600ac0178a390642117c2de83630b3e160a046c03b0dca1bfc67b85050d82023400d80ab0a3102360018097011a01dc372803f0dfe1414360823901423b24501847e814301dc31982390dca00fc37f86c10efa01245868bfb043d025e372803f0dfe1414360807b1e2a042c38684a10efa285a046ccf71e4d011634d91db075100ee884803b00f20f7201dc03b011a005c025804519ee058c135408d8076005c5eb938b018a077400182130dca14143d384c9220a058c0f08e570eda02340ce403b97ae4e2c06281dd0006084c372803f0dfe141436080ad01421adc9d68097189e0c8c23b84c9007644140f08231270e067204bc03f2716000c10980a117ae03140ee90d32102030c7a780c9019e04040948096819f126461b4097800633dc36090ff12a602ac04b40c9842629ac0a380f70461030e184819d164e2ccc5a58b43077e1ed487f8201073a27c2056c1dd00ee347c0ce88c481431b04282919517ae4e2c00186e5007e1bfc67b9215014202ae2d38a98814303140ee821319ee132488281e10792079c33e80c3033a10a40f4403b84260774019811b018a4412011c003006609d200ac0d3189e4eda001c0150076000c0a080cf00461bb428286c1248a02844728185007e19f4773848681431bb401f825b03ba028412a82cb00ae019406240a18dfe1c0c14f80aa80af3d4c12a8270802b000c10c8023002a028405680250192015c40340c98046005447286c10dda14140508cf7015a08fc09d83610b4e125c1e38025090e03ec064818b153221fa064c13b004a1bb473e8191099a02445f583d4815b005405085a7004622bc1b140a18a0a008c36080151c920504227803b000602842dc844d04a2071a050c50500461b0400a8e490282113c7254015800600ec2828707002a02840568029005a03240558249000600ec0508bbb015903261258fb6815b141435786ed015a032499393151f21032638086af0dda02cc78080ab0c7a0d341a88e80815b1c1c35786ed0a0a317424380ad01664e1405582490c7902b638086af0dfe1bb499385d1262a3fb2050c7070a0a118423184a10076028400680ad04e1028601f87010dfe02842e8850500061c1c00a86af00461bb47f3820b021d028628280030e0e005401d81171d6d00ee0a08023276a4bdc277803b08c2028438286ff0e02174464c8537027a12fc5c240a1a76a1414360862d20cd00ee97b93b509de1b043aa84670e0e3daa001c0a1000600ec09c80230dda33dc28286c11c961284089870702860a0c1738f1517f50286001803b25ee4ed427781390282008c67b85050fd2418415d841d17f6034c988833d0092010c81482b51da205ba001c03b276a04e401186ed0a0a201c3fe83a5088a000c0b48d9506b900ee0508cf7007502860508cf70a0a1b0437681510192262c0a0802311ca180c78a92a882a3032428280a10f4e33dc0ba40a18192141405084870e0e0542050c141004633dc3f481970e06028413341978dda1b040f388e482a3050401186ed19ee141436088e503ce054421480c282a3008c47281410dda33dc28286c108fe096400e80c281930b140cb80230192239467b8141036a054401180c911ca065c3008cf8836b00ec3014197804603240a886ed0d820b9a064c15119ee096400185050e0e1282001ccf70286050401186ed0a0a151c454841d0b5613bc988844f00ae1c1437f870106ca4c9c00182ad05ae04f42e840578a0a1b0402b80c882eb1c0c13341518282033c0a882370b4e0de20a8c13b0b710506155821b19ee050c0a0813b032e138a0a0c0230556039447240cf8b26008c37685050d8205440a081391386033c1ba835d0e0a07dc1c8414182a23ad4282826f036a00fc08bc0570231030e3018117003610da011c6b701863aa401180c30369008e0618023063a0c6c67b81db028204e4403837102ea08e40e7821704a60c5a133c2fb04b231aa0a0c1db06260c7c18e831b02320ccc0a0823781f209d20edce4b0187030c18e831f03b601dc069841d276a3d3c28286ed0a8e0d2c19641db863a0c6c67b82ef05f609f415840c3863a0c6c67b80a080470c6c18e80230186050667b850501261e9c02582ee8187007400b8cf701420b647258333039d008e3598cf70d820b244a081db02821acc67b82c9101a0c6c41980c3181e3c3401141db82821acc67b82c9101a0c6c1b582372726099c0ed8c0f07fa237a0a0c1410d6633dc2f082c9863e0c4c1648eb70bca4bdc08c42c999ee0b2439184bd0816253a164c7490e1a0c74014839103b9085e12a8216858b011467b88e084d7395c15a42599e9e1b7403541e99e9e0d020e3c13b063e141437691bf09421c1c472837d0c52266a0dac82b02a31c3465240c582a2031202bc0570276006437691bf06fa4f140e3825304a206d20e3c37d038e0dac22641c78dda00b401280190056043c09d91bf09de0df418f8019278a14440168fdd0b2d015e02b851102760c7c0168019004a00ac376803f023a1b0429091bf021e0964277844d06d63f743179199007e047412c813b0dda46fc01680250032))))) (q (q (q (ReplayFast.packedGroup 6 0x394c0d2888d124e03fc1dc837f0692282a00ec0ad003e03545178743118e02cc50c80c900e201d403785a3003a27f4280895d037a275206ac01f016602b4050807100ea03540788991140203ec0dd80fd0f0a1e043ae91f90b0215f42bf915b13ce16ac34886990dbe000c2a28939024a3ae207ec01f01e20354038806f0166069407f80fb037603f450f865b144d03f607e89ad0cba289a07dca0101422644056807100ea01bc28b8c9309fe045c3ff895d0e6e070472981a510f20c0410740f1815a1d0c06a80b300e201d403780fb1036206439b873302360184078857d0b56196c0d1865d0bda26c2078c0b301e103ee0568743016603ec087811b80e201d45078c930afa3f4c4ec410f80ea01cc8e3902d08a903ee056807500e61ffc3a78061025202b435e80c9014201c4039899d146a3b2c4b983b30cc224244db40d5803e22cc45f865b00c222da00fc01f118e22fc05988ad00e201d473d87fb0dfa02b40398128803f028405980ad00da01c403a806f007e035450c89a5124e329c0e487850f021cbc4ae91eb23f2043c3eb84fb09fe14042be83b313c227f42d586df0006007c2a2894d24ee0d5c90192b307e2223407f820105c2392c09b82b5083a012400a40d5807e02cc056807100ea0354653878123f239ec507865b045a281206accf701660284038807500de240c4c68e7b0ffe1cdc7298985133a02b406480a10cba24344c040b3815a1d0405980f701aa25ec1d980ad01f628bc9c989e10a9a06044fe40fb81aa02cc4bd83b3015a032413140f79f1a02b206ac0b301420e2c06a88c7007e3f6444b88b301ee03ec453810510ba046c2a6828d1155046e47580ac81f7035401f811b112d0356059838b015a032407d80d5026628bc76a80ff01ee249c29a8164826700fc7ec820f0237367c07b40d581f601c4037811b007e3f6410780d50375046e059807100de278408d87cb0e5e394c099411b8166462c09940fb81f601c40378073194e1d843c092d323160e4c1de80b3015a046c099c03f124d046e01f87390bd623ec48581530ab207ca07dc0a100e201bc450803f1206462c3e5872f1ca626146cf81a4819b00fc0a640b3815a0284036807100e602cc07d811b12e6267476587cb0e5e329c513859d0199046e05980ad014201c4039813302821d040a1895112060e4c3a983690235050e03880731d9623fc32e87f112a9050609980b32316050432d8968828302b40598133231602844a880fb00da01d403980610176329c3c3872f0cba1bf43eb8955238e075c22a8277125504ce056807500e61f2437e8129a38e105422a40fb80e201d4039889d117e03ec3e486fd0cb6471c45b8455203a410c10087df112d03ee050807100e6227476588a0816702cc1d980ad019203ec3a088550b3a167c51389d90a9a04a207dc0ad0cba196c11689b08187267432e898081670ecc05680c90b422152056c0a11342230c0598a2b194e1e048fc80ad142604cc06140ad918602844d080b31456329c3c092d301f602b209ec00f098504ce038807523a2324c73d89f913ba00ec52b4129830227ca08dc92f078224aa06bc06d017e0d0c0388073174a439459b80d701b60d3c1a6876a822f01c403a80731322280405d81bb1ab23b2a087c07100e64b4c087898d14323b2c4b0410fa5a647e4038807500e639ec2bf8e7912f503363a18ebd0a860332085c06110f902862c980a0819349cc76740a1814202ce059865b149902ce0308a3a8143164c064807500e202cc2c98a130142277464987ff0e6e01bc72988c281f7462c06440a18166164c07d8889142601c403a806f1236248c0858a57118602840d1895d0f0214048fc92d313f215f48c586e50b562de44bb40a1814202cc2c98a1300e201d40de85db0b26042c52b80fb1112246c49187ff0e9e462c5558976821702cc050859301f6222448d8923142601c403a8e7b0ffe1d3c8c58977149a197448989ba81f702842c9856513ba03ec2ac89f881f700fc05080b30b26284c491806f0d8203ec52b803b11860d5c0a58949066225da07dc07100ea39ec3ff8737037e230a07bcea3231503c632d8a048167164c05940cf8cbe22fa059c8c30166032601f8922816702cc061c8f30cbe2932059c0b312622772059c07100de394c3c092d3231602b64bb800f1376197452640a18b2628aa04bcca7112d023616e820e800b018462e85a30046056c69088830076000c67b86c1120219d40024045883a176201dcf8d0035007667b880d148207e200dc00300364424019401ba71600fc0018cf700760234050801b124a28b44d1894b118a366418581c9077a1ed41008142803700ec046801b0c6613a400e82f900361b9467b8505008a02cc137870d073e3da460380be808b1b9428281cd0a89007601d808d003618cc27480970dca33dc282801d015a02cc2a280451ed102ce3728cf7026e034c0228f69017e11742a0404587b209e402240ad8076025c046801b015a18cc27480b3096609d400d801d026e034c3728cf71cb611040ac82b106f6392c29d80f1241d02b601d8097011a006c00e86330dca1bfc28286c10a8e02b420e8c4f126e113c0998cf8815b141401d86e50a8e023400d863301663b24230816704e9007667b801d21160b62055c21b192102863728cf70e7e41041e785c90b96) (ReplayFast.packedGroup 6 0x1160228051015901160cd80ad017201146908c7f02be3cf42e19367166d011602280b300ca1fb405680bd0ace202205ec03f00c2000c62e818f01f1011605980ad00c201943f685670ae6375c58280031d6e31749da89d7008902e605980ad00c2099436480650fda2fca059c0ad00c2099436486c5105202cc0cd929b0b8a4e2c2328d21201e306a059c2df027d02b6922819b00ca1fb405680b3000602e4424856d182219946cd40b98166000c03287ed0ada1e9471440b380ca1fb476640ad815a02be2b6827a815b15b401f800300fa1bfc13286c50a0a013c36480ad242a388a056c73b007e1bfc3318c0b0b6e0f5c1dd80ac809f1b048dc804f0846134a009d2f10331000611780010025029e00092a2814b02940e181c11a9d029655f81c915dd028e38c8f8d00e5027e59283d28137137c1eb873b272219e41e540978de620bc3d9809b065e03bc04b409b8de620bc3d992f9167601d4677409781161bcc41787b325f2342c32e8ce680eb04242b1832f02ae4b22039c07315ee15cc2b7855d1c42383c8198de880e701cc03a88eb1c4101d650d85670ada156c6e28e0f1bd20bac28440739f260af471040719c7a3f64713406f80c209d2036cb0700c216ca00fcfd90dce27fc33d882907a202fa00ecb070b660eac030827315aa37fc392400b80c20cd42c3816b009604747d1881d00161bfc353870121960e02005c335023a148430880610096046436092eb07021b04374837d04260ffc921400983c2061c6c24001800200240058661136d002e32d80008013000432d80010012198c51388ef003a007c1f38033027e158c00189d88013007400f83e70066002441782910186294a004c03f0f5a1f142d2800100e201d404b8663001e23bc507867519261b044ec4001803a007c1f38033001200045298291105e1d6c51a8061144e329c45f40098002007400f83e70066002440a87950522099451f86c9027e1154036801d1092159c4f04009803a007c1f380330002002422a800b016601b600e801f07ce00cc375808b00ea01bc03986bf0bf24074121809b0e060c6c036846f229a417c1528d0281370074045801f07ce01d40399289229a0f8404d406d8e0217e40968899203a1afc00e801f07ce00cc375808b00da01d4039831b0fde1e4c75f821506aa07bc8a6400b803a007c1f380330002002422a806d00e201d4039800b0be61a3c34a869704ca20bc3d987c50f5a027c35f901d0192080409682c70afe328c1ca83290146003c10a88fe814700fc487409f803e01c403a8073147e423c4b4800f140a324c2c089d1173a27aa005c01d003e0f9c01980010012115403a80730cb2197c333800b147e239c04f882f0521027e064801f00e201d403987c50f5a3b2c4b483b3001e28146498e7b13a2240450f400b803a007c1f382268013007400f807500e61b248e38265147e20bc030875b145e329c46340018002007400f83e7000f00cc030807d027d000690a8455000220bc40987c5007e007400f83e7006601d40398a35015e17dc1eb90110cb1000600e801f07ce00cc13286c9027e1154061800700020c6c05c86ff003a1c7473592a0800f1bbc4d584a305a64a82000c0cf003a007c1f380330dce07d400080c107b60892000c1f501ae007400f83e7006609943648455027e0d0c0038281141a00048eb8c3520f50006143800900020294038807521b643841048234800f007400f83e7006609943648455027e1b2c1a1809f014e028c052807100ea02f41ed867f0fc603548708007217e002c29d90f881af007400f83e7006609943648455027e1b9c06781ef03ea4cc4944913526520a9405e8225146203568eb836d20f5033e00e808b21da007400f83e70066022c09f86e700ea01cc9389257237e475c8a640c3803a007c1f3803304ca1b2422a813f1fb2207c5148f9f1d8e10440c885cf2516035a00fd245003d02ce32e89b0815f468448b40ad901a03e2050ca930441025e0ca918b12e5007e450899d003e197c46a401f818600fc481807300e202843ef8951001e263400f89850b4e1b0404b801d0cea000c4c8855713110286050899100c202b2050c201014202b64ca865b13390286061801d0ac637bc4c240978066007600e80a1019e21b401f8903015e02b404b878523d6060c918892e812f007405080cf10da00fc481806f015e040403881a4803b007404b80b3007e232a059c097015e007405680a100de0c9c06a88e3039202cc43081dd02020d5c467837300e201bc81f90d30bce4202059c0af003a025c06a88e3194e1cbc3eb81c9015a0e1c05988cf0f1a1e4447b40d5812e007405680d5123a218206ac097003a02bc056807100de0704080819f0f0a47ac0c19231119d033e7c980ac812f02b47c980970cbe221204bc0cf007e02bc05681c101aa083c04b92310e5e23ec3eb878d1f1a249a06ac0af0382033c056807100de04040cf87850e5e47ac3eb8183065e035414b905c81ab48c449c40cf815a033c331891d0215033e06780af015a01c403781c10202198c0cf878523d6060c91880611279033e01f80ad123a07cc819855d121502ce91880ac815f00740678890803b03dc00e401f80e201d403780ae803b02cc05680a100e201d4037801f01aa286446389a5145e00744f08c9309fe1ffc4ae87370382)) (q (ReplayFast.packedGroup 6 0x1c50840c18142478a05fc56d011f2e1c70e865f00423012044c0210011020e0308d0680ef00345254069820204145ac401f801a1b9c1eb806909be4e4445886790b6e0c6c39d8703001e2034445915d011e2ca421e8077003e173203bc00d09be0c6c1368b9d0af207f4069405d868600ca01ec03f1909005e0d08b82801b16fc00680c300ba022401e84f10b0a005c0678e62802f095c7a5800d00ba00f412b84f10b0a005c044403d8112030c17d80771cca3dcc129803d010501de04480c308f201dc7364089818602fa02ec0c300ba093c1268e5c80bb031c006870b0222031c02e86bf0d7a02241a382fb013a1924609408981120304061808b1ce5030606380c3001a1c4435e809d01920f7c06040c78d421a7431c80c718a5032606186bf0d7a1b0406440c7801a030c38886bf0d7a1b0412782471cee39cc728808b018e2c4c064c44b05e6398a063c08b018600342048e690d7e1af41a28ec11cc6396430586551c71030e0618711001a03240638b1281931afc17d926e8187125428d405d801a1afc350869d0d821b0c143805d0456094c51182470f6e11a413080c320e23992061c4730902398a02ec0c900ba01de12b8f4a80bb032402e8077018639b47b984811f15032602e8077050e00f417180c3868a122a01ec00d0e2200f406180c788120d1426540c384ae3d1412b84791ea101de00687110d7e1b0474580771d06112c58984cd1d0a107c23d84510086391a03bc4851d21017602e807f050e003438886bf0d8201dc06380831626112c06480cf0186398a067c48d090a39b2064c6bf0d821c44006807f050e017403b80c701062c4c225825709123d0a041c7110d7e1b047b9848509263d8c0418e64818f01dc03f800d0e221afc3608f8b1ef22c4c22584831ed901de063848108ea01dc7b640c788fa02fe739808984ae3d42041c44b098a248405f4077859a1b04490827e80bb01fc00687110d7e1b0402e844b098a2c4c03b80830902248404480bf808612da044ce59051e394202ec07f001a1c4402e8089162611c403b40898d7e1af436082f30116020e783828f1e5d01de77e828f1e49017677d828f1e45016e6008338802f12147a1400d86061afc35e800d05f611aa006c05b0e221a94389870b0d821b0c11f8beb20ce136c00b8025001a21d4090858a80b71afc36086c305f6016c03d8077001a020c0448f071e5e3a4404f828f094e23c447c88ed0cd23e5202dc05b01be4f1a02dc05b01120c149e3405b80ba02fc181805b0d821af417d87110d7e1c4c38586c3018e0194109825f0a5e047c14a40c79e0e09447a8405b80ba02fc181852d0e221c4c38586c10d86080412f87cd00ca016c08e858a817f0c0c05f82fb0d7a1afc23540c389263d9a044c2fb0d7e1af4361800d0106022478340c19caa39943118e76817f0174352906680bb091c16782fb049a030402e8f51017e003461640c1860a009c9e340bf9dee3d440328202817b0f0c185832b080e1ec205cc003027d02ce04f8f8d1ba902b603180ad248e027c78240ad80c6027c9238ddc80c7018c04f8ddd0e7206ec0568add0ab206046db40ad813e3dd46ee406381023e24056803f032a181404f8e2f1ad62e2466b81c90e764e6c8b081710f621f4c1f683bd0b6e3f3c04e8e1d00c6088a056c09f24623c1204fc03f057a011441787b305d202b4059809f01720fa40ca40b98cb602b204fc09f016602b432d8eb2816702b47ef9245013e0af402288370ea2014c0dd81c907e20b840cc40ad815a02cc44d92608167027c0568a250cbe158c44d8c08815b4914003409fa48a0af404f8081105219ec0cd85a51fb21dd459b89af2359027e04f806124dd027e15e9245007e018404f82b309be083204fc08110521cf41e5408180b21a74040809f19ee29b204fc6db0dce0af404f8e088103016437382bd0101027e030805881031b6c03740638bea17dc71c40598dca1b6c6fe40498a4e13cc2954029a3ee1d0476b82512345008601b804922120ecc03e802100521e5c17d840f0766018a024c6b71d3500a603d8017005202d406380848043016404f86bf00420c6c381808109f217ec35a83b3184e0bec10d82b500920e8409d88a8813f016403e802122121e5c61382fb1d36086c35a86a90bf60ecc15682b5263609e4024854b07c603d2042c3e30d3501660108061045a0f247c0805880fb0ecc74d86b7267a027a02cc3a31bf9014e02c805325e501665978d3b1a7a08b497e405380c22dda023cb250e760b42009c73b245e2c9433d806100fa002439d869f11b1002639d803f248a02b400480130b3e10d49c94013a48a0184004807d00660bd498081631d32004c0068a15149e28b44de849d09ea45fa009c8670013066417a9363015a2c94258803f0dfe002400981930b3e141c27b8baf00b20a9a009c0090e760bd40568b250d0a19cc9b18419008e12c405986ff00a601640428013047901669b18bfb0bfa47843b484b480a7076406f9384808f011c06d8f1d09c5002617a8b2526c610640048107164a1cec91a80590659002639d8061015a2c9492282570012253c029400984a20bd49b18ed5048a02cc05c816f0e7648542af823d013a093478d9277010a0024842867909b502e6030838081673e24056c6db248a1b9c01986a9038a264a028c37106b5) (q (ReplayFast.packedGroup 6 0x75416d88a90bc6179401f820d0c2601ca00bc0af009a0af409c86ed0006141486581931ee2005c5e383a501f1013615e86ed0dfe00fc922809f000614149c5804f129e03e42d381e3074900ee1db8074802f1c042cf80c88023097470480111c7a005c6fc8087000e38e432e8da101be155471340178022021c1f38e3d002e3c3c026814919a6000c1fb40178022021c0038e3d01be01ba008c0111c4e016c6fc8017003a00fc6418b83020249146b181c100e2305c01d80ee80b7005c00e80110ab2389a008c017007e004464140179c72214c02d80691a3a2e0c7ec80071c7249146b1803f1906197c60b81b7037a005c660406980b63f642d280a480b7016c2d09245007e01a4007820c80b7020c02d803f190649146b18e27000e2e0c02680831baa04240388c1700da13fc51e873b02c6395c71c868b0ce602746b785f70f82334a041c06d0b4e030c704406d800e4914713803f190634745c1804d00da2aa407f8dd50b4e3ad40414087810e003c13a408787ce38f468e8359010e37e40478e27009a0632047c6d1170600fc64180e710961c842d580d7039605e404740d79706320c073884b0e3e0c3427d86190c9638e2043c087242d023e06d877127123752043ce3d07ce34741ac80d907ce005c3b881b102f2048c02640758e9201ca00bc3e7170628f407f810102122c0c6ea80751c4e001476a85a31bf2001c05f8d1d002e05fc77a85ab24121ffc3a78ccb1672334a03acb830212375407f83e700ea020e2aa8df880eb405c011407187320cfc92c401196062e0c08080830b4601c40088d1d011e358c0e080bf034e305a008c0070b4604040d6817f19821ec43dc81c123f24b4c3978d631a0a069400882931bf2305c9048075071d01c62eb8b031706040403880d71a3a06b43d987d314d20972041c5d716062e0c0808dd501061c04038859d01ae34740d685530f621ee43d98df925a61cbc3e9812314d205e46b18d051ca6021c1498c1681af167405f813c81072c0c193800701ea34745c181010e8e09d403b85a5182e020c6b181c10732035c08140f59baa2e0c08081ad155205fc7c787b1037a358c969874b170a0bfc26140f18ee206b40bc87b10eb2148a077c5651ba9037e1f3857501be34741d987030145037e38c838b000e2e0c0d08d63078200146ea817f01b2036e084877081b300fc64140d78cde17c206acfe300520b0c7f18d371a9a0af4022882f0f6600fc61d80d5157a055410080ef065d03560a283b4801b00340f840cf801a1032064c00d0951031e0068416818700346e840bf801a19d205dc00d14d9028e0068908811f00344b14087801a2332041c00d12b501d600691c880e7003438b406d970601346418cc11a3901a60068a9880bf003409b853f055d001e02f808f000e247402f8069000e01b4039802915e101ce3318069000e2c5453d405f80e602ec04382bd00ca020c02f80f9040201d46df86611ae501ce006805f013e0af404180a3008a01cc05d8337010e20bc3ad8065000e169405f8dbf1a0e042403a867517fe3cf414d8fa0817f0034022882f0cc605c45f2867519dd02ee043812e8147017c92280978ace014a041c007007e025c01f805f248a30f404f8073000e0af4022882d106e198c330918d0ea22e4c62387470b4a01dc617931f25263ed202fc03f000e020c15e804500ca20bc02f80f9040249f43d9880b0c7e0ca407f86970532390a02fc00700be028c20086328147003404182bd248a01140518663106e001c2d18069157e298453d867501b2039c0398cf71531017e02f80070b46029202fc0bb004e020c15e9245008a198c41b8751000e1bbc0348bb500be33743a38b39000a275469081bd1e5204c205dc027010601a457980070146020c15e8045105e1ecc97c830d0cb62ce492280731aaa20dc3a8882f0f8a4c7c77283f5211d028e15e8065000e168c01f924500d230f40f98f3d02f602940de8073029e30ba041c007007e025c00380a3000e018400385a30106029400382bd008a20dc9228d5100d22bc45038d0701ce2ce403940a5801a19d461c4083801a0af4022882f0f66001c07c820125f20b5433a8082814701845b7409780c231b2034c00d0176025c03492450ae6355c0e080a50202001c05185a30cea34340d8807319ee211205dc0690ae60a72052c069007e15cc63840a380d215cc0c4409780d215cc5b9408780c2001a034c007206601a42ae8b6480d301a40038087012e028c75b80a48147025c00380690e8600fc0a2902d0146029696092290db601cc1cb855d1979028e36f8ca50545025e0039245206615746a140878ad2001c819855d1b6101a601f80690aba317a034d033000f00fc003809700d22c7c10780a300e6021c6128ac72602317a034c0072462001c05180bb012e001c03980a516da2cb4530830b0786077c09580ff00d2049c5b240a58176001c0528cc3154215649808cbc814b02ec92280a500e6025c003839702924c042d640bb9f26001a04bc007248a025c7c98abe812f49140038d4f0ab24c046a14087a462001e92280071a9e355c922803f187a158c02980331aaa022c32e865f0cb634b45e18d510006030452c81a9010e080404b4007a48a00fc05f820f16da38340198045000e01cc19b80bb04f6382c01f865d1b1203045fe4007a48a) (ReplayFast.packedGroup 6 0x2592012c0010032006c1eb86e7149e1cf402480251cae081a012c00100c21c6a00dc001007e065400c8b8919ae006c6ee81b327361ee439880251c5e3f64003935300021cf47ec8061002210ec6d58077187100960008b89007e065400d81b3039200940388c1e804b000401f81951712006c1f385d700c600440d98cd71bba4e6c3dc872f24b201fc8f882e10155008e0008e088033000400c802300c238ba011c0011a4a00fc0ca8b890392006c6ee8081247a2aa4522854d0f66001c0bc8e010fa643642e481ff07d9006e0448019800200440d58001003238bc000806f14aa348200cc00100220f9c2eb80630036005e94b80018032009407c8def0056005c00c802501f20af40008f3d004618cc1758a5c804700ac00b802f248a000445c89970392288200bc019004a03e415e802b06e2169c9228017005a10f42228023238a05840f685250d5613b4200894e8047006401280f9057a00ac1b885a7002e008c01684451e3e2c4c196402d8032009407c82bd06e2169c016803307be08fc12f4033857a0dc47f9402d804a03e400c85a700464adc0338b13005900be15e837100ca442a015ccbb004a03e400c85a700461d1c70c8019004a03e401f8477248a1d1c88c8377004632640178900804b009415e8065007e008c030822b0e8e00642d192450056031c70c802f84420eea015c025007e008c030822b003214dc2ad802e804b0af4022882f0f661d6c0158065248a00041008023007e009407f81b908460cbc1b881ef164631045cb80cd227e0a4c92c40258056009400c802b0002405c52e402b803200d43ee82bd008a20bc3d9806504020064377861100560ca4184803300ae23941c0403380320af43088201008a20bc3d9802b06520c2403283711ea6239409f402b805600ca01ac02b057a011441787b3040203fc1978033804608a2016c01906de0af42d3803f099e4e5c26a80f30d56142c1b884ed02ba3fca015c2f5003100969378023857a02e400cc019004200d200cc023006a000400c8adb0ac62c5457c4019804a15ac3639245000200fc0298023006a00ac04f886500ba2d7465a81c100ca011472f9239105e20dc00c83bd061e1d6c3d987511ec20cbc1f88dd302f2197401c819e804b027c000846c804700d4010803b004600d40008025162a2892012c025006a027c0008b150c3d009601980350ac62c54022882f0f6600d4015803f00022dd4012802c8077442401a4023806a008401a809f0002375c4e682bd007634ec0578747007a01943638035050e0c442238e5f0eae139c0d78022807b188403b89c6807700d417b80ae806b00d414585ff006b01842b39260805700f4015803f190100ae01f8001007a127c01a89f705f600fc015803a807b008401f81950cbe01845c8803b8ac6083a01ac09f007e06545cf809f0002008401e402f800202a200cc0011bae014c62c801916b900b6084808c8057022c1348688804b022c18d83b300021fb413d865d0006364c6f5800f0af6001a00cc33719e5000633080010032196c69980e3004a000463740258b12000415e80f90f560112011c0d10099006600080190c0a1bbc01a83e7004604fa00cc2bd007e0004022882f0032198432d82e90f660fac0ca40198cb6273c000c03500021c0c1d98025014602ba000c0190cb6156c0008589064e0af4022882f0f6600d43028bdf168223045b492f9035a33dc001820101fe1fdc17583e51972180c06740198cb600042d087010b120af4022882f106e00d409f8003013e05c46ef8cf501ce00ec02940018b120af4022882f0f6620b4003801925f20004303804e80030004012c2bd017200d2000c2bd008a20bc3d98589003206b407f80010ace181404f8025020200ac5708dbb06e204e400b816c80570af4022882f0f8a162400c800702fe4e641de87b3035a040401a8567106e181407380531d7632ba012c0350cb62d7c0018b68803300d400c82bc80030af401a8045105e1ecc2c4800101fe06b400cc0b90ace196c67a4001806a1814000802b003200b40178451004a3d3c7e1806b09a202c41428098804b0af4000802d0c0a006418f802500560dc409a84250c06033c09f402f8002009401585a7056d000615e80350c0a00042188043008200bc05c845080830af40328045105e16240f582010cb6001c2b387c5106e00d402080b9013e377c5af80e702fe115c029404192ea33d44c580d280030af4022882f0ace16243d9803500020804020820b0cb64be40288cf48003016c92b8035057a0d0c0328045105e1ecc2c48f4f06e2000402a813f03ea0dc4175843880ab00d4048809301290006150824f0b22447c8af909f21ea44fc02a81e5040a10cc07482c10001016e01a84d105f60872028c5a7099e15c201ad2450069013e36582b8806b15b401a8605057a011441b804f007e0eec02880bb1902196c33186050f4219ac61080e71771014601f8661057a03e41008045105e1ecc01a866311b60ec2027c6630c0a05da026c2bf014d00d6302926f001e30e430286630ada05da00bc2bd002e0dc4026803506363a3c1de804f00ca463c3339118809f0af41b8804d002e00d418d8e8f077a0bac0ea8045106e1d440de83ed134e142404b403583aa01441b881d302721bb416d8547115213bc02792fb047600d2027c13906e2)))) (q (q (ReplayFast.packedGroup 5 0x33dc141401f803a0fcc060401d8006032c076817d1056005e00187150a42005c00e84d700621adc35485fd0bf2007c0658bfb11ba0a8a00fc00304664cf416c401d802e03b429087150006012c8f086b72772396a00bc0e50a424782001d231002e21240018018802f48ac0018022801f15d42e840078b3e001a006c0b31bad00260009172800b197c0024001801e007c00b800100b21b6c00440018e761a3418282e1004a00349148047003a0002012c73b0d1a0f3c5bc830708a63e92006c73b0dce137c1eb89ff1e620124209800c80130024011401f80fa3e3400940018002198c015401d802e00fc014800900ae013c0228055009a47c4028400f9f1a001400780170cbe008c00488fc801f00dc00740179f1a0184009c00f000900460028021001f196c0004005803a0084007802d0086169c00e8005017e00d402080110072000c00b4005808200ec0038013003e491401e80250782007400787c3005e001400180328077004c00f9245007a00940078041007e0654073884b00761d1c76a89d501fe322a01dc01d001e491401e8013003e00d400882f10072000c0174033802200e2016c661000100760209245007a00b40078073006a072400c803f032a01c407f8f3b0045004601a9245007a004c00f8a7d00ba01d4034400f8022001c00e8019001e00940118061006a00ec922803d0026007c0208cc70fa61ecc91e85b0803b0044003801d006e003c1e4401da48a00f40338035008201bc00880070076004c00f803300020194007802517be331c3e98171032a0844031801c80cf01b4008800700ce003c01240678b62004c00f9245007a0f040208011000e00ec03380e701b606c44258179037a048c01786d125ca1c82037c011000e004c922803d003e00e41e186d3007e06540338077017a00d4017859d00de1434078802480ef491401e8013003e0104033876480eb004c00f9245007a29f42d5800f1e2200940bc80ea8023004401a856100750046008807380c2008a008c011004a01be1d98703014601b2008c0410076004c00f9245007a0f040bf80db0b610006000801080db0004037401d80020072035c001018901a6000842680cf00040d94065800209d2031c00109350176000920c80b700044de40578002249202ac0011295014600088c4809f0004516404d8002277a022c0011345010e0008daa808300045c4403d800235aa01dc0011bb900e60008cd6806b000471740338002293a017c0011c0100b60008c1e8057000447a40258002349200fc0011c89006e17a80198002264a009c001002649146b540138002009400c801b0136004c00880ad003e) (q (ReplayFast.packedGroup 4 0x1400881bb1f1a014c62a8dbb002e005400cc3730009005e00280110376140c922800500a63e346dd8c55002b32c41cb891d15ad00460088013000236ea008d1ef000a004400992311961004e980800480234914002805303921e343e8918d01c1003e9188004801715642a981ba80133c2400240078052001600880130036004c0108061000a23f2001c0032602004a001c00b1c9611249b1800100163adc98080031d6a1c340038015002e184400486e910a2003c0058eb726c63ad43868007002e1c1c28287150002000c2a2854100be01ec05a80cb0d1a0c0c042400980163ad43868eb726c6112400380032602005400b86110b8200240b781731db61a32004c00b1d6e4d8c2248eb50e1a001c0019301002a005c09b80190e1a002200cd363016e0fea00bc001203a12d42af85fd067649e48dd800e802b4914109801880174c040018505002e005400e80610942002c922801983ba01ac885848f0031007600b882b0882043442480150042041c1fd4015802a0aa200cc21303ba01ac8834015800608cc089801f002e00542fe8022802b005c001801d046620ac2208113022a03b4282801500f23cac29e80a115fd0056980801700060074119882b0882044c00f80ed0046009c00a8018804720ac2209301142e01ec02d86650056) (ReplayFast.packedGroup 3 0x49146c8402983020012013d2c5000900962dd80048047491406a4021a48a014a00fd245158100760058a5e8037001400a838703e615a40058b1c802f1d0400240158f060012008cf930009002e008800f002a005c002924500a606ec5638f9300162a7200bc001000a3e4c00a81bb002215645704015800a00547c68011123a15745704015800a247400280110052005400b8adb0cc60a2200bd245001e014c1cb8cb7000a00a46c64015807e15740f94011800a00540088007246232d200ac011248a00140298015002e0e5c014800c802f00140148db513ca2b6a00ac0050052127a008c03f000a00440dd9033248a))) (q (ReplayFast.packedGroup 2 0x1f4406e400d8006007400c800d0aa637ea004c0090006003c0038cb500222a8c00b80290aa632fa00cc01905c9006e001801a8017000c0058b62803b000c01085530045005600e8003802e009400a80030481005600b80150d1900663338026802b095c00a4009802a006400486051381001614480048057) (q (ReplayFast.packedGroup 1 0x1c3318011000a000c00983ee8003000401080190015001e0048017000e003c008801b0052000c1858001001a2b6c582801f00562b9c2a6840715f2) (ReplayFast.packedGroup 0 0x3f0012004400d8005002a000c00040058ad2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34988 : (runProg 6 (evenMask 217) (s34988,get4 s34988 0) p34988).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h44 h46 h54 h64 h78 h79 h84 h104 h108 h116 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s34988 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3752,Z6855,(R u1 Z4 1)⟩,⟨Z864,Z4623,Z864,Z864⟩,⟨Z1644,Z5287,Z1644,Z1644⟩,⟨(R u121 Z2548 121),(R Z5812 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z262,Z4031,(R Z7072 u28 28),Z262⟩,⟨(R Z1073 u117 117),Z4779,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u36 Z1828 36),(R Z5404 u117 117),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2877 u117 117),Z6068,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z452,Z4260,(R Z7445 u28 28),Z452⟩,⟨(R u120 Z1224 120),(R Z4890 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2095 57),(R Z5555 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6380,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z615,Z4427,(R Z7842 u116 116),Z615⟩,⟨(R u84 Z1437 84),(R (R Z5043 u78 78) u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R Z2321 u61 61),Z5719,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3451,(R Z6656 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3830,Z6894,(R u65 Z26 65)⟩,⟨(R u84 Z906 84),Z4652,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1694 65),(R Z5309 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,Z5837,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z304 7),(R Z4071 u78 78),Z7137,(R u7 Z304 7)⟩,⟨Z1105,Z4805,Z1105,Z1105⟩,⟨Z1888,(R Z5439 u117 117),Z1888,Z1888⟩,⟨(R u121 Z2951 121),Z6134,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4300 u117 117),Z7531,(R Z491 u78 78)⟩,⟨(R u121 Z1279 121),(R Z4945 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2180,(R Z5577 u117 117),Z2180,Z2180⟩,⟨(R (R Z3234 u61 61) u64 64),Z6460,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4463,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1487,Z5208,Z1487,Z1487⟩,⟨(R u126 Z2382 126),Z5741,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3519,Z6720,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3881,Z6937,(R u65 Z64 65)⟩,⟨Z958,(R Z4695 u117 117),Z958,Z958⟩,⟨Z1746,Z5346,Z1746,Z1746⟩,⟨Z2665,(R Z5865 u117 117),Z2665,Z2665⟩⟩,⟨⟨Z334,(R (R Z4108 u78 78) u117 117),Z7190,Z334⟩,⟨(R u7 Z1141 7),Z4832,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1931,(R Z5477 u117 117),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6212,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z544 u79 79),Z4351,Z7652,(R Z544 u79 79)⟩,⟨Z1340,(R (R Z4975 u78 78) u117 117),Z1340,Z1340⟩,⟨(R Z2236 u108 108),Z5616,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6536 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z770,Z4556,Z770,Z770⟩,⟨Z1557,Z5238,Z1557,Z1557⟩,⟨Z2430,(R Z5764 u117 117),Z2430,Z2430⟩,⟨Z3575,Z6767,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3983,Z7037,Z141⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4743 u78 78),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1805,Z5383,Z1805,Z1805⟩,⟨(R u62 (R u54 Z2789 54) 62),Z5996,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u71 Z368 71),Z4224,Z7326,(R u71 Z368 71)⟩,⟨Z1182,Z4867,Z1182,Z1182⟩,⟨(R u7 Z1993 7),(R Z5517 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),Z6284,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z577,Z4391,(R (R Z7749 u28 28) u104 104),Z577⟩,⟨Z1393,(R Z5019 u78 78),Z1393,Z1393⟩,⟨(R u44 (R u36 Z2253 36) 44),(R Z5639 u117 117),(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨Z3373,Z6600,Z3373,Z3373⟩⟩,⟨⟨(R Z809 u79 79),Z4587,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R Z1603 u79 79),Z5267,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5788,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3647,Z6817,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3763,Z6863,(R u1 Z13 1)⟩,⟨(R Z887 u20 20),Z4630,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1651,Z5292,Z1651,Z1651⟩,⟨(R u54 Z2573 54),Z5818,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨Z270,Z4043,(R Z7077 u104 104),Z270⟩,⟨Z1077,Z4788,Z1077,Z1077⟩,⟨(R u44 (R u36 Z1832 36) 44),Z5411,(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),Z6080,(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨Z459,Z4276,(R Z7450 u28 28),Z459⟩,⟨Z1235,(R Z4900 u117 117),Z1235,Z1235⟩,⟨(R u121 Z2117 121),Z5561,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3199 126),Z6404,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z625,Z4435,Z625,Z625⟩,⟨Z1443,(R (R Z5052 u78 78) u117 117),Z1443,Z1443⟩,⟨Z2330,Z5725,Z2330,Z2330⟩,⟨Z3456,(R Z6680 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3841,Z6900,(R u65 Z30 65)⟩,⟨Z910,(R Z4660 u117 117),Z910,Z910⟩,⟨(R u65 Z1701 65),Z5321,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2651,Z5842,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z314 7),(R Z4084 u78 78),Z7151,(R u7 Z314 7)⟩,⟨Z1114,Z4812,Z1114,Z1114⟩,⟨Z1898,Z5457,Z1898,Z1898⟩,⟨(R u121 Z2955 121),Z6158,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z499,Z4312,(R Z7588 u28 28),Z499⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z4952 u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2187,Z5586,Z2187,Z2187⟩,⟨Z3254,Z6472,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z707 7),Z4520,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1497,Z5213,Z1497,Z1497⟩,⟨(R Z2396 u78 78),Z5746,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3545,Z6732,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,Z6950,(R u65 Z68 65)⟩,⟨(R u84 Z998 84),Z4707,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1758,Z5366,Z1758,Z1758⟩,⟨(R u36 Z2680 36),Z5956,(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4120 u78 78),Z7258,(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),Z4849,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1959,Z5486,Z1959,Z1959⟩,⟨(R u57 Z3020 57),Z6232,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z548,Z4363,(R Z7671 u116 116),Z548⟩,⟨(R Z1364 u28 28),(R (R Z4987 u78 78) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2240 u108 108),Z5620,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6548 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨Z774,Z4563,Z774,Z774⟩,⟨Z1569,Z5242,Z1569,Z1569⟩,⟨Z2439,Z5769,Z2439,Z2439⟩,⟨Z3594,(R Z6783 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3992,Z7044,(R u84 Z184 84)⟩,⟨Z1028,(R (R Z4747 u78 78) u117 117),Z1028,Z1028⟩,⟨(R Z1815 u100 100),Z5389,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2836,Z6006,Z2836,Z2836⟩⟩,⟨⟨(R u1 Z392 1),Z4232,Z7337,(R u1 Z392 1)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z4872 u117 117),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u71 Z2016 71),Z5536,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3058 121),Z6304,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z586,Z4399,Z7779,Z586⟩,⟨Z1424,(R (R Z5025 u78 78) u117 117),Z1424,Z1424⟩,⟨(R u44 (R u36 Z2257 36) 44),Z5645,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3385,(R Z6612 u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z823 1),Z4596,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1614,Z5271,Z1614,Z1614⟩,⟨(R (R Z2502 u104 104) u108 108),Z5795,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3670,Z6822,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3792,Z6868,(R u1 Z17 1)⟩,⟨Z895,(R Z4636 u117 117),Z895,Z895⟩,⟨Z1655,Z5297,Z1655,Z1655⟩,⟨Z2596,Z5823,Z2596,Z2596⟩⟩,⟨⟨Z289,(R Z4055 u78 78),Z7083,Z289⟩,⟨(R u54 Z1083 54),Z4793,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u44 (R u36 Z1836 36) 44),Z5422,(R u44 (R u36 Z1836 36) 44),(R u44 (R u36 Z1836 36) 44)⟩,⟨(R u57 Z2940 57),(R Z6094 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z480,Z4284,Z7458,Z480⟩,⟨(R u57 Z1248 57),(R Z4926 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),Z5566,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3205 126),Z6424,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4443,(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5198,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2339,Z5731,Z2339,Z2339⟩,⟨Z3489,(R Z6704 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3860,(R Z6922 u28 28),(R u65 Z34 65)⟩,⟨(R Z940 u20 20),Z4672,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1712,Z5333,Z1712,Z1712⟩,⟨Z2657,(R Z5849 u117 117),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z321 71),(R Z4093 u78 78),(R Z7164 u104 104),(R u71 Z321 71)⟩,⟨(R Z1126 u118 118),Z4819,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1920 u117 117),Z5464,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2959 121),Z6172,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z518,Z4320,Z7602,Z518⟩,⟨Z1320,(R Z4960 u78 78),Z1320,Z1320⟩,⟨(R u44 Z2196 44),Z5603,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3259,(R Z6488 u116 116),Z3259,Z3259⟩⟩,⟨⟨(R u7 Z716 7),Z4531,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1533 126),Z5222,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2407,Z5753,Z2407,Z2407⟩,⟨Z3563,Z6741,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3947,Z6976,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1007 84),(R Z4718 u117 117),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1762 u100 100),Z5371,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u54 Z2726 54),Z5974,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u7 Z342 7),Z4196,Z7296,(R u7 Z342 7)⟩,⟨(R u71 Z1163 71),Z4854,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5495 u117 117),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z3030 57),Z6248,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u44 Z555 44),Z4371,Z7704,(R u44 Z555 44)⟩,⟨Z1375,(R Z5005 u78 78),Z1375,Z1375⟩,⟨(R u44 Z2245 44),Z5626,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3321,(R (R Z6562 u28 28) u116 116),Z3321,Z3321⟩⟩,⟨⟨Z801,Z4567,Z801,Z801⟩,⟨Z1584,Z5258,Z1584,Z1584⟩,⟨(R Z2451 u79 79),Z5774,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3614,Z6795,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4008,Z7056,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1044,Z4770,Z1044,Z1044⟩,⟨(R u44 (R u36 Z1820 36) 44),Z5395,(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R Z2849 u56 56),Z6020,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4240 u117 117),(R Z7353 u28 28),(R u65 Z421 65)⟩,⟨(R u84 Z1213 84),Z4877,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2022 71),Z5544,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u44 Z3079 44),(R Z6332 u104 104),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4406 u117 117),(R Z7801 u116 116),(R Z595 u108 108)⟩,⟨(R u84 Z1428 84),(R (R Z5032 u78 78) u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u44 Z2261 44),Z5708,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3422,Z6632,Z3422,Z3422⟩⟩,⟨⟨(R u65 Z845 65),Z4604,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5276,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2506 u104 104) u108 108),Z5800,(R (R Z2506 u104 104) u108 108),(R (R Z2506 u104 104) u108 108)⟩,⟨Z3713,(R Z6839 u28 28),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3808,Z6889,(R u65 Z21 65)⟩,⟨(R u84 Z902 84),Z4647,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1659,Z5302,Z1659,Z1659⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z5828 u117 117),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z296,(R Z4060 u78 78),Z7115,Z296⟩,⟨(R u54 Z1092 54),Z4800,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1873,(R Z5427 u117 117),Z1873,Z1873⟩,⟨(R u57 Z2947 57),Z6122,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4295,Z7487,(R Z487 u78 78)⟩,⟨(R u121 Z1271 121),(R (R Z4933 u78 78) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u44 Z2140 44),Z5571,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3211,(R Z6442 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z654,Z4451,Z654,Z654⟩,⟨Z1476,Z5203,Z1476,Z1476⟩,⟨Z2346,Z5736,Z2346,Z2346⟩,⟨Z3501,Z6716,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3866,Z6926,(R u1 Z41 1)⟩,⟨(R u84 Z947 84),Z4686,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u36 Z1726 36),Z5341,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2661 u116 116),(R Z5858 u117 117),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4100 u78 78),Z7176,(R u71 Z328 71)⟩,⟨(R u7 Z1132 7),Z4825,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1924,Z5471,Z1924,Z1924⟩,⟨(R u121 Z2963 121),Z6192,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z529,Z4343,Z7634,Z529⟩,⟨Z1336,(R Z4970 u78 78),Z1336,Z1336⟩,⟨Z2232,Z5610,Z2232,Z2232⟩,⟨(R u126 Z3291 126),Z6512,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4540 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1544 126),(R Z5231 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2425,Z5759,Z2425,Z2425⟩,⟨Z3569,Z6757,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3966,(R Z6994 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1017 84),Z4732,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u36 Z1773 36),Z5376,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2745 u61 61),Z5982,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z362 71),Z4210,Z7308,(R u71 Z362 71)⟩,⟨(R u71 Z1171 71),Z4861,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1986 7),(R Z5505 u117 117),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),Z6264,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u44 Z564 44),Z4383,(R (R Z7739 u28 28) u116 116),(R u44 Z564 44)⟩,⟨Z1389,(R Z5013 u78 78),Z1389,Z1389⟩,⟨(R u44 Z2249 44),Z5631,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3341,(R Z6584 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R (R Z805 u78 78) u79 79),(R Z4575 u117 117),(R (R Z805 u78 78) u79 79),(R (R Z805 u78 78) u79 79)⟩,⟨Z1594,Z5262,Z1594,Z1594⟩,⟨(R u44 Z2459 44),(R Z5779 u117 117),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3619,(R Z6808 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4023,Z7061,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,Z4775,Z1051,Z1051⟩,⟨(R u36 Z1824 36),(R Z5399 u117 117),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u120 Z2859 120),Z6036,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u65 Z430 65),Z4252,Z7377,(R u65 Z430 65)⟩,⟨(R u84 Z1220 84),Z4883,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2054 u56 56),Z5550,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R Z3120 u108 108),Z6368,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z599,Z4416,Z7822,Z599⟩,⟨Z1432,(R (R Z5038 u78 78) u117 117),Z1432,Z1432⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5713 u117 117),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3428,(R Z6646 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z853 65),Z4615,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1638,Z5283,Z1638,Z1638⟩,⟨(R u121 Z2535 121),Z5805,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3737,(R Z6845 u28 28),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,Z6856,(R u1 Z5 1)⟩,⟨Z882,Z4624,Z882,Z882⟩,⟨Z1646,(R Z5288 u117 117),Z1646,Z1646⟩,⟨(R Z2556 u117 117),(R Z5813 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z265,Z4032,Z7073,Z265⟩,⟨(R Z1074 u117 117),Z4782,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u44 (R u36 Z1829 36) 44),Z5406,(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨(R u120 Z2913 120),Z6070,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z453,Z4263,(R Z7446 u28 28),Z453⟩,⟨(R u120 (R u84 Z1226 84) 120),Z4892,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u57 Z2102 57),Z5558,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6384 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z618,Z4428,Z618,Z618⟩,⟨(R u84 Z1438 84),(R Z5045 u78 78),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2323,(R Z5721 u117 117),Z2323,Z2323⟩,⟨Z3452,Z6664,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3833,Z6895,(R u65 Z27 65)⟩,⟨Z907,Z4655,Z907,Z907⟩,⟨(R u65 Z1695 65),Z5312,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2632,Z5838,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z308 7),(R Z4072 u78 78),Z7146,(R u7 Z308 7)⟩,⟨Z1107,Z4807,Z1107,Z1107⟩,⟨Z1893,Z5441,Z1893,Z1893⟩,⟨(R u121 Z2952 121),Z6144,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z492 u78 78),Z4307,(R Z7537 u116 116),(R Z492 u78 78)⟩,⟨(R u121 Z1280 121),(R Z4946 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2183 u108 108),Z5579,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6462,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4464,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1490,Z5209,Z1490,Z1490⟩,⟨(R u126 Z2386 126),Z5742,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3521,(R Z6721 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,Z6939,(R u65 Z65 65)⟩,⟨Z961,(R Z4696 u117 117),Z961,Z961⟩,⟨Z1755,(R Z5348 u117 117),Z1755,Z1755⟩,⟨Z2668,Z5868,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z335 7),(R Z4115 u78 78),(R Z7192 u28 28),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R Z4834 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1937,Z5481,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6216 u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z545 u79 79),Z4352,Z7653,(R Z545 u79 79)⟩,⟨Z1341,(R Z4977 u78 78),Z1341,Z1341⟩,⟨(R Z2237 u108 108),Z5617,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u126 Z3302 126),(R Z6538 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z771,Z4560,Z771,Z771⟩,⟨Z1560,Z5239,Z1560,Z1560⟩,⟨Z2432,Z5766,Z2432,Z2432⟩,⟨Z3589,(R Z6769 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3984,Z7038,(R Z162 u20 20)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4744 u78 78),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1808,Z5384,Z1808,Z1808⟩,⟨(R u62 (R u54 Z2790 54) 62),Z5998,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R Z386 u104 104),Z4227,Z7332,(R Z386 u104 104)⟩,⟨Z1196,Z4868,Z1196,Z1196⟩,⟨(R u7 Z1995 7),Z5519,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3055 121),(R Z6286 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z578,Z4392,(R (R Z7752 u28 28) u116 116),Z578⟩,⟨Z1421,(R Z5020 u78 78),Z1421,Z1421⟩,⟨(R u44 Z2254 44),Z5641,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3375,Z6602,Z3375,Z3375⟩⟩,⟨⟨Z811,Z4590,Z811,Z811⟩,⟨(R Z1604 u79 79),Z5268,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2484,Z5789,Z2484,Z2484⟩,⟨Z3649,Z6818,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3776,(R Z6864 u104 104),(R u1 Z14 1)⟩,⟨(R u84 Z891 84),Z4631,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1652,Z5293,Z1652,Z1652⟩,⟨Z2576,(R Z5819 u117 117),Z2576,Z2576⟩⟩,⟨⟨Z271,Z4044,Z7079,Z271⟩,⟨Z1079,Z4789,Z1079,Z1079⟩,⟨(R u44 (R u36 Z1833 36) 44),(R Z5413 u117 117),(R u44 (R u36 Z1833 36) 44),(R u44 (R u36 Z1833 36) 44)⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z6082 u104 104),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨Z469,Z4279,(R (R Z7451 u28 28) u116 116),Z469⟩,⟨(R u57 Z1239 57),Z4903,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),(R Z5562 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3200 126),Z6416,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z644,Z4436,Z644,Z644⟩,⟨Z1447,(R (R Z5053 u78 78) u117 117),Z1447,Z1447⟩,⟨Z2332,Z5726,Z2332,Z2332⟩,⟨Z3458,(R (R Z6682 u104 104) u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,Z6901,(R u65 Z31 65)⟩,⟨Z915,Z4667,Z915,Z915⟩,⟨(R u65 Z1703 65),(R Z5323 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2652,(R Z5843 u117 117),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z317 7),(R Z4087 u78 78),Z7157,(R u7 Z317 7)⟩,⟨Z1119,Z4813,Z1119,Z1119⟩,⟨Z1899,Z5458,Z1899,Z1899⟩,⟨(R u121 Z2956 121),(R Z6162 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z503,Z4315,(R (R Z7592 u28 28) u104 104),Z503⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4953 u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2188 u108 108),Z5599,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3255,(R Z6476 u104 104),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z710 7),Z4524,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1498,Z5216,Z1498,Z1498⟩,⟨Z2401,(R Z5748 u117 117),Z2401,Z2401⟩,⟨Z3546,Z6733,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3886,Z6971,(R u65 Z69 65)⟩,⟨(R u84 Z999 84),Z4708,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z1759 u100 100),Z5367,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u54 Z2720 54),Z5964,(R u54 Z2720 54),(R u54 Z2720 54)⟩⟩,⟨⟨(R u7 Z339 7),Z4191,Z7264,(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),Z4850,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5487,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z3021 57),Z6236,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u44 Z550 44),Z4364,Z7672,(R u44 Z550 44)⟩,⟨Z1370,(R Z4989 u78 78),Z1370,Z1370⟩,⟨Z2241,(R Z5621 u117 117),Z2241,Z2241⟩,⟨(R u126 Z3306 126),(R (R Z6550 u28 28) u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z777,Z4564,Z777,Z777⟩,⟨Z1580,(R Z5243 u117 117),Z1580,Z1580⟩,⟨Z2444,(R Z5770 u117 117),Z2444,Z2444⟩,⟨Z3595,Z6786,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3996,Z7052,(R Z189 u100 100)⟩,⟨Z1032,(R Z4749 u78 78),Z1032,Z1032⟩,⟨(R Z1816 u100 100),Z5390,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2839,Z6008,Z2839,Z2839⟩⟩,⟨⟨(R u1 Z398 1),Z4235,Z7340,(R u1 Z398 1)⟩,⟨(R u84 Z1209 84),Z4874,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2018 71),(R Z5538 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3059 121),(R Z6312 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z589,Z4403,(R Z7790 u104 104),Z589⟩,⟨(R u84 Z1425 84),(R Z5027 u78 78),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u44 Z2258 44),(R Z5648 u117 117),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3386,Z6620,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z825 1),Z4599,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5272,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2503 u108 108),Z5796,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3689,(R Z6829 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3803,(R (R Z6876 u104 104) u116 116),(R u1 Z18 1)⟩,⟨Z897,Z4643,Z897,Z897⟩,⟨Z1656,Z5298,Z1656,Z1656⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z5824 u117 117),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z292,(R Z4056 u78 78),Z7095,Z292⟩,⟨(R u54 Z1086 54),(R Z4795 u117 117),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u36 Z1837 36),Z5423,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u57 Z2941 57),Z6108,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z481,Z4287,Z7460,Z481⟩,⟨(R u121 Z1265 121),(R Z4927 u78 78),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2126 121),Z5567,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3206 126),Z6428,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z650 u78 78),Z4444,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5200,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2342,Z5732,Z2342,Z2342⟩,⟨Z3491,Z6708,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3861,Z6923,(R u1 Z36 1)⟩,⟨(R Z942 u20 20),Z4675,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u36 Z1715 36),Z5334,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2658,Z5852,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z322 71),(R Z4095 u78 78),(R Z7166 u104 104),(R u71 Z322 71)⟩,⟨(R Z1127 u118 118),Z4820,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1921 u117 117),Z5466,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2960 121),Z6176,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z519,Z4328,Z7612,Z519⟩,⟨Z1322,(R Z4964 u78 78),Z1322,Z1322⟩,⟨(R u44 Z2198 44),(R Z5604 u117 117),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3260,Z6492,Z3260,Z3260⟩⟩,⟨⟨(R u7 Z719 7),Z4532,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1535 126),Z5224,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2413,Z5754,Z2413,Z2413⟩,⟨Z3564,Z6751,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3951,Z6979,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1008 84),(R Z4719 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1763,Z5372,Z1763,Z1763⟩,⟨(R u54 Z2729 54),Z5976,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u7 Z343 7),Z4200,(R Z7297 u28 28),(R u7 Z343 7)⟩,⟨(R u71 Z1165 71),(R Z4855 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1977,Z5497,Z1977,Z1977⟩,⟨(R u57 Z3031 57),Z6252,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z557,Z4372,(R Z7734 u28 28),Z557⟩,⟨Z1381,(R Z5006 u78 78),Z1381,Z1381⟩,⟨(R u44 Z2246 44),Z5627,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3322,(R (R Z6564 u28 28) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z802,Z4568,Z802,Z802⟩,⟨Z1586,Z5259,Z1586,Z1586⟩,⟨(R Z2452 u79 79),(R Z5775 u117 117),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3615,Z6799,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4010,Z7057,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1046,Z4771,Z1046,Z1046⟩,⟨(R u36 Z1821 36),Z5396,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u120 Z2856 120),(R Z6022 u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u65 Z422 65),Z4247,(R Z7359 u28 28),(R u65 Z422 65)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z4879 u117 117),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u71 Z2023 71),Z5545,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6340,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4407 u117 117),(R Z7809 u104 104),(R Z596 u108 108)⟩,⟨(R u84 Z1429 84),(R Z5034 u78 78),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u44 (R u36 Z2262 36) 44),Z5709,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3424,(R Z6634 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z847 65),(R Z4607 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1633,Z5278,Z1633,Z1633⟩,⟨Z2507,Z5801,Z2507,Z2507⟩,⟨Z3715,(R Z6840 u28 28),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3809,(R Z6891 u28 28),(R u65 Z22 65)⟩,⟨(R u84 Z903 84),Z4648,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u1 Z1672 1),(R Z5303 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,Z5831,Z2613,Z2613⟩⟩,⟨⟨(R Z297 u78 78),(R Z4064 u78 78),Z7119,(R Z297 u78 78)⟩,⟨(R u54 Z1095 54),Z4802,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1876,Z5429,Z1876,Z1876⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6126,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z488 u78 78),Z4296,Z7503,(R Z488 u78 78)⟩,⟨(R u121 Z1274 121),(R Z4935 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 Z2151 44),(R Z5573 u117 117),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3231,Z6446,Z3231,Z3231⟩⟩,⟨⟨Z657,Z4452,Z657,Z657⟩,⟨Z1481,(R Z5204 u117 117),Z1481,Z1481⟩,⟨Z2347,Z5737,Z2347,Z2347⟩,⟨Z3503,Z6717,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3868,(R Z6927 u104 104),(R u1 Z43 1)⟩,⟨(R u84 Z948 84),Z4687,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1729,Z5343,Z1729,Z1729⟩,⟨(R Z2662 u116 116),(R Z5859 u117 117),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4103 u78 78),(R Z7178 u28 28),(R u71 Z329 71)⟩,⟨(R u7 Z1135 7),Z4828,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1925,Z5472,Z1925,Z1925⟩,⟨(R u121 Z2964 121),(R Z6196 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z535,Z4344,(R Z7643 u28 28),Z535⟩,⟨Z1337,(R Z4971 u78 78),Z1337,Z1337⟩,⟨Z2233,Z5611,Z2233,Z2233⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z6516 u104 104),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4547,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1547 u78 78),Z5234,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2427,Z5760,Z2427,Z2427⟩,⟨Z3570,Z6758,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3974 u78 78),Z7001,(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4734 u78 78),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1791,(R Z5378 u117 117),Z1791,Z1791⟩,⟨(R u62 (R u54 Z2777 54) 62),Z5984,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4212,Z7314,(R u71 Z363 71)⟩,⟨(R u71 Z1172 71),Z4862,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1987 7),Z5508,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3045 121),Z6268,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z573,Z4384,(R Z7740 u28 28),Z573⟩,⟨Z1390,(R Z5014 u78 78),Z1390,Z1390⟩,⟨(R u44 (R u36 Z2250 36) 44),Z5632,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨Z3351,Z6592,Z3351,Z3351⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4576 u117 117),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1597,Z5263,Z1597,Z1597⟩,⟨(R u44 Z2461 44),Z5781,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3620,Z6809,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4024,Z7065,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,Z4776,Z1054,Z1054⟩,⟨(R u36 Z1825 36),Z5401,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u120 Z2860 120),Z6040,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u65 Z431 65),Z4255,Z7385,(R u65 Z431 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z4885 u117 117),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2083,Z5551,Z2083,Z2083⟩,⟨(R (R Z3121 u108 108) u116 116),Z6370,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z605,Z4419,(R (R Z7825 u104 104) u116 116),Z605⟩,⟨(R u84 Z1434 84),(R Z5040 u78 78),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5715,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3430,(R Z6648 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z854 65),Z4616,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1639,Z5284,Z1639,Z1639⟩,⟨(R u121 Z2541 121),Z5806,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3738,(R (R Z6846 u28 28) u116 116),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R Z6858 u104 104),(R u1 Z6 1)⟩,⟨Z884,Z4627,Z884,Z884⟩,⟨Z1649,Z5290,Z1649,Z1649⟩,⟨Z2560,Z5816,Z2560,Z2560⟩⟩,⟨⟨Z267,(R Z4035 u117 117),Z7075,Z267⟩,⟨(R Z1075 u117 117),Z4783,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u36 Z1830 36),Z5407,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z6074,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨Z456,Z4264,(R Z7447 u28 28),Z456⟩,⟨(R u120 (R u84 Z1227 84) 120),Z4893,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u121 Z2112 121),Z5559,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3195 126),Z6392,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z620,Z4431,Z620,Z620⟩,⟨Z1439,(R Z5046 u78 78),Z1439,Z1439⟩,⟨Z2325,Z5723,Z2325,Z2325⟩,⟨Z3454,(R Z6668 u116 116),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3835,(R Z6896 u104 104),(R u65 Z28 65)⟩,⟨Z908,(R Z4658 u117 117),Z908,Z908⟩,⟨(R u65 Z1698 65),Z5319,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2634,(R Z5839 u117 117),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z309 7),(R Z4082 u78 78),(R Z7147 u104 104),(R u7 Z309 7)⟩,⟨Z1108,(R Z4809 u117 117),Z1108,Z1108⟩,⟨Z1894,Z5455,Z1894,Z1894⟩,⟨(R u121 Z2953 121),(R Z6150 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z493,Z4308,Z7571,Z493⟩,⟨Z1282,(R (R Z4948 u78 78) u117 117),Z1282,Z1282⟩,⟨(R Z2185 u108 108),(R Z5582 u117 117),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3245,Z6466,Z3245,Z3245⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4467,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1495,Z5211,Z1495,Z1495⟩,⟨(R u126 Z2388 126),(R Z5743 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3522,Z6722,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3883,Z6940,(R u65 Z66 65)⟩,⟨Z969,Z4703,Z969,Z969⟩,⟨Z1756,Z5364,Z1756,Z1756⟩,⟨(R u36 Z2669 36),(R Z5871 u117 117),(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4116 u78 78),(R Z7254 u28 28),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),Z4836,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1955,Z5482,Z1955,Z1955⟩,⟨Z3018,Z6224,Z3018,Z3018⟩⟩,⟨⟨Z546,(R Z4354 u117 117),(R Z7658 u116 116),Z546⟩,⟨Z1358,(R Z4978 u78 78),Z1358,Z1358⟩,⟨(R Z2238 u108 108),Z5618,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u126 Z3303 126),(R Z6542 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z772,Z4561,Z772,Z772⟩,⟨Z1566,Z5240,Z1566,Z1566⟩,⟨Z2433,Z5767,Z2433,Z2433⟩,⟨Z3591,Z6770,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3986,Z7041,(R u84 Z179 84)⟩,⟨Z1023,(R Z4745 u78 78),Z1023,Z1023⟩,⟨(R Z1813 u100 100),(R Z5386 u117 117),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6002,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z387,Z4228,(R Z7333 u28 28),Z387⟩,⟨(R Z1203 u20 20),Z4869,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1996 7),Z5533,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3056 121),(R Z6288 u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z583,Z4395,(R (R Z7757 u28 28) u116 116),Z583⟩,⟨(R u84 Z1422 84),(R Z5021 u78 78),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u44 Z2255 44),Z5642,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3382,Z6604,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z814 1),Z4592,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1605 u79 79),Z5269,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2490,Z5791,Z2490,Z2490⟩,⟨Z3651,(R Z6819 u28 28),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3784,Z6866,(R u1 Z15 1)⟩,⟨(R u84 Z892 84),Z4632,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1653,(R Z5294 u117 117),Z1653,Z1653⟩,⟨(R u54 Z2579 54),Z5821,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨Z285,Z4047,(R Z7080 u116 116),Z285⟩,⟨(R u54 Z1080 54),Z4790,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u36 Z1834 36),(R Z5414 u117 117),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R Z6084 u104 104),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨Z470,Z4280,Z7454,Z470⟩,⟨(R u57 Z1242 57),(R Z4921 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2121 121),Z5564,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3202 126),Z6420,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4439,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1461,Z5195,Z1461,Z1461⟩,⟨Z2334,(R Z5728 u117 117),Z2334,Z2334⟩,⟨Z3471,(R (R Z6684 u104 104) u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,Z6917,(R u65 Z32 65)⟩,⟨Z917,Z4668,Z917,Z917⟩,⟨(R u65 Z1704 65),Z5331,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2655,Z5845,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z318 71),(R Z4091 u78 78),(R Z7158 u104 104),(R u71 Z318 71)⟩,⟨(R Z1124 u118 118),Z4816,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1902,(R Z5460 u117 117),Z1902,Z1902⟩,⟨(R u121 Z2957 121),(R Z6164 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z514,Z4316,(R (R Z7595 u28 28) u116 116),Z514⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4958 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2189,Z5600,Z2189,Z2189⟩,⟨Z3257,Z6484,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z713 7),Z4527,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1499,(R Z5218 u117 117),Z1499,Z1499⟩,⟨Z2402,(R Z5749 u117 117),Z2402,Z2402⟩,⟨Z3547,Z6735,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3935,(R Z6972 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z1001 84),(R Z4715 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1760 u100 100),Z5368,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u54 Z2722 54),Z5968,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u7 Z340 7),Z4192,Z7293,(R u7 Z340 7)⟩,⟨(R u71 Z1158 71),Z4851,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5488,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z3022 57),Z6240,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z551,Z4367,(R Z7676 u116 116),Z551⟩,⟨Z1372,(R Z4990 u78 78),Z1372,Z1372⟩,⟨(R u44 Z2243 44),Z5623,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3318,(R (R Z6552 u28 28) u104 104),Z3318,Z3318⟩⟩,⟨⟨Z779,Z4565,Z779,Z779⟩,⟨Z1581,Z5245,Z1581,Z1581⟩,⟨(R Z2449 u79 79),Z5772,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3596,Z6793,Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z194,Z3999,Z7053,Z194⟩,⟨Z1038,Z4768,Z1038,Z1038⟩,⟨Z1817,Z5391,Z1817,Z1817⟩,⟨Z2840,(R Z6010 u104 104),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z415 65),Z4236,(R Z7341 u116 116),(R u65 Z415 65)⟩,⟨Z1210,Z4875,Z1210,Z1210⟩,⟨(R u71 Z2019 71),Z5542,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3060 121),Z6316,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z593,Z4404,Z7795,Z593⟩,⟨Z1426,(R Z5029 u78 78),Z1426,Z1426⟩,⟨(R u44 (R u36 Z2259 36) 44),(R Z5649 u117 117),(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3388,(R Z6622 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z840 65),Z4600,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5273 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2504 u104 104),Z5797,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3708,Z6830,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3805,Z6884,(R u65 Z19 65)⟩,⟨Z899,Z4644,Z899,Z899⟩,⟨Z1657,(R Z5299 u117 117),Z1657,Z1657⟩,⟨(R (R Z2608 u116 116) u118 118),Z5826,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4058 u78 78),Z7107,(R Z294 u78 78)⟩,⟨Z1088,Z4797,Z1088,Z1088⟩,⟨(R u44 (R u36 Z1838 36) 44),Z5424,(R u44 (R u36 Z1838 36) 44),(R u44 (R u36 Z1838 36) 44)⟩,⟨(R u57 Z2945 57),Z6110,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z482,Z4288,(R Z7463 u104 104),Z482⟩,⟨(R u121 Z1268 121),(R Z4930 u78 78),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2128 121),(R Z5568 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3209 126),(R Z6432 u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z651 u79 79),Z4447,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5201,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2344,Z5733,Z2344,Z2344⟩,⟨Z3498,(R Z6710 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3862,Z6924,(R u1 Z37 1)⟩,⟨Z943,(R Z4679 u117 117),Z943,Z943⟩,⟨(R u36 Z1723 36),(R Z5336 u117 117),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2659,Z5855,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z325 71),(R Z4096 u78 78),Z7171,(R u71 Z325 71)⟩,⟨(R Z1128 u118 118),(R Z4822 u117 117),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1922 u117 117),Z5467,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2961 121),Z6184,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z522,Z4332,(R Z7621 u116 116),Z522⟩,⟨Z1328,(R Z4965 u78 78),Z1328,Z1328⟩,⟨Z2207,Z5606,Z2207,Z2207⟩,⟨Z3261,Z6500,Z3261,Z3261⟩⟩,⟨⟨(R u7 Z720 7),Z4535,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1539 126),Z5227,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2415,Z5755,Z2415,Z2415⟩,⟨Z3566,(R Z6754 u28 28),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3955,Z6983,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1010 84),(R Z4720 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1764 u100 100),Z5373,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2735,Z5978,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z344 7),Z4203,Z7298,(R u7 Z344 7)⟩,⟨(R u71 Z1167 71),Z4857,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1981 7),Z5498,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),(R Z6256 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u44 Z559 44),Z4379,(R Z7735 u28 28),(R u44 Z559 44)⟩,⟨Z1384,(R (R Z5008 u78 78) u117 117),Z1384,Z1384⟩,⟨(R u44 (R u36 Z2247 36) 44),(R Z5628 u117 117),(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨Z3326,Z6576,Z3326,Z3326⟩⟩,⟨⟨Z803,Z4571,Z803,Z803⟩,⟨Z1590,Z5260,Z1590,Z1590⟩,⟨(R Z2453 u79 79),Z5777,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3616,Z6806,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4012,(R Z7058 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1047,Z4773,Z1047,Z1047⟩,⟨(R u36 Z1822 36),Z5397,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u120 Z2857 120),(R Z6024 u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u65 Z424 65),Z4248,(R (R Z7360 u28 28) u116 116),(R u65 Z424 65)⟩,⟨(R u120 Z1217 120),Z4881,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u36 Z2041 36),(R Z5547 u117 117),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6344 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R Z597 u108 108),(R Z4408 u117 117),(R (R Z7810 u104 104) u116 116),(R Z597 u108 108)⟩,⟨Z1430,(R Z5036 u78 78),Z1430,Z1430⟩,⟨Z2295,Z5710,Z2295,Z2295⟩,⟨Z3425,(R Z6636 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z849 65),(R Z4608 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1634,Z5279,Z1634,Z1634⟩,⟨(R u57 Z2509 57),Z5802,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3733,(R Z6841 u28 28),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3823,Z6892,(R u65 Z23 65)⟩,⟨(R u84 Z904 84),Z4650,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1689 65),Z5305,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2619,(R Z5833 u117 117),Z2619,Z2619⟩⟩,⟨⟨(R Z298 u78 78),(R Z4067 u78 78),(R Z7128 u28 28),(R Z298 u78 78)⟩,⟨Z1103,Z4803,Z1103,Z1103⟩,⟨Z1879,Z5435,Z1879,Z1879⟩,⟨(R u121 Z2949 121),(R Z6130 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z489 u78 78),(R Z4298 u117 117),Z7513,(R Z489 u78 78)⟩,⟨(R u121 Z1276 121),(R Z4942 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5575,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6448,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z663,(R Z4455 u117 117),Z663,Z663⟩,⟨Z1484,Z5206,Z1484,Z1484⟩,⟨(R u126 Z2377 126),Z5738,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3505,Z6718,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,Z6934,(R u65 Z62 65)⟩,⟨(R u84 Z950 84),Z4688,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1743,Z5344,Z1743,Z1743⟩,⟨(R Z2663 u116 116),Z5862,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4104 u78 78),Z7179,(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),Z4829,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u54 Z1927 54),Z5473,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6200,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z540 u79 79),Z4347,(R Z7645 u28 28),(R Z540 u79 79)⟩,⟨Z1338,(R Z4972 u78 78),Z1338,Z1338⟩,⟨Z2234,(R Z5613 u117 117),Z2234,Z2234⟩,⟨(R u126 Z3293 126),Z6524,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z758,Z4548,Z758,Z758⟩,⟨Z1553,Z5236,Z1553,Z1553⟩,⟨Z2428,Z5761,Z2428,Z2428⟩,⟨Z3572,Z6764,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3975 u78 78),(R Z7007 u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4738 u78 78),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1802,Z5380,Z1802,Z1802⟩,⟨(R u62 (R u54 Z2780 54) 62),(R Z5990 u28 28),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4216,Z7320,(R u71 Z365 71)⟩,⟨(R u71 Z1174 71),(R Z4864 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1990 7),Z5513,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),Z6272,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z574,Z4388,(R Z7741 u28 28),Z574⟩,⟨Z1391,(R Z5015 u78 78),Z1391,Z1391⟩,⟨(R u44 (R u36 Z2251 36) 44),(R Z5634 u117 117),(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨Z3357,(R Z6594 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R (R Z807 u78 78) u79 79),Z4583,(R (R Z807 u78 78) u79 79),(R (R Z807 u78 78) u79 79)⟩,⟨(R Z1600 u79 79),(R Z5264 u117 117),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2463,(R Z5784 u117 117),Z2463,Z2463⟩,⟨Z3644,Z6811,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4027,Z7067,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1070,Z4777,Z1070,Z1070⟩,⟨(R u44 (R u36 Z1826 36) 44),Z5402,(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2868,Z6048,Z2868,Z2868⟩⟩,⟨⟨Z436,Z4256,(R Z7401 u28 28),Z436⟩,⟨Z1222,Z4887,Z1222,Z1222⟩,⟨(R u57 Z2086 57),Z5552,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3123 u108 108) u116 116),Z6374,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z606,Z4420,(R Z7832 u116 116),Z606⟩,⟨(R u84 Z1435 84),(R Z5041 u78 78),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5717,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3443,Z6650,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z856 65),Z4619,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1640,Z5285,Z1640,Z1640⟩,⟨(R u121 Z2542 121),(R Z5807 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3739,Z6849,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3762,(R Z6861 u116 116),(R u1 Z12 1)⟩,⟨(R Z885 u20 20),Z4628,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1650,Z5291,Z1650,Z1650⟩,⟨(R u54 Z2567 54),Z5817,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨Z268,(R Z4036 u117 117),Z7076,Z268⟩,⟨Z1076,Z4786,Z1076,Z1076⟩,⟨(R u36 Z1831 36),(R Z5408 u117 117),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6076,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z457,Z4274,(R (R Z7448 u28 28) u104 104),Z457⟩,⟨(R u120 Z1228 120),(R Z4899 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2115 121),Z5560,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3198 126),(R Z6394 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z621,Z4432,Z621,Z621⟩,⟨(R u84 Z1440 84),(R (R Z5047 u78 78) u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2326,Z5724,Z2326,Z2326⟩,⟨Z3455,Z6672,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3837,(R Z6899 u116 116),(R u65 Z29 65)⟩,⟨Z909,(R Z4659 u117 117),Z909,Z909⟩,⟨(R u65 Z1700 65),Z5320,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2635,Z5841,Z2635,Z2635⟩⟩,⟨⟨(R u7 Z310 7),(R Z4083 u78 78),Z7149,(R u7 Z310 7)⟩,⟨Z1110,Z4811,Z1110,Z1110⟩,⟨Z1897,Z5456,Z1897,Z1897⟩,⟨(R u121 Z2954 121),(R Z6152 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z496,Z4311,Z7577,Z496⟩,⟨Z1288,(R Z4950 u78 78),Z1288,Z1288⟩,⟨(R Z2186 u108 108),(R Z5583 u117 117),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3246,Z6468,Z3246,Z3246⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4468,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1496,Z5212,Z1496,Z1496⟩,⟨(R u126 Z2391 126),Z5745,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3524,Z6724,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R Z6949 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z997 84),Z4704,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1757,Z5365,Z1757,Z1757⟩,⟨(R u36 Z2674 36),Z5954,(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4119 u78 78),(R (R Z7255 u28 28) u116 116),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),Z4837,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1957,(R Z5484 u117 117),Z1957,Z1957⟩,⟨(R u57 Z3019 57),(R Z6226 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z547,(R Z4356 u117 117),Z7659,Z547⟩,⟨(R Z1363 u28 28),(R Z4985 u78 78),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2239 u108 108),Z5619,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z6544 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z773,Z4562,Z773,Z773⟩,⟨Z1568,Z5241,Z1568,Z1568⟩,⟨Z2435,Z5768,Z2435,Z2435⟩,⟨Z3593,Z6772,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3988,(R Z7043 u28 28),(R u84 Z181 84)⟩,⟨Z1025,(R Z4746 u78 78),Z1025,Z1025⟩,⟨(R Z1814 u100 100),Z5388,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2825,Z6004,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),Z4231,Z7334,(R u1 Z389 1)⟩,⟨(R (R Z1205 u20 20) u56 56),Z4870,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u7 Z1997 7),Z5534,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3057 121),Z6292,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z584,Z4396,(R (R (R Z7761 u28 28) u104 104) u116 116),Z584⟩,⟨Z1423,(R Z5023 u78 78),Z1423,Z1423⟩,⟨(R u44 (R u36 Z2256 36) 44),(R Z5643 u117 117),(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3384,(R Z6610 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z817 1),Z4595,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1606,Z5270,Z1606,Z1606⟩,⟨(R (R Z2501 u104 104) u108 108),Z5794,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3663,Z6820,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,(R Z6867 u116 116),(R u1 Z16 1)⟩,⟨(R u84 Z894 84),(R Z4635 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1654,Z5296,Z1654,Z1654⟩,⟨(R Z2584 u58 58),Z5822,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z286,Z4048,Z7081,Z286⟩,⟨Z1082,Z4792,Z1082,Z1082⟩,⟨(R u44 (R u36 Z1835 36) 44),Z5417,(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨(R u57 Z2939 57),Z6092,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z476,Z4283,Z7455,Z476⟩,⟨(R u57 Z1244 57),(R Z4924 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2123 121),Z5565,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3203 126),Z6422,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4440,(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5197,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2336,Z5730,Z2336,Z2336⟩,⟨Z3488,(R Z6688 u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,Z6920,(R u65 Z33 65)⟩,⟨(R Z938 u20 20),Z4671,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1706,Z5332,Z1706,Z1706⟩,⟨Z2656,(R Z5848 u117 117),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z319 71),(R Z4092 u78 78),Z7160,(R u71 Z319 71)⟩,⟨(R Z1125 u118 118),Z4818,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1919,Z5462,Z1919,Z1919⟩,⟨(R u121 Z2958 121),Z6166,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z515,Z4319,Z7598,Z515⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z4959 u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2194 44),Z5602,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3258,(R Z6486 u116 116),Z3258,Z3258⟩⟩,⟨⟨(R u7 Z714 7),Z4528,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 Z1530 126),Z5221,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2404,Z5752,Z2404,Z2404⟩,⟨Z3550,(R Z6738 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3939,Z6973,(R u65 Z71 65)⟩,⟨(R u84 Z1002 84),(R Z4716 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R Z1761 u100 100),(R Z5369 u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u54 Z2723 54),Z5972,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u7 Z341 7),Z4195,Z7295,(R u7 Z341 7)⟩,⟨(R u71 Z1161 71),Z4853,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1975 u118 118),(R Z5490 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3029 57),Z6244,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u44 Z553 44),Z4368,(R Z7690 u28 28),(R u44 Z553 44)⟩,⟨Z1373,(R Z5003 u78 78),Z1373,Z1373⟩,⟨(R u44 (R u36 Z2244 36) 44),Z5625,(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨Z3319,(R Z6560 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z783,Z4566,Z783,Z783⟩,⟨Z1583,Z5246,Z1583,Z1583⟩,⟨(R Z2450 u79 79),Z5773,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3613,Z6794,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4000,Z7054,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1041,Z4769,Z1041,Z1041⟩,⟨(R u36 Z1819 36),(R Z5393 u117 117),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2842,(R Z6012 u104 104),Z2842,Z2842⟩⟩,⟨⟨(R u65 Z418 65),(R Z4239 u117 117),(R Z7343 u28 28),(R u65 Z418 65)⟩,⟨(R u120 Z1212 120),Z4876,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2021 71),Z5543,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3071,Z6328,Z3071,Z3071⟩⟩,⟨⟨(R Z594 u108 108),(R Z4405 u117 117),(R Z7798 u104 104),(R Z594 u108 108)⟩,⟨Z1427,(R Z5030 u78 78),Z1427,Z1427⟩,⟨(R u44 (R u36 Z2260 36) 44),Z5652,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3390,Z6628,Z3390,Z3390⟩⟩,⟨⟨(R u65 Z843 65),Z4603,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5275,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5798 u117 117),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3710,Z6832,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3806,Z6885,(R u65 Z20 65)⟩,⟨(R u84 Z901 84),Z4646,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1658,Z5301,Z1658,Z1658⟩,⟨(R Z2611 u118 118),Z5827,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4059 u78 78),Z7109,(R Z295 u78 78)⟩,⟨(R u54 Z1089 54),Z4799,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1871,Z5425,Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z6118,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z486,Z4291,Z7465,Z486⟩,⟨(R u121 Z1270 121),(R Z4931 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2136,Z5570,Z2136,Z2136⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6440,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z653,Z4448,Z653,Z653⟩,⟨Z1474,Z5202,Z1474,Z1474⟩,⟨Z2345,(R Z5734 u117 117),Z2345,Z2345⟩,⟨Z3500,Z6715,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3864,Z6925,(R u1 Z38 1)⟩,⟨(R u84 Z945 84),(R Z4680 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u36 Z1724 36),Z5338,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R Z2660 u116 116),Z5856,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4099 u78 78),Z7173,(R u71 Z326 71)⟩,⟨Z1129,Z4824,Z1129,Z1129⟩,⟨(R Z1923 u117 117),(R Z5469 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2962 121),Z6188,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z523,Z4340,Z7622,Z523⟩,⟨Z1331,(R Z4966 u78 78),Z1331,Z1331⟩,⟨Z2230,Z5608,Z2230,Z2230⟩,⟨Z3263,Z6508,Z3263,Z3263⟩⟩,⟨⟨(R u7 Z722 7),(R Z4539 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1541 126),Z5229,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2423,(R Z5757 u117 117),Z2423,Z2423⟩,⟨Z3568,Z6755,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3959 u117 117),(R Z6992 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1013 84),Z4731,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1765,Z5375,Z1765,Z1765⟩,⟨Z2738,Z5980,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z361 71),Z4204,Z7300,(R u71 Z361 71)⟩,⟨(R u71 Z1169 71),Z4859,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1984 7),(R Z5504 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),Z6260,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u44 Z561 44),Z4380,(R Z7738 u28 28),(R u44 Z561 44)⟩,⟨Z1388,(R Z5010 u78 78),Z1388,Z1388⟩,⟨(R u44 Z2248 44),Z5630,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3333,Z6580,Z3333,Z3333⟩⟩,⟨⟨Z804,(R Z4574 u117 117),Z804,Z804⟩,⟨Z1592,Z5261,Z1592,Z1592⟩,⟨Z2454,Z5778,Z2454,Z2454⟩,⟨Z3618,Z6807,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4020,Z7059,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1049,Z4774,Z1049,Z1049⟩,⟨(R u44 (R u36 Z1823 36) 44),Z5398,(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u120 Z2858 120),Z6026,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u65 Z427 65),Z4251,Z7363,(R u65 Z427 65)⟩,⟨(R u84 Z1219 84),Z4882,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u36 Z2048 36),Z5549,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z3119 u116 116),(R Z6362 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z598 u108 108),Z4415,(R Z7821 u116 116),(R Z598 u108 108)⟩,⟨(R u84 Z1431 84),(R Z5037 u78 78),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2310,Z5711,Z2310,Z2310⟩,⟨Z3427,Z6644,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z851 65),Z4614,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1637,(R Z5281 u117 117),Z1637,Z1637⟩,⟨(R u57 Z2518 57),(R Z5803 u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3735,(R (R Z6843 u28 28) u104 104),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3824,Z6893,(R u65 Z25 65)⟩,⟨(R u84 Z905 84),Z4651,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1692 65),(R Z5308 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,(R Z5834 u117 117),Z2620,Z2620⟩⟩,⟨⟨(R u7 Z302 7),(R Z4068 u78 78),(R (R Z7135 u28 28) u116 116),(R u7 Z302 7)⟩,⟨Z1104,Z4804,Z1104,Z1104⟩,⟨Z1885,Z5437,Z1885,Z1885⟩,⟨(R u121 Z2950 121),(R Z6132 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z490,(R Z4299 u117 117),(R (R Z7529 u28 28) u116 116),Z490⟩,⟨(R u121 Z1277 121),(R Z4944 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,Z5576,Z2171,Z2171⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6456 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z673 u30 30),(R Z4456 u117 117),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1485,Z5207,Z1485,Z1485⟩,⟨(R u126 Z2380 126),(R Z5739 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3517,Z6719,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R Z6936 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z952 84),Z4691,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1744,Z5345,Z1744,Z1744⟩,⟨(R Z2664 u116 116),(R Z5864 u117 117),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R (R Z4107 u78 78) u117 117),Z7182,(R (R u71 Z333 71) u79 79)⟩,⟨(R u7 Z1139 7),Z4830,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1928,Z5475,Z1928,Z1928⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6208,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z541 u79 79),Z4348,(R (R Z7650 u28 28) u116 116),(R Z541 u79 79)⟩,⟨Z1339,(R Z4973 u78 78),Z1339,Z1339⟩,⟨Z2235,Z5615,Z2235,Z2235⟩,⟨(R u126 Z3294 126),(R Z6534 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z761,Z4552,Z761,Z761⟩,⟨Z1554,Z5237,Z1554,Z1554⟩,⟨Z2429,Z5762,Z2429,Z2429⟩,⟨Z3574,Z6766,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3976 u78 78),(R Z7025 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4741 u78 78),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1803,Z5382,Z1803,Z1803⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z5992 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4220,Z7323,(R u71 Z366 71)⟩,⟨(R u71 Z1175 71),Z4866,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1992 7),Z5515,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3047 121),(R Z6276 u104 104),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z575,Z4390,(R (R Z7746 u28 28) u116 116),Z575⟩,⟨Z1392,(R (R Z5017 u78 78) u117 117),Z1392,Z1392⟩,⟨(R u44 Z2252 44),Z5636,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3372,(R Z6596 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R (R Z808 u78 78) u79 79),Z4584,(R (R Z808 u78 78) u79 79),(R (R Z808 u78 78) u79 79)⟩,⟨(R Z1602 u79 79),Z5266,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨(R u44 Z2472 44),(R Z5785 u117 117),(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3645,Z6812,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z247,Z4028,Z7070,Z247⟩,⟨(R Z1072 u117 117),Z4778,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u44 (R u36 Z1827 36) 44),Z5403,(R u44 (R u36 Z1827 36) 44),(R u44 (R u36 Z1827 36) 44)⟩,⟨Z2869,Z6052,Z2869,Z2869⟩⟩,⟨⟨Z440,Z4259,(R Z7444 u28 28),Z440⟩,⟨(R u120 Z1223 120),Z4888,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2089 57),Z5553,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6376,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z609,Z4426,(R (R Z7835 u104 104) u116 116),Z609⟩,⟨Z1436,(R Z5042 u78 78),Z1436,Z1436⟩,⟨(R (R Z2320 u46 46) u61 61),Z5718,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3446,Z6652,Z3446,Z3446⟩⟩,⟨⟨Z859,Z4620,Z859,Z859⟩,⟨Z1643,Z5286,Z1643,Z1643⟩,⟨(R u121 Z2547 121),Z5810,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3741,Z6850,Z3741,Z3741⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34988 ok34988)
