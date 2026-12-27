import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s40565 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 882806693175001126) (lf 57349)) (node (lf 125906229436549) (lf 8486511163792654336024) (lf 125906229436549) (lf 125906229436549)) (node (lf 15235326147) (lf 9371864829330008408128) (lf 15235326147) (lf 15235326147)) (node (lf 1859683) (lf 1130512368859136032) (lf 1859683) (lf 1859683))) (node (node (lf 9887797121270329483274) (lf 774702701744422923) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 846773498580123788) (lf 8265060173910305767468) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 57729259986953) (lf 9372062992111659581512) (lf 57729259986953) (lf 57729259986953)) (node (lf 69826438324327) (lf 1130514568956166192) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 117110136283283) (lf 112157300195335) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482805) (lf 918833287144243252) (lf 1482805) (lf 1482805)) (node (lf 13758963857) (lf 1026938369899003990) (lf 13758963857) (lf 13758963857)) (node (lf 206716307161192) (lf 7453250292487068925960) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 846764701211852940) (lf 7084369463003828371480) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 9224218816401005428890) (lf 7379562422871689527354) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1558297154224275530) (lf 1130534357481406472) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3260685) (lf 1071933684510949388) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597603) (lf 3539285) (lf 101166479114282) (lf 1597603)) (node (lf 12416508069) (lf 8043591158634331406380) (lf 12416508069) (lf 12416508069)) (node (lf 97926681115943860034904068) (lf 9150593972437638709312) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731139018789) (lf 1130507971080994852) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647199) (lf 1008900880973791243) (lf 647199) (lf 647199)) (node (lf 12819243183) (lf 963864885371519020) (lf 12819243183) (lf 12819243183)) (node (lf 58829979607107) (lf 9371927886321861476428) (lf 58829979607107) (lf 58829979607107)) (node (lf 2105521) (lf 134706147819630) (lf 2105521) (lf 2105521))) (node (node (lf 14362542226) (lf 1008926169741606923) (lf 14362542226) (lf 14362542226)) (node (lf 1396180759832092722) (lf 9150611980239078457396) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 14295916739) (lf 1144034160576118874) (lf 14295916739) (lf 14295916739)) (node (lf 2007229) (lf 7453376393276635529224) (lf 2007229) (lf 2007229))) (node (node (lf 10625612834976808763408) (lf 8412553050711841521688) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 69823350956063) (lf 9150485882748046737466) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832853197) (lf 1130512367516958732) (lf 14832853197) (lf 14832853197)) (node (lf 3293467) (lf 828753601236353050) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221568645) (lf 3228009) (lf 891809490222497840) (lf 13221568645)) (node (lf 32438747504683) (lf 7379535393577343860780) (lf 32438747504683) (lf 32438747504683)) (node (lf 7822338331541218279556) (lf 8043735289215570313288) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143526567) (lf 1103489671985922086) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 11879456909) (lf 954863182198259723) (lf 11879456909) (lf 11879456909)) (node (lf 1369129474381430800) (lf 1035922479409578028) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 13758980293) (lf 8265105231896812109908) (lf 13758980293) (lf 13758980293)) (node (lf 2056403) (lf 1130514570298343492) (lf 2056403) (lf 2056403))) (node (node (lf 101715094446217) (lf 126450951569419) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974297) (lf 864791191127326774) (lf 101717107974297) (lf 101717107974297)) (node (lf 1098999269653250196) (lf 1117019159479009382) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9408965512754617893054) (lf 7305577262904345001996) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 2885984291) (lf 8265042148516679974936) (lf 2885984291) (lf 2885984291)) (node (lf 1144019871287689398) (lf 8412679170193105797178) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 69825364418639) (lf 1130514567077117972) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244331) (lf 7453223284083444187168) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9740205143287027277830) (lf 3252619) (lf 7453376422963449479230) (lf 9740205143287027277830)) (node (lf 1417261) (lf 8412580083304722071596) (lf 1417261) (lf 1417261)) (node (lf 118211393167559) (lf 8486484168583169130568) (lf 118211393167559) (lf 118211393167559)) (node (lf 1621353597059760200) (lf 1103490771766001706) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1728659) (lf 1116994970222805003) (lf 1728659) (lf 1728659)) (node (lf 1466419) (lf 8412580087702768582708) (lf 1466419) (lf 1466419)) (node (lf 1827023) (lf 9150611997831264501844) (lf 1827023) (lf 1827023)) (node (lf 8523800663) (lf 1130534361910591562) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805797013) (lf 8486276976612030644248) (lf 10805797013) (lf 10805797013)) (node (lf 16711622809) (lf 8265096208204882935862) (lf 16711622809) (lf 16711622809)) (node (lf 5839069209) (lf 1130500272620437512) (lf 5839069209) (lf 5839069209)) (node (lf 3285391) (lf 7453232280287582666764) (lf 3285391) (lf 3285391))) (node (node (lf 10773348923200854310916) (lf 8412670144302153367576) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 106115288670369) (lf 9372062984415078187066) (lf 106115288670369) (lf 106115288670369)) (node (lf 1008928926708973774) (lf 1103492969715548186) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3522871) (lf 7453232293481722200100) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548869) (lf 3227973) (lf 101166210678822) (lf 548869)) (node (lf 10847144907794593103878) (lf 8486529178191163850776) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161633475) (lf 954868681233039424) (lf 14161633475) (lf 14161633475)) (node (lf 6913024067) (lf 1130525562998865952) (lf 6913024067) (lf 6913024067))) (node (node (lf 11610988677) (lf 1026904284635267079) (lf 11610988677) (lf 11610988677)) (node (lf 3288719403) (lf 9150503889449974857772) (lf 3288719403) (lf 3288719403)) (node (lf 7047028745) (lf 8412670172889455689804) (lf 7047028745) (lf 7047028745)) (node (lf 13503584176538449985582) (lf 138000521297968) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 117108257235077) (lf 963886874261880843) (lf 117108257235077) (lf 117108257235077)) (node (lf 1387137825643986964) (lf 8412670159695316156468) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1843401) (lf 9150621006130030886998) (lf 1843401) (lf 1843401)) (node (lf 136905708437688) (lf 891813890416492552) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 990895282450497676) (lf 7896026202248525037592) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12685107373) (lf 8265006138411358617658) (lf 12685107373) (lf 12685107373)) (node (lf 12765570287405265141786) (lf 1130488178260787212) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3244303) (lf 828753600833699860) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409359877) (lf 3391835) (lf 7453376411968333201450) (lf 1409359877)) (node (lf 12416508041) (lf 9150395803058917769260) (lf 12416508041) (lf 12416508041)) (node (lf 125907840311491) (lf 9371981922920320254016) (lf 125907840311491) (lf 125907840311491)) (node (lf 134155788370084) (lf 1103492970386636836) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1695889) (lf 1116987273641295883) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 981879283881033772) (lf 16040452267) (lf 16040452267)) (node (lf 99740291233317385788735498) (lf 9150593979034708475980) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 679987) (lf 1103490773108179006) (lf 679987) (lf 679987))) (node (node (lf 1253401) (lf 1117012562409111563) (lf 1253401) (lf 1253401)) (node (lf 12819308727) (lf 7822257256844736544822) (lf 12819308727) (lf 12819308727)) (node (lf 14430134419) (lf 9150612004428334268512) (lf 14430134419) (lf 14430134419)) (node (lf 69826438225983) (lf 8781559980984648679432) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805780625) (lf 7379562404179991855128) (lf 10805780625) (lf 10805780625)) (node (lf 96114251522628260181950494) (lf 8265060181606887161914) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1843421) (lf 1130534357749841932) (lf 1843421) (lf 1843421)) (node (lf 3277089) (lf 765696606027989018) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074183301) (lf 3441003) (lf 999903583229689918) (lf 11074183301)) (node (lf 58827831861283) (lf 8264979109117012951084) (lf 58827831861283) (lf 58827831861283)) (node (lf 8412670172896167501956) (lf 954873079279550536) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407143297191) (lf 1130514568285077542) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187977) (lf 1144014369366392843) (lf 1187977) (lf 1187977)) (node (lf 11879702701) (lf 9372062976718496792620) (lf 11879702701) (lf 11879702701)) (node (lf 13758931085) (lf 9371909876321398472788) (lf 13758931085) (lf 13758931085)) (node (lf 1728691) (lf 138001863475268) (lf 1728691) (lf 1728691))) (node (node (lf 32437673615379) (lf 139646433312779) (lf 32437673615379) (lf 32437673615379)) (node (lf 12416639129) (lf 7896107283534492270646) (lf 12416639129) (lf 12416639129)) (node (lf 14430134471) (lf 1130480481410842632) (lf 14430134471) (lf 14430134471)) (node (lf 17249067201) (lf 8781316788803793485836) (lf 17249067201) (lf 17249067201))) (node (node (lf 11208532131) (lf 9150485864056349065240) (lf 11208532131) (lf 11208532131)) (node (lf 1581121) (lf 981886980462428218) (lf 1581121) (lf 1581121)) (node (lf 105785658228184424664121374) (lf 1130534358286712852) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3211569) (lf 7453277327278972731424) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10268844169) (lf 3449251) (lf 8781560010671462629438) (lf 10268844169)) (node (lf 24741897609229) (lf 7527172396562072010796) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023109831) (lf 1008916274808094792) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449960523) (lf 1130525563669954602) (lf 7449960523) (lf 7449960523))) (node (node (lf 29138736029715) (lf 981890277923356683) (lf 29138736029715) (lf 29138736029715)) (node (lf 3959840803) (lf 7896107282434980642868) (lf 3959840803) (lf 3959840803)) (node (lf 16040714443) (lf 1144030862041235540) (lf 16040714443) (lf 16040714443)) (node (lf 17114800375) (lf 134706147213416) (lf 17114800375) (lf 17114800375))) (node (node (lf 10403094669) (lf 7084360455804573614104) (lf 10403094669) (lf 10403094669)) (node (lf 32439015923739) (lf 8265105215404137693238) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510256153) (lf 1130507969201946632) (lf 6510256153) (lf 6510256153)) (node (lf 3449251) (lf 8191120057635816423436) (lf 3449251) (lf 3449251))) (node (node (lf 99517413499043) (lf 9371900836136794882072) (lf 99517413499043) (lf 99517413499043)) (node (lf 9445602264933595545760) (lf 8412616123096857378880) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1144036915530088654) (lf 1130534358689366042) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3506491) (lf 101166076461092) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 7453367402570055188518) (lf 548883)) (node (lf 12282290339) (lf 9150620972045170425880) (lf 12282290339) (lf 12282290339)) (node (lf 46734412128323) (lf 8412679173491640680512) (lf 46734412128323) (lf 46734412128323)) (node (lf 15369789603) (lf 1130534359092019232) (lf 15369789603) (lf 15369789603))) (node (node (lf 139275) (lf 1116976278524854283) (lf 139275) (lf 139275)) (node (lf 3154468903) (lf 8412670155297269645356) (lf 3154468903) (lf 3154468903)) (node (lf 13490495625) (lf 9371900864724097204300) (lf 13490495625) (lf 13490495625)) (node (lf 16040911023) (lf 134703329247300) (lf 16040911023) (lf 16040911023))) (node (node (lf 14295670933) (lf 116555346771979) (lf 14295670933) (lf 14295670933)) (node (lf 9002857885867424759956) (lf 8412679166894570913844) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1008919579920498832) (lf 9150593986731289870426) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2056379) (lf 7231979435594699227144) (lf 2056379) (lf 2056379))) (node (node (lf 6375612447) (lf 9371765728147973521432) (lf 6375612447) (lf 6375612447)) (node (lf 1581245) (lf 9371810782835944980538) (lf 1581245) (lf 1581245)) (node (lf 120410684874907) (lf 1130494775330652172) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178773) (lf 909828289731313684) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483134469) (lf 3162463) (lf 8781559999676346351658) (lf 2483134469)) (node (lf 12416589961) (lf 7822239236948668891180) (lf 12416589961) (lf 12416589961)) (node (lf 125908377215173) (lf 7822338331533634011208) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616135) (lf 1130534359360454692) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1140957193) (lf 864790088797028363) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959783715651750) (lf 8486511174787770613804) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 981897982156300482) (lf 9150611993433217990732) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2007267) (lf 1103503967247908926) (lf 2007267) (lf 2007267))) (node (node (lf 2214797321) (lf 123152416636939) (lf 2214797321) (lf 2214797321)) (node (lf 12819292339) (lf 8412553067204515938358) (lf 12819292339) (lf 12819292339)) (node (lf 5704933397) (lf 1144037459111002208) (lf 5704933397) (lf 5704933397)) (node (lf 141304358887647) (lf 5903624713299868942348) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15100813457) (lf 8265006119719660945432) (lf 15100813457) (lf 15100813457)) (node (lf 106115691372719) (lf 7896161328929044070458) (lf 106115691372719) (lf 106115691372719)) (node (lf 1826911) (lf 1103473178103300116) (lf 1826911) (lf 1826911)) (node (lf 3162407) (lf 101165405372442) (lf 3162407) (lf 3162407)))) (node (node (node (lf 73735) (lf 3309935) (lf 1071965575314260038) (lf 73735)) (node (lf 90068884532267569981440010) (lf 9150422824656682041388) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 56630151012419) (lf 8265105225299742343240) (lf 56630151012419) (lf 56630151012419)) (node (lf 1071983720075411622) (lf 1130534359494672422) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1204243) (lf 918836583665713163) (lf 1204243) (lf 1204243)) (node (lf 1450157) (lf 7379535397975390371892) (lf 1450157) (lf 1450157)) (node (lf 5302214727) (lf 9371927890719907987540) (lf 5302214727) (lf 5302214727)) (node (lf 2007253) (lf 1130525565549002822) (lf 2007253) (lf 2007253))) (node (node (lf 10404368998033136959498) (lf 7084324427007554584600) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115288703129) (lf 9150485880549023481910) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510272597) (lf 1130491476527284232) (lf 6510272597) (lf 6510272597)) (node (lf 2105569) (lf 7010456379322219577356) (lf 2105569) (lf 2105569))) (node (node (lf 11476983971) (lf 8043699234030272217112) (lf 11476983971) (lf 11476983971)) (node (lf 175926222913568) (lf 1008908578226700346) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025195727) (lf 1103475377529241626) (lf 123710025195727) (lf 123710025195727)) (node (lf 3375413) (lf 7453367399271520305184) (lf 3375413) (lf 3375413)))) (node (node (node (lf 106507) (lf 3219847) (lf 1071964470836527172) (lf 106507)) (node (lf 3288702989) (lf 8412616112101741101100) (lf 3288702989) (lf 3288702989)) (node (lf 1035945575865450695) (lf 1026930673317609544) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 13355938164155175485482) (lf 134702523875376) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 46732801122309) (lf 105560230330379) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148170915) (lf 900818888634728500) (lf 12148170915) (lf 12148170915)) (node (lf 13893214409) (lf 9150566962934502342742) (lf 13893214409) (lf 13893214409)) (node (lf 17114783975) (lf 7453151213295266594824) (lf 17114783975) (lf 17114783975))) (node (node (lf 14832328845) (lf 7896017195049270280216) (lf 14832328845) (lf 14832328845)) (node (lf 1414162721943142426) (lf 8412724203990356328502) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 8120967241) (lf 1130512367248523272) (lf 8120967241) (lf 8120967241)) (node (lf 3211529) (lf 101164465848332) (lf 3211529) (lf 3211529))) (node (node (lf 11611185285) (lf 8486466127796380549144) (lf 11611185285) (lf 11611185285)) (node (lf 1597507) (lf 7822338327135587500096) (lf 1597507) (lf 1597507)) (node (lf 15101321437) (lf 1103478676466827296) (lf 15101321437) (lf 15101321437)) (node (lf 3277119) (lf 909817291662245924) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 999890383721447462) (lf 1335429)) (node (lf 15503646887) (lf 9372062965723380514840) (lf 15503646887) (lf 15503646887)) (node (lf 55531042086981) (lf 981890278997311552) (lf 55531042086981) (lf 55531042086981)) (node (lf 1876069) (lf 1103478676735262756) (lf 1876069) (lf 1876069))) (node (node (lf 253963) (lf 837764092583575559) (lf 253963) (lf 253963)) (node (lf 7449468967) (lf 9371900847131911159852) (lf 7449468967) (lf 7449468967)) (node (lf 58829174317131) (lf 9150548943038434689100) (lf 58829174317131) (lf 58829174317131)) (node (lf 1144045712428351662) (lf 134705074077790) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 14429659283) (lf 1035945568885194763) (lf 14429659283) (lf 14429659283)) (node (lf 1499191) (lf 8412724202890844700724) (lf 1499191) (lf 1499191)) (node (lf 6107619411) (lf 9371972930014716657754) (lf 6107619411) (lf 6107619411)) (node (lf 2105589) (lf 855758702970912776) (lf 2105589) (lf 2105589))) (node (node (lf 1318945) (lf 7822257240352062128152) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 8265042167208377647162) (lf 1564735) (lf 1564735)) (node (lf 9224362949183415074970) (lf 1130500272888872972) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162395) (lf 8781559987581718446100) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 8191210149419573297200) (lf 4630814725)) (node (lf 101166211170440) (lf 8486322023603420708908) (lf 101166211170440) (lf 101166211170440)) (node (lf 117111747289221) (lf 918844282260521032) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 134702523793446) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 3288473609) (lf 1116991671687872523) (lf 3288473609) (lf 3288473609)) (node (lf 11215908654132681342992) (lf 8486529189186280128556) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119860593516738) (lf 1117004865827848268) (lf 119860593516738) (lf 119860593516738)) (node (lf 2023651) (lf 1130534361105285182) (lf 2023651) (lf 2023651))) (node (node (lf 10805780617) (lf 125351439925259) (lf 10805780617) (lf 10805780617)) (node (lf 16577388711) (lf 7822284278442500816950) (lf 16577388711) (lf 16577388711)) (node (lf 1098999269653364932) (lf 9371981942711529554020) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9445881521099734106334) (lf 6493920523659648335884) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 123708011454609) (lf 9371810764144247308312) (lf 123708011454609) (lf 123708011454609)) (node (lf 140200551866551) (lf 954865382698156090) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825498701911) (lf 138001058529300) (lf 69825498701911) (lf 69825498701911)) (node (lf 3309863) (lf 7453376403172240179226) (lf 3309863) (lf 3309863)))) (node (node (node (lf 9739988966106397196292) (lf 3391859) (lf 130854232637544) (lf 9739988966106397196292)) (node (lf 95669055742114) (lf 7822284272944942678060) (lf 95669055742114) (lf 95669055742114)) (node (lf 98531217821735768226848774) (lf 9150548940839411433544) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500755045) (lf 1103486373719425066) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013707411) (lf 1026922976333217803) (lf 12013707411) (lf 12013707411)) (node (lf 12953460881) (lf 7822284277342989189172) (lf 12953460881) (lf 12953460881)) (node (lf 7449731143) (lf 9150593983432754987092) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 1130534361642156102) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698111123) (lf 7895981166252251250712) (lf 14698111123) (lf 14698111123)) (node (lf 136901614280857) (lf 8412634131997808754742) (lf 136901614280857) (lf 136901614280857)) (node (lf 6510272585) (lf 1130494775062216712) (lf 6510272585) (lf 6510272585)) (node (lf 3187075) (lf 8781343810401557757964) (lf 3187075) (lf 3187075))) (node (node (lf 15235113123) (lf 918817893981454360) (lf 15235113123) (lf 15235113123)) (node (lf 106115691389089) (lf 1035930175990972474) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202833862863) (lf 1130507970409906202) (lf 140202833862863) (lf 140202833862863)) (node (lf 3522869) (lf 8191264183819008819232) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1155085) (lf 3408255) (lf 1071965570348154950) (lf 1155085)) (node (lf 95119232770189) (lf 9371846803936382615596) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259987013) (lf 9150620998433449492552) (lf 57729259987013) (lf 57729259987013)) (node (lf 827469) (lf 1103489672657010736) (lf 827469) (lf 827469))) (node (node (lf 99516071190675) (lf 1144024264971190283) (lf 99516071190675) (lf 99516071190675)) (node (lf 12282388627) (lf 7896125296833490157620) (lf 12282388627) (lf 12282388627)) (node (lf 1695945) (lf 1008923971389489238) (lf 1695945) (lf 1695945)) (node (lf 16577781943) (lf 7453223270889304653832) (lf 16577781943) (lf 16577781943))) (node (node (lf 12684894349) (lf 810731502924365848) (lf 12684894349) (lf 12684894349)) (node (lf 105015911211163) (lf 9150611981338590085174) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691792315561036808216) (lf 1130525561388253192) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3326217) (lf 891789699013197836) (lf 3326217) (lf 3326217))) (node (node (lf 15369281669) (lf 8265123213309972791320) (lf 15369281669) (lf 15369281669)) (node (lf 97322144410151951708749891) (lf 8412634137495366893632) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 141302345490593) (lf 1103486373048336416) (lf 141302345490593) (lf 141302345490593)) (node (lf 3375425) (lf 828759099599880230) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90117) (lf 3457347) (lf 891813892429758502) (lf 90117)) (node (lf 8412526040113556504708) (lf 1008889886529028120) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13624729795) (lf 7896161332227578953792) (lf 13624729795) (lf 13624729795)) (node (lf 6913040483) (lf 1103492970118201376) (lf 6913040483) (lf 6913040483))) (node (node (lf 11611021453) (lf 837753097467133963) (lf 11611021453) (lf 11611021453)) (node (lf 846771849111306380) (lf 8412634126500250615852) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7047028805) (lf 7896161338824648720460) (lf 7047028805) (lf 7047028805)) (node (lf 69826438324303) (lf 1103503966308384816) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10268876933) (lf 112157300195339) (lf 10268876933) (lf 10268876933)) (node (lf 29140480991253) (lf 9150503893848021368884) (lf 29140480991253) (lf 29140480991253)) (node (lf 1843405) (lf 9150611998930776129622) (lf 1843405) (lf 1843405)) (node (lf 140754200477940) (lf 765686710423339016) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 990879889287708812) (lf 7379517368183718068248) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 9224227823600260169882) (lf 7527136375461634375738) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1558297154224275482) (lf 1103463281961631756) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293453) (lf 7453178241490100633620) (lf 3293453) (lf 3293453)))) (node (node (node (lf 106663500726404) (lf 3178841) (lf 7453340383171314171946) (lf 106663500726404)) (node (lf 11208532105) (lf 8264952087519248678956) (lf 11208532105) (lf 11208532105)) (node (lf 117111478853827) (lf 1026926275271098432) (lf 117111478853827) (lf 117111478853827)) (node (lf 13134550210374361710628) (lf 1103489671851704356) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 647215) (lf 1026915279751708683) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 9150548925446248644652) (lf 16040468655) (lf 16040468655)) (node (lf 99739700883462732043010058) (lf 8412724216084984234060) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 17181819056) (lf 138004682702958) (lf 17181819056) (lf 17181819056))) (node (node (lf 117659959230610) (lf 1026940568519524363) (lf 117659959230610) (lf 117659959230610)) (node (lf 1396180759362289702) (lf 1116991671688314932) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 14295916691) (lf 9372063002007264231514) (lf 14295916691) (lf 14295916691)) (node (lf 1810621) (lf 891787499989942280) (lf 1810621) (lf 1810621))) (node (node (lf 10625756950164884619280) (lf 837753100688637976) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 34638576148511) (lf 9371846811632964010042) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810651) (lf 1130514566540247052) (lf 1810651) (lf 1810651)) (node (lf 3178785) (lf 7453232287984164061210) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 909823888732012592) (lf 10000375941)) (node (lf 58827831877675) (lf 7527109346167288709164) (lf 58827831877675) (lf 58827831877675)) (node (lf 8412634141899923931268) (lf 8265096218100487585864) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 127008828350631) (lf 1103490771497566246) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1187981) (lf 1026920777309929483) (lf 1187981) (lf 1187981)) (node (lf 1369129474381414416) (lf 9150620983040286703660) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 13758980237) (lf 8412679184486756958292) (lf 13758980237) (lf 13758980237)) (node (lf 2056371) (lf 1103503967650562116) (lf 2056371) (lf 2056371))) (node (node (lf 101715631349897) (lf 1117019159478976523) (lf 101715631349897) (lf 101715631349897)) (node (lf 136901614297269) (lf 9150449851752004452406) (lf 136901614297269) (lf 136901614297269)) (node (lf 1761367) (lf 1144040757645885542) (lf 1761367) (lf 1761367)) (node (lf 17249067257) (lf 7453151215494289850380) (lf 17249067257) (lf 17249067257))) (node (node (lf 2886000675) (lf 8412616101106624823320) (lf 2886000675) (lf 2886000675)) (node (lf 1144019871287689390) (lf 8265123232001670463546) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 69825364418591) (lf 1130525562193559572) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260715) (lf 828753601639006240) (lf 3260715) (lf 3260715)))) (node (node (node (lf 9731907717) (lf 3375481) (lf 891817186803892286) (lf 9731907717)) (node (lf 26941055131685) (lf 8486367059599694495788) (lf 26941055131685) (lf 26941055131685)) (node (lf 127007486189767) (lf 9371927884122838220872) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196222757368004680) (lf 1130512369530224682) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 12013756563) (lf 1144016568389681163) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 864790091615698996) (lf 3691421747) (lf 3691421747)) (node (lf 1958095) (lf 9371972926716181774420) (lf 1958095) (lf 1958095)) (node (lf 8523800631) (lf 134705073422430) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805797005) (lf 774702705905336344) (lf 10805797005) (lf 10805797005)) (node (lf 9150449853405433594008) (lf 8412670160794827784246) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 8120885273) (lf 134702523547656) (lf 8120885273) (lf 8120885273)) (node (lf 3293443) (lf 747674510937079820) (lf 3293443) (lf 3293443))) (node (node (lf 11611185315) (lf 8486457120597125791768) (lf 11611185315) (lf 11611185315)) (node (lf 141300197695649) (lf 7822320312737077985344) (lf 141300197695649) (lf 141300197695649)) (node (lf 1144037465621479638) (lf 1130514567479771162) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3359035) (lf 7453250307880231714852) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286731) (lf 3342661) (lf 1071957877524906022) (lf 286731)) (node (lf 10847144912193109417990) (lf 1026904285038542872) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15235375299) (lf 9150539929242110165056) (lf 15235375299) (lf 15235375299)) (node (lf 7181459523) (lf 134700912672800) (lf 7181459523) (lf 7181459523))) (node (node (lf 13758472325) (lf 1026904284635267083) (lf 13758472325) (lf 13758472325)) (node (lf 3288719399) (lf 9371864818334892130348) (lf 3288719399) (lf 3288719399)) (node (lf 13490512069) (lf 8486457149184428113996) (lf 13490512069) (lf 13490512069)) (node (lf 13503584176538181550126) (lf 1130534360165761072) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 117110136316053) (lf 1026937269984591879) (lf 117110136316053) (lf 117110136316053)) (node (lf 169328347742228) (lf 954862084163272756) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101141137) (lf 1117010363385987158) (lf 15101141137) (lf 15101141137)) (node (lf 140754200461496) (lf 909828288926007304) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 990895282853150860) (lf 8264961083723387158552) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1548475) (lf 8486367067296275890234) (lf 1548475) (lf 1548475)) (node (lf 122610245066955) (lf 1130491476795719692) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260687) (lf 7453232284685629177876) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483101701) (lf 3440987) (lf 891806191687614506) (lf 2483101701)) (node (lf 12416589989) (lf 6863008545114027376684) (lf 12416589989) (lf 12416589989)) (node (lf 125908377182403) (lf 1116998268758081600) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099004218327990436) (lf 1130514568150859812) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1695919) (lf 1144008871808172043) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 9150566939844758159404) (lf 12819226791) (lf 12819226791)) (node (lf 113813212455107) (lf 9371954907919625748556) (lf 113813212455107) (lf 113813212455107)) (node (lf 1666396739890462770) (lf 1130512370872401982) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 18143619751945) (lf 1144034160575987723) (lf 18143619751945) (lf 18143619751945)) (node (lf 135802505339063) (lf 7896044233139708969014) (lf 135802505339063) (lf 135802505339063)) (node (lf 14698569923) (lf 9371972933313251541088) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884563640414) (lf 999873891047030792) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 12953329817) (lf 7822284261949826400280) (lf 12953329817) (lf 12953329817)) (node (lf 106115691405495) (lf 918836585679126586) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832804045) (lf 1130488178797658132) (lf 14832804045) (lf 14832804045)) (node (lf 3293473) (lf 7453277323980437848090) (lf 3293473) (lf 3293473)))) (node (node (node (lf 13221666949) (lf 3162479) (lf 909834889216999492) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 8412553061706957799468) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1630279) (lf 9150539933640156676168) (lf 1630279) (lf 1630279)) (node (lf 135805189808295) (lf 1130525563401519142) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879587985) (lf 864793387331960839) (lf 11879587985) (lf 11879587985)) (node (lf 1450159) (lf 8264961099116549947444) (lf 1450159) (lf 1450159)) (node (lf 14832738445) (lf 8265123246295321624660) (lf 14832738445) (lf 14832738445)) (node (lf 9224480056518695862450) (lf 1103512763743715396) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738740763) (lf 1144050653250650123) (lf 50031738740763) (lf 50031738740763)) (node (lf 16711622839) (lf 8265042165009354391606) (lf 16711622839) (lf 16711622839)) (node (lf 14967038151) (lf 1103463281693196296) (lf 14967038151) (lf 14967038151)) (node (lf 2105593) (lf 6125012663782550487052) (lf 2105593) (lf 2105593))) (node (node (lf 11476967587) (lf 9371846792941266337816) (lf 11476967587) (lf 11476967587)) (node (lf 35738356162593) (lf 9150566947541339553850) (lf 35738356162593) (lf 35738356162593)) (node (lf 105785658228184424395685918) (lf 1130491477735243802) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244337) (lf 792721502327144480) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13490069641) (lf 3473785) (lf 891820485338775620) (lf 13490069641)) (node (lf 3020251149) (lf 7822320301741961707564) (lf 3020251149) (lf 3020251149)) (node (lf 963883583378350274) (lf 9150593976835685220424) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 7449960491) (lf 134701583761450) (lf 7449960491) (lf 7449960491))) (node (node (lf 46732801122323) (lf 1008911876090232843) (lf 46732801122323) (lf 46732801122323)) (node (lf 3959840787) (lf 8265042163909842763828) (lf 3959840787) (lf 3959840787)) (node (lf 14966972615) (lf 9372062998708729348180) (lf 14966972615) (lf 14966972615)) (node (lf 16712130791) (lf 138004682096744) (lf 16712130791) (lf 16712130791))) (node (node (lf 12684845205) (lf 7379508360984463310872) (lf 12684845205) (lf 12684845205)) (node (lf 1414164371814629418) (lf 8412679167994082541622) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 8120868937) (lf 1103489669972656136) (lf 8120868937) (lf 8120868937)) (node (lf 3547567) (lf 765688909446594572) (lf 3547567) (lf 3547567))) (node (node (lf 125905692565667) (lf 8043744270026546003992) (lf 125905692565667) (lf 125905692565667)) (node (lf 9445602264933595480224) (lf 8486403099391829803072) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1843297) (lf 1130493677161185312) (lf 1843297) (lf 1843297)) (node (lf 3522875) (lf 7453340379872779288612) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548899) (lf 3260743) (lf 7453376409769309945894) (lf 548899)) (node (lf 15503515811) (lf 9371981900930087698456) (lf 15503515811) (lf 15503515811)) (node (lf 46734412161093) (lf 963875880487796800) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504007363) (lf 1130494776941264932) (lf 15504007363) (lf 15504007363))) (node (node (lf 253969) (lf 1143997876691730443) (lf 253969) (lf 253969)) (node (lf 4228243499) (lf 8486457131592242069548) (lf 4228243499) (lf 4228243499)) (node (lf 110514207752328) (lf 8265105227498765598796) (lf 110514207752328) (lf 110514207752328)) (node (lf 17114718415) (lf 134703463465030) (lf 17114718415) (lf 17114718415))) (node (node (lf 117110136283269) (lf 1117009263874179083) (lf 117110136283269) (lf 117110136283269)) (node (lf 9002839869819446395028) (lf 963869283418030132) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1728595) (lf 9371954915616207143002) (lf 1728595) (lf 1728595)) (node (lf 2105595) (lf 7305766411889671651336) (lf 2105595) (lf 2105595))) (node (node (lf 4228112411) (lf 7084387477402337886232) (lf 4228112411) (lf 4228112411)) (node (lf 12685058221) (lf 7527172404258653405242) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675210) (lf 1103475376589717516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195157) (lf 7453340371076686266388) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630618117) (lf 3211615) (lf 909828291610361904) (lf 4630618117)) (node (lf 828759099600830600) (lf 7896026213243641315372) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 117111478853765) (lf 7896125307828606435400) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616103) (lf 1130496976098770982) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 2214731789) (lf 918833285130780683) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 1008900881645305900) (lf 1450033) (lf 1450033)) (node (lf 113263389532354) (lf 9371972922318135263308) (lf 113263389532354) (lf 113263389532354)) (node (lf 2007251) (lf 1130525565012131902) (lf 2007251) (lf 2007251))) (node (node (lf 10805780629) (lf 1117015860944044043) (lf 10805780629) (lf 10805780629)) (node (lf 12282388647) (lf 837769593363054646) (lf 12282388647) (lf 12282388647)) (node (lf 5704818709) (lf 9372063005305799114848) (lf 5704818709) (lf 5704818709)) (node (lf 141304358887615) (lf 6051198665889813790732) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15101075617) (lf 8412580072309605793816) (lf 15101075617) (lf 15101075617)) (node (lf 140200686117047) (lf 8043735281518988918842) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690034775) (lf 1103478675661520916) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211559) (lf 7305766421785276301338) (lf 3211559) (lf 3211559)))) (node (node (node (lf 319495) (lf 3342703) (lf 999910180299456586) (lf 319495)) (node (lf 102816082665643) (lf 9371783753541599313964) (lf 102816082665643) (lf 102816082665643)) (node (lf 98530627489893313900199942) (lf 8412679177889687191624) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108012517094375590) (lf 1103478677137915946) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1812111379) (lf 954865381221548043) (lf 1812111379) (lf 1812111379)) (node (lf 106114751766673) (lf 7822257255745224917044) (lf 106114751766673) (lf 106114751766673)) (node (lf 6375989323) (lf 8412724220483030745172) (lf 6375989323) (lf 6375989323)) (node (lf 2007221) (lf 134703462809670) (lf 2007221) (lf 2007221))) (node (node (lf 10404369013426501148682) (lf 7379472332187444281368) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 136902151184565) (lf 9371846809433940754486) (lf 136902151184565) (lf 136902151184565)) (node (lf 5839167561) (lf 1103472077786349576) (lf 5839167561) (lf 5839167561)) (node (lf 2105537) (lf 7305604284502109274124) (lf 2105537) (lf 2105537))) (node (node (lf 12013854883) (lf 8265060162915189489688) (lf 12013854883) (lf 12013854883)) (node (lf 106115691421873) (lf 9150593969139103825978) (lf 106115691421873) (lf 106115691421873)) (node (lf 140202833862875) (lf 1130496975293464602) (lf 140202833862875) (lf 140202833862875)) (node (lf 3391797) (lf 882793494874718240) (lf 3391797) (lf 3391797)))) (node (node (node (lf 221195) (lf 3416479) (lf 909835983359918150) (lf 221195)) (node (lf 97318390292645) (lf 8486403088396713525292) (lf 97318390292645) (lf 97318390292645)) (node (lf 1035945575865442498) (lf 9150611991234194735176) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 876645) (lf 138001058758704) (lf 876645) (lf 876645))) (node (node (lf 10182836929063844724740) (lf 1144019866924613643) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12148170899) (lf 9150485879449511854132) (lf 12148170899) (lf 12148170899)) (node (lf 15101190349) (lf 9371927891819419615318) (lf 15101190349) (lf 15101190349)) (node (lf 17114783959) (lf 7453178234893030866952) (lf 17114783959) (lf 17114783959))) (node (node (lf 10805747853) (lf 8264952076524132401176) (lf 10805747853) (lf 10805747853)) (node (lf 105016045559979) (lf 1008906379203444790) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510157849) (lf 1103492968507588616) (lf 6510157849) (lf 6510157849)) (node (lf 3227913) (lf 7453340366678639755276) (lf 3227913) (lf 3227913))) (node (node (lf 15369347237) (lf 963853890255241240) (lf 15369347237) (lf 15369347237)) (node (lf 4765294659) (lf 7896125303430559924288) (lf 4765294659) (lf 4765294659)) (node (lf 123710025212065) (lf 1130500274231050272) (lf 123710025212065) (lf 123710025212065)) (node (lf 3309887) (lf 8781559996377811468324) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 8781650069469870669862) (lf 1597573)) (node (lf 127005875364007) (lf 6715425585324827770924) (lf 127005875364007) (lf 127005875364007)) (node (lf 97926090784102505085681668) (lf 9371927879724791709760) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 57731139264549) (lf 1130500274499485732) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 385035) (lf 837764092583575563) (lf 385035) (lf 385035)) (node (lf 7449600047) (lf 8265105209906579554348) (lf 7449600047) (lf 7449600047)) (node (lf 50032947060803) (lf 8412697194487219961932) (lf 50032947060803) (lf 50032947060803)) (node (lf 2105583) (lf 138003608961118) (lf 2105583) (lf 2105583))) (node (node (lf 14429905049) (lf 117654858416139) (lf 14429905049) (lf 14429905049)) (node (lf 34638307680295) (lf 1008905279691817012) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107586627) (lf 1035947768177016922) (lf 6107586627) (lf 6107586627)) (node (lf 2105565) (lf 7305793433487435923464) (lf 2105565) (lf 2105565))) (node (node (lf 35736342700049) (lf 7896044216647034552344) (lf 35736342700049) (lf 35736342700049)) (node (lf 35738356244535) (lf 8412616119798322495546) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956382669815962) (lf 1130507969470382092) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195163) (lf 7010483408616565243930) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9463472261) (lf 3514795) (lf 7453367408067613327408) (lf 9463472261)) (node (lf 101166882275464) (lf 819749697295401004) (lf 101166882275464) (lf 101166882275464)) (node (lf 125907840311429) (lf 9150503904843137646664) (lf 125907840311429) (lf 125907840311429)) (node (lf 108203214782563847118798886) (lf 138001058676774) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 3288604689) (lf 1144013269854748683) (lf 3288604689) (lf 3288604689)) (node (lf 1369129474381430828) (lf 1026915280154820652) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 1679437) (lf 1144026463994724428) (lf 1679437) (lf 1679437)) (node (lf 2023635) (lf 1103490773510832196) (lf 2023635) (lf 2023635))) (node (node (lf 12416458905) (lf 1117018059967332359) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651925158) (lf 8043645207327418089526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364884) (lf 1117018059967381604) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9445881521099734106302) (lf 828743704692031500) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1008911880453030032) (lf 7527172385566955733016) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 140200551866543) (lf 9150539925943575281722) (lf 140200551866543) (lf 140200551866543)) (node (lf 69825498701903) (lf 1103489670777962516) (lf 69825498701903) (lf 69825498701903)) (node (lf 3326247) (lf 8191246166121964421146) (lf 3326247) (lf 3326247)))) (node (node (node (lf 79791760533807327459983364) (lf 3424627) (lf 7305793463174249873470) (lf 79791760533807327459983364)) (node (lf 102266259734699) (lf 7896071249239915102252) (lf 102266259734699) (lf 102266259734699)) (node (lf 98531217821735768159698950) (lf 9371909869724328706120) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273498697) (lf 1130507971483648042) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14161191059) (lf 1035930175722176523) (lf 14161191059) (lf 14161191059)) (node (lf 1581233) (lf 7896071253637961613364) (lf 1581233) (lf 1581233)) (node (lf 7449862223) (lf 9371954912317672259668) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 1103503968053215306) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698373275) (lf 8043555118842196099096) (lf 14698373275) (lf 14698373275)) (node (lf 12953526425) (lf 918834386655871030) (lf 12953526425) (lf 12953526425)) (node (lf 8120967255) (lf 1103475376321282056) (lf 8120967255) (lf 8120967255)) (node (lf 3219847) (lf 7453205258689818394636) (lf 3219847) (lf 3219847))) (node (node (lf 8338730055520019054755) (lf 9150503878454858579992) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691323553) (lf 9371981919621785370682) (lf 106115691323553) (lf 106115691323553)) (node (lf 140202699612375) (lf 1103489671180615706) (lf 140202699612375) (lf 140202699612375)) (node (lf 3359031) (lf 909815092638990368) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9887652990688889487364) (lf 3441023) (lf 8781650089261079969866) (lf 9887652990688889487364)) (node (lf 97318390243469) (lf 7822338316140471222316) (lf 97318390243469) (lf 97318390243469)) (node (lf 40136939708425) (lf 9371981927318366765128) (lf 40136939708425) (lf 40136939708425)) (node (lf 827437) (lf 1130511270421233712) (lf 827437) (lf 827437))) (node (node (lf 117108257235091) (lf 981896874993221643) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550824099) (lf 8043699249423435006004) (lf 12550824099) (lf 12550824099)) (node (lf 1843407) (lf 9150593984532266614870) (lf 1843407) (lf 1843407)) (node (lf 16577650871) (lf 828753600028393480) (lf 16577650871) (lf 16577650871))) (node (node (lf 14832377997) (lf 9150395792063801491480) (lf 14832377997) (lf 14832377997)) (node (lf 102816351084699) (lf 1116992771199942710) (lf 102816351084699) (lf 102816351084699)) (node (lf 12691900401952093700120) (lf 134699302060040) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3178765) (lf 8191264172823892541452) (lf 3178765) (lf 3178765))) (node (node (lf 99517413499013) (lf 8412697165899917639704) (lf 99517413499013) (lf 99517413499013)) (node (lf 13356277955) (lf 8486421113790339317824) (lf 13356277955) (lf 13356277955)) (node (lf 15101304993) (lf 1130507970812559392) (lf 15101304993) (lf 15101304993)) (node (lf 3408193) (lf 7453277330577507614758) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3178821) (lf 909828290939273254) (lf 155653)) (node (lf 1368103) (lf 9150593950447406153752) (lf 1368103) (lf 1368103)) (node (lf 14161600707) (lf 8265096213702441074752) (lf 14161600707) (lf 14161600707)) (node (lf 7181475939) (lf 1130514567882424352) (lf 7181475939) (lf 7181475939))) (node (node (lf 13758505101) (lf 864774695634010123) (lf 13758505101) (lf 13758505101)) (node (lf 846773498580074636) (lf 8486421102795223040044) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 4899512329) (lf 8043735291414593568844) (lf 4899512329) (lf 4899512329)) (node (lf 69826438291535) (lf 1130525564072607792) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12147957909) (lf 1117004865827602443) (lf 12147957909) (lf 12147957909)) (node (lf 169328347856932) (lf 7896161325630509187124) (lf 169328347856932) (lf 169328347856932)) (node (lf 15101173905) (lf 9371972927815693402198) (lf 15101173905) (lf 15101173905)) (node (lf 1153058410315284664) (lf 7453277314084833198088) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 990895282853200020) (lf 7527091320773662916632) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12953559227) (lf 7822284280641524072506) (lf 12953559227) (lf 12953559227)) (node (lf 1558297154224209946) (lf 1130484879725854732) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162383) (lf 7453205263087864905748) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3227993) (lf 7453367404769078444074) (lf 1089541)) (node (lf 12416589991) (lf 8412526040109193527340) (lf 12416589991) (lf 12416589991)) (node (lf 125907571876035) (lf 9150611986836148224064) (lf 125907571876035) (lf 125907571876035)) (node (lf 125909316706469) (lf 1103490771363348516) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81605370723245044590002182) (lf 1035922479140667403) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 8412697176895033917484) (lf 11745452199) (lf 11745452199)) (node (lf 99740291179273090748661770) (lf 8486511192379956658252) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974947) (lf 1103489673596534846) (lf 974947) (lf 974947))) (node (node (lf 14362787992) (lf 1035947767908483083) (lf 14362787992) (lf 14362787992)) (node (lf 12416639155) (lf 1144013269855191092) (lf 12416639155) (lf 12416639155)) (node (lf 14698602707) (lf 8486529217773582450784) (lf 14698602707) (lf 14698602707)) (node (lf 1153058959936684220) (lf 8191264170624869285896) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 10625756967207516225552) (lf 9150422813661565763608) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 69823216705591) (lf 7822338323837052616762) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101305045) (lf 1130525561656688652) (lf 15101305045) (lf 15101305045)) (node (lf 3211553) (lf 8191102050933888303130) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074117765) (lf 3342697) (lf 8781560002974881234992) (lf 11074117765)) (node (lf 32438747488291) (lf 7822257251347178405932) (lf 32438747488291) (lf 32438747488291)) (node (lf 8412670170696942895236) (lf 8412670170690432434248) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805726941383) (lf 1130512369261789222) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 10805715081) (lf 1035927976698888203) (lf 10805715081) (lf 10805715081)) (node (lf 11879702701) (lf 1116987273641803820) (lf 11879702701) (lf 11879702701)) (node (lf 112713566560397) (lf 963886875604074580) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859795) (lf 1130525565414785092) (lf 1859795) (lf 1859795))) (node (node (lf 828750302635262088) (lf 1144040757645852683) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953526455) (lf 7527172402059630149686) (lf 12953526455) (lf 12953526455)) (node (lf 6376054855) (lf 1144050653250650218) (lf 6376054855) (lf 6376054855)) (node (lf 2105599) (lf 8191020978444014092300) (lf 2105599) (lf 2105599))) (node (node (lf 3422871587) (lf 8486403077401597247512) (lf 3422871587) (lf 3422871587)) (node (lf 1144019871287656622) (lf 8412697184591615311930) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 105784551419033653416149022) (lf 134700107366420) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309867) (lf 7453232291282698944544) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10268778629) (lf 3408249) (lf 8191264200311683235902) (lf 10268778629)) (node (lf 26941055131661) (lf 864785693569187884) (lf 26941055131661) (lf 26941055131661)) (node (lf 127008023060679) (lf 8412724213885960978504) (lf 127008023060679) (lf 127008023060679)) (node (lf 1621361843598311496) (lf 1103492970789290026) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 14161240211) (lf 954868679756480523) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 7527172400960118521908) (lf 3959857203) (lf 3959857203)) (node (lf 13893198023) (lf 1035944469642133588) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 138003608305758) (lf 7986798647) (lf 7986798647))) (node (node (lf 12684894363) (lf 9150359763266782461976) (lf 12684894363) (lf 12684894363)) (node (lf 1531963) (lf 954863183674900534) (lf 1531963) (lf 1531963)) (node (lf 6510256201) (lf 138001058430984) (lf 6510256201) (lf 6510256201)) (node (lf 3318163) (lf 828755799320117260) (lf 3318163) (lf 3318163))) (node (node (lf 12148056227) (lf 954846691000483864) (lf 12148056227) (lf 12148056227)) (node (lf 7121298999747529801888) (lf 7896107289032050409536) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1144037465621479630) (lf 1130525562596212762) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3391803) (lf 7453277329477995986980) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548875) (lf 3162439) (lf 7453340380972290916390) (lf 548875)) (node (lf 88859811120685952352403462) (lf 9150611964845915668504) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8338874188302428700867) (lf 9371900858127027437632) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504023779) (lf 137999447556128) (lf 15504023779) (lf 15504023779))) (node (node (lf 13758734477) (lf 1035911484024225803) (lf 13758734477) (lf 13758734477)) (node (lf 4228259887) (lf 7896161321232462676012) (lf 4228259887) (lf 4228259887)) (node (lf 110514274869385) (lf 954875278302806092) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718439) (lf 134702926594110) (lf 17114718439) (lf 17114718439))) (node (node (lf 12147925125) (lf 1026937269984591883) (lf 12147925125) (lf 12147925125)) (node (lf 101716973625493) (lf 9150539922645040398388) (lf 101716973625493) (lf 101716973625493)) (node (lf 1646737) (lf 9372062999808240975958) (lf 1646737) (lf 1646737)) (node (lf 2089211) (lf 101164197412872) (lf 2089211) (lf 2089211))) (node (node (lf 2214846491) (lf 8412535036313332006936) (lf 2214846491) (lf 2214846491)) (node (lf 12953559221) (lf 864793390150582330) (lf 12953559221) (lf 12953559221)) (node (lf 122610245066907) (lf 1103472078054785036) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 7453250299084138692628) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 8191264189316566958122) (lf 4630585349)) (node (lf 11879620745) (lf 7379517379178834346028) (lf 11879620745) (lf 11879620745)) (node (lf 117111747322053) (lf 1144019866924957760) (lf 117111747322053) (lf 117111747322053)) (node (lf 134155788124324) (lf 1130525563267301412) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 13825851536) (lf 819754091852234763) (lf 13825851536) (lf 13825851536)) (node (lf 16040452263) (lf 9371927868729675431980) (lf 16040452263) (lf 16040452263)) (node (lf 120410416455883) (lf 8486529206778466173004) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023669) (lf 1103492972131467326) (lf 2023669) (lf 2023669))) (node (node (lf 2214797333) (lf 1026943867054456843) (lf 2214797333) (lf 2214797333)) (node (lf 12416639143) (lf 8043618185729653817398) (lf 12416639143) (lf 12416639143)) (node (lf 14698569875) (lf 9371981940512506298464) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884563640382) (lf 1071931485487693832) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 15100813465) (lf 7896071238244798824472) (lf 15100813465) (lf 15100813465)) (node (lf 106115691405487) (lf 9150503897146556252218) (lf 106115691405487) (lf 106115691405487)) (node (lf 1810645) (lf 1103469879568367636) (lf 1810645) (lf 1810645)) (node (lf 3195173) (lf 855785094605422618) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3244399) (lf 909835988728627270) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 8486340038001930223660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 56629748359235) (lf 9371900862525073948744) (lf 56629748359235) (lf 56629748359235)) (node (lf 1108016365720846534) (lf 134701315325990) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1319057) (lf 864793387331960843) (lf 1319057) (lf 1319057)) (node (lf 12953460911) (lf 819754095341912116) (lf 12953460911) (lf 12953460911)) (node (lf 990904631520952460) (lf 8412697198885266473044) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2040053) (lf 1130534361507938372) (lf 2040053) (lf 2040053))) (node (node (lf 50031738707987) (lf 6641602569237720039448) (lf 50031738707987) (lf 50031738707987)) (node (lf 136901614297241) (lf 8412616117599299239990) (lf 136901614297241) (lf 136901614297241)) (node (lf 16577650887) (lf 1130488177992351752) (lf 16577650887) (lf 16577650887)) (node (lf 17249018081) (lf 6272586616372495335436) (lf 17249018081) (lf 17249018081))) (node (node (lf 12013838499) (lf 7822338305145354944536) (lf 12013838499) (lf 12013838499)) (node (lf 175926223028272) (lf 9371927876426256826426) (lf 175926223028272) (lf 175926223028272)) (node (lf 105785658223678075989245982) (lf 1130493676758532122) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260721) (lf 909828290536620064) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13490135177) (lf 3539321) (lf 909834883848290372) (lf 13490135177)) (node (lf 26941055082509) (lf 7896107278036934131756) (lf 26941055082509) (lf 26941055082509)) (node (lf 1035941177416278210) (lf 9371954905720602493000) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 7181262891) (lf 138000118644778) (lf 7181262891) (lf 7181262891))) (node (node (lf 29138736029701) (lf 1026926274868150283) (lf 29138736029701) (lf 29138736029701)) (node (lf 12282405043) (lf 8412616116499787612212) (lf 12282405043) (lf 12282405043)) (node (lf 16040714439) (lf 8412697199984778100822) (lf 16040714439) (lf 16040714439)) (node (lf 16712130775) (lf 5460866824533992112136) (lf 16712130775) (lf 16712130775))) (node (node (lf 14832328853) (lf 7527082313574408159256) (lf 14832328853) (lf 14832328853)) (node (lf 1414164371814629402) (lf 963870382929657910) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 5704851481) (lf 1130511267736879112) (lf 5704851481) (lf 5704851481)) (node (lf 3383707) (lf 7453277316283856453644) (lf 3383707) (lf 3383707))) (node (node (lf 125906229436579) (lf 8265105198911463276568) (lf 125906229436579) (lf 125906229436579)) (node (lf 9445602264933327044768) (lf 9150485886046581620800) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6510338081) (lf 1130494776672829472) (lf 6510338081) (lf 6510338081)) (node (lf 3211583) (lf 7453367401470543560740) (lf 3211583) (lf 3211583))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 8191246172719034187814) (lf 77978150488493595035746308)) (node (lf 12282355879) (lf 1116976278525526040) (lf 12282355879) (lf 12282355879)) (node (lf 55530505183301) (lf 9150548936441364922432) (lf 55530505183301) (lf 55530505183301)) (node (lf 15504007331) (lf 1103475378200330276) (lf 15504007331) (lf 15504007331))) (node (node (lf 385041) (lf 810742494416699403) (lf 385041) (lf 385041)) (node (lf 7449468971) (lf 954857686116761644) (lf 7449468971) (lf 7449468971)) (node (lf 1663051) (lf 8412679180088710447180) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 134703731900490) (lf 17114718383) (lf 17114718383))) (node (node (lf 7822230218758660702340) (lf 1144030862041055243) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857884217955877012) (lf 9150548929844295155764) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107603027) (lf 1026940568922259546) (lf 6107603027) (lf 6107603027)) (node (lf 2056413) (lf 7453340364479616499720) (lf 2056413) (lf 2056413))) (node (node (lf 6375596059) (lf 7379535382582227583000) (lf 6375596059) (lf 6375596059)) (node (lf 1548469) (lf 7822320309438543102010) (lf 1548469) (lf 1548469)) (node (lf 9224371956933029675162) (lf 1130496974353940492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227925) (lf 7453376399873705295892) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483200005) (lf 3277151) (lf 101166881767472) (lf 2483200005)) (node (lf 101166882275492) (lf 8043600165833586163756) (lf 101166882275492) (lf 101166882275492)) (node (lf 125907571875973) (lf 8412634141893413404744) (lf 125907571875973) (lf 125907571875973)) (node (lf 65427989127207) (lf 1103478676869480486) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 3288473613) (lf 1026919677798285323) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622125) (lf 9150593961442522431532) (lf 35737416622125) (lf 35737416622125)) (node (lf 119860593524939) (lf 1035940071595622476) (lf 119860593524939) (lf 119860593524939)) (node (lf 2007219) (lf 134702925938750) (lf 2007219) (lf 2007219))) (node (node (lf 10268876937) (lf 1144037459110920203) (lf 10268876937) (lf 10268876937)) (node (lf 12819292327) (lf 9150422830154240180278) (lf 12819292327) (lf 12819292327)) (node (lf 1531270608053633044) (lf 1035953265735155812) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 140204310257855) (lf 6124985642184786214924) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 106113677861009) (lf 8486367048604578218008) (lf 106113677861009) (lf 106113677861009)) (node (lf 140200686117039) (lf 8265096210403906191418) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690034767) (lf 1130500273425743892) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227943) (lf 7453340374375221149722) (lf 3227943) (lf 3227943)))) (node (node (node (lf 581639) (lf 3482023) (lf 111063023288394) (lf 581639)) (node (lf 102815948431523) (lf 7379562415175108132908) (lf 102815948431523) (lf 102815948431523)) (node (lf 98531217785703672605851654) (lf 8486466154184659615816) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720617126) (lf 1130500274902138922) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1220755) (lf 963872580610506763) (lf 1220755) (lf 1220755)) (node (lf 12953460909) (lf 837768493851426868) (lf 12953460909) (lf 12953460909)) (node (lf 7449731147) (lf 8486511196778003169364) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 138001997692998) (lf 2023543) (lf 2023543))) (node (node (lf 85232590957989897410068490) (lf 7527046284777389129752) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416622745) (lf 7822338321638029361206) (lf 12416622745) (lf 12416622745)) (node (lf 8120885333) (lf 1130493675550572552) (lf 8120885333) (lf 8120885333)) (node (lf 17248821441) (lf 7453178237092054122508) (lf 17248821441) (lf 17248821441))) (node (node (lf 15235080355) (lf 8412634115505134338072) (lf 15235080355) (lf 15235080355)) (node (lf 106115691421857) (lf 1026922976736215098) (lf 106115691421857) (lf 106115691421857)) (node (lf 123710025162959) (lf 1130500273828397082) (lf 123710025162959) (lf 123710025162959)) (node (lf 3424565) (lf 7453376406470775062560) (lf 3424565) (lf 3424565)))) (node (node (node (lf 352267) (lf 3359103) (lf 999907975907491910) (lf 352267)) (node (lf 97318390292621) (lf 900814490588217388) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646665) (lf 9371972920119112007752) (lf 1646665) (lf 1646665)) (node (lf 876621) (lf 1103486374122078256) (lf 876621) (lf 876621))) (node (node (lf 10182981044251920580612) (lf 954873077803057159) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12550856883) (lf 9371846808334429126708) (lf 12550856883) (lf 12550856883)) (node (lf 1695949) (lf 8412724221582542372950) (lf 1695949) (lf 1695949)) (node (lf 17114783927) (lf 7453205256490795139080) (lf 17114783927) (lf 17114783927))) (node (node (lf 12684894357) (lf 8412526029114077249560) (lf 12684894357) (lf 12684894357)) (node (lf 105016045559963) (lf 9150593966940080570422) (lf 105016045559963) (lf 105016045559963)) (node (lf 8120967193) (lf 1130514566271811592) (lf 8120967193) (lf 8120967193)) (node (lf 3260681) (lf 7453367388276404027404) (lf 3260681) (lf 3260681))) (node (node (lf 12148056197) (lf 9150548914451132366872) (lf 12148056197) (lf 12148056197)) (node (lf 5033730115) (lf 8043699256020504772672) (lf 5033730115) (lf 5033730115)) (node (lf 17248821471) (lf 134702523744288) (lf 17248821471) (lf 17248821471)) (node (lf 3326271) (lf 828755801064947750) (lf 3326271) (lf 3326271))))) (node (node (node (node (lf 1335443) (lf 3293515) (lf 7453277332776530870314) (lf 1335443)) (node (lf 1035927981531652258) (lf 7379508371979579588652) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681079912863791333380) (lf 8412724209487914467392) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 134702523777060) (lf 7047258181) (lf 7047258181))) (node (node (lf 647179) (lf 963864884028997643) (lf 647179) (lf 647179)) (node (lf 11879702699) (lf 8412679162496524402732) (lf 11879702699) (lf 11879702699)) (node (lf 58829979623499) (lf 981896876067078220) (lf 58829979623499) (lf 58829979623499)) (node (lf 17248936113) (lf 16443179112) (lf 17248936113) (lf 17248936113))) (node (node (lf 14429905043) (lf 1117010363385823243) (lf 14429905043) (lf 14429905043)) (node (lf 65425170161703) (lf 9150593965840568942644) (lf 65425170161703) (lf 65425170161703)) (node (lf 14430150867) (lf 9371981937213971415130) (lf 14430150867) (lf 14430150867)) (node (lf 2105533) (lf 7453367386077380771848) (lf 2105533) (lf 2105533))) (node (node (lf 53330676293657) (lf 8043618169236979400728) (lf 53330676293657) (lf 53330676293657)) (node (lf 69823350956091) (lf 8486403096093294919738) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305051) (lf 1103489670241091596) (lf 15101305051) (lf 15101305051)) (node (lf 3244315) (lf 7453205266386399789082) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000343173) (lf 3391845) (lf 882802290967740464) (lf 10000343173)) (node (lf 101166882259080) (lf 9371765739143089799212) (lf 101166882259080) (lf 101166882259080)) (node (lf 125908377182341) (lf 9371864833728054919240) (lf 125908377182341) (lf 125908377182341)) (node (lf 108203214755541699262988326) (lf 1103486373450989606) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 9731940489) (lf 837769590141796363) (lf 9731940489) (lf 9731940489)) (node (lf 1369121227842879504) (lf 9150611975841031946284) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 42336231399437) (lf 9372062994310682837068) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023603) (lf 1130512371275055172) (lf 2023603) (lf 2023603))) (node (node (lf 12416393353) (lf 1117018059967332363) (lf 12416393353) (lf 12416393353)) (node (lf 106115288719541) (lf 8265006136212335362102) (lf 106115288719541) (lf 106115288719541)) (node (lf 1098995421161226388) (lf 1144039658134257764) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9445881521099733975230) (lf 7010429357724455305228) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1335331) (lf 7822320290746845429784) (lf 1335331) (lf 1335331)) (node (lf 140200551833775) (lf 9371900854828492554298) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364451415) (lf 1103490770289606676) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162411) (lf 909811794104107034) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9740205138888510980100) (lf 3473779) (lf 7453367415764194721854) (lf 9740205138888510980100)) (node (lf 102266125508770) (lf 8043645201829859950636) (lf 102266125508770) (lf 102266125508770)) (node (lf 118210990497987) (lf 8265123239698251857992) (lf 118210990497987) (lf 118210990497987)) (node (lf 66527500755017) (lf 1103489672254357546) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1269907) (lf 102261695397895) (lf 1269907) (lf 1269907)) (node (lf 1450129) (lf 8043645206227906461748) (lf 1450129) (lf 1450129)) (node (lf 1695947) (lf 8486529211176512684116) (lf 1695947) (lf 1695947)) (node (lf 8121147447) (lf 1130525565817438282) (lf 8121147447) (lf 8121147447))) (node (node (lf 120409073868947) (lf 8264916047727113371672) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711688377) (lf 9150503894947532996662) (lf 16711688377) (lf 16711688377)) (node (lf 6510272537) (lf 1130496974085505032) (lf 6510272537) (lf 6510272537)) (node (lf 3227907) (lf 7453223273088327909388) (lf 3227907) (lf 3227907))) (node (node (lf 1351717) (lf 7896161310237346398232) (lf 1351717) (lf 1351717)) (node (lf 141300197744801) (lf 1116994970223198266) (lf 141300197744801) (lf 141300197744801)) (node (lf 140202699612367) (lf 1130511268944838682) (lf 140202699612367) (lf 140202699612367)) (node (lf 3408183) (lf 8781559994178788212768) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9887797105876965343236) (lf 3506559) (lf 1071978764487688286) (lf 9887797105876965343236)) (node (lf 846773498580123812) (lf 7896125292435443646508) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 7047028807) (lf 1117002666804592712) (lf 7047028807) (lf 7047028807)) (node (lf 630829) (lf 1103490772168654896) (lf 630829) (lf 630829))) (node (node (lf 12147925139) (lf 1026932871938015243) (lf 12147925139) (lf 12147925139)) (node (lf 12550824083) (lf 8265060178308352278580) (lf 12550824083) (lf 12550824083)) (node (lf 15101173961) (lf 9371954913417183887446) (lf 15101173961) (lf 15101173961)) (node (lf 2039929) (lf 7453232278088559411208) (lf 2039929) (lf 2039929))) (node (node (lf 12684796045) (lf 9371756720948718764056) (lf 12684796045) (lf 12684796045)) (node (lf 9224227824150620029098) (lf 1144014369366818870) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794139) (lf 137997836943368) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 909804097522712588) (lf 3195149) (lf 3195149))) (node (node (lf 125906229502117) (lf 9371927857734559154200) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624713411) (lf 918839884214009920) (lf 13624713411) (lf 13624713411)) (node (lf 17248821409) (lf 1103489671583268896) (lf 17248821409) (lf 17248821409)) (node (lf 3440961) (lf 8781442903887011250214) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 999900283486847014) (lf 286725)) (node (lf 10846928735012479320070) (lf 9371954879332323426328) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15235342531) (lf 8412670166292385923136) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 1103503965234642976) (lf 7181492323) (lf 7181492323))) (node (node (lf 112711552868493) (lf 918817891967762443) (lf 112711552868493) (lf 112711552868493)) (node (lf 1433647) (lf 918828889097732140) (lf 1433647) (lf 1433647)) (node (lf 57729259970569) (lf 8265096220299510841420) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503516619794991923246) (lf 134701986414640) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14295441557) (lf 1144026463994478603) (lf 14295441557) (lf 14295441557)) (node (lf 169328347856916) (lf 8265096207105371308084) (lf 169328347856916) (lf 169328347856916)) (node (lf 1679505) (lf 1035945569153761366) (lf 1679505) (lf 1679505)) (node (lf 1153058410315284664) (lf 792708308187611144) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 990895282853200012) (lf 7822239225953552613400) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 12685107381) (lf 8043645209526441345082) (lf 12685107381) (lf 12685107381)) (node (lf 1558295504352788506) (lf 1103466580496564236) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211535) (lf 7453223277486374420500) (lf 3211535) (lf 3211535)))) (node (node (node (lf 872488965) (lf 3277145) (lf 882798992432857130) (lf 872488965)) (node (lf 11879637129) (lf 810742498040643628) (lf 11879637129) (lf 11879637129)) (node (lf 117111747289283) (lf 1035933474525855808) (lf 117111747289283) (lf 117111747289283)) (node (lf 134155788370116) (lf 1130512369127571492) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1433745) (lf 94565113888779) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 8486484153190006341676) (lf 12819226795) (lf 12819226795)) (node (lf 99740291233317385855918090) (lf 1008918473831350348) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811059) (lf 1130511271360757822) (lf 811059) (lf 811059))) (node (node (lf 14362787986) (lf 119853881704459) (lf 14362787986) (lf 14362787986)) (node (lf 105015777091751) (lf 7379535399074901999670) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430134467) (lf 1026943867457142880) (lf 14430134467) (lf 14430134467)) (node (lf 2089087) (lf 909801898499457032) (lf 2089087) (lf 2089087))) (node (node (lf 87046201075363972919787536) (lf 9371783742546483036184) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 96111964126363120197550110) (lf 8043699252721969889338) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305037) (lf 134699570495500) (lf 15101305037) (lf 15101305037)) (node (lf 3244321) (lf 7453250302382673575962) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221601413) (lf 3391851) (lf 909831590682116158) (lf 13221601413)) (node (lf 58827831894059) (lf 8043618180232095678508) (lf 58827831894059) (lf 58827831894059)) (node (lf 8412670172895966150788) (lf 8486457146985404858440) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726941351) (lf 1103492970520854566) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 11879456905) (lf 1116992771199516683) (lf 11879456905) (lf 11879456905)) (node (lf 106114751783085) (lf 1144008871808679980) (lf 106114751783085) (lf 106114751783085)) (node (lf 14832738501) (lf 9150548947436481200212) (lf 14832738501) (lf 14832738501)) (node (lf 1859763) (lf 134703328591940) (lf 1859763) (lf 1859763))) (node (node (lf 1269787) (lf 136347495776267) (lf 1269787) (lf 1269787)) (node (lf 136902151184567) (lf 7822320307239519846454) (lf 136902151184567) (lf 136902151184567)) (node (lf 14967038163) (lf 1103458883646619656) (lf 14967038163) (lf 14967038163)) (node (lf 17249067233) (lf 666609717644263436) (lf 17249067233) (lf 17249067233))) (node (node (lf 6644097059) (lf 900803495471939608) (lf 6644097059) (lf 6644097059)) (node (lf 1144019321196298414) (lf 8486484160886587736122) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 105785658228184424664186910) (lf 137998642249748) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 3178801) (lf 7453250305681208459296) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13490004101) (lf 3424633) (lf 909831585313407038) (lf 13490004101)) (node (lf 3288703019) (lf 9150449846254446313516) (lf 3288703019) (lf 3288703019)) (node (lf 127008023044291) (lf 8486511190180933402696) (lf 127008023044291) (lf 127008023044291)) (node (lf 1621361843598295112) (lf 1130514568553513002) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 1220629) (lf 963875879145439243) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 7822320306140008218676) (lf 3959873587) (lf 3959873587)) (node (lf 14966972619) (lf 1117009263874359380) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 1130534363252768862) (lf 7986667575) (lf 7986667575))) (node (node (lf 14832378011) (lf 9371720692151699734552) (lf 14832378011) (lf 14832378011)) (node (lf 34638576050203) (lf 9150539923744552026166) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120967253) (lf 1103486371437723656) (lf 8120967253) (lf 8120967253)) (node (lf 3350935) (lf 7453250294686092181516) (lf 3350935) (lf 3350935))) (node (node (lf 15369281699) (lf 9150539907251877609496) (lf 15369281699) (lf 15369281699)) (node (lf 9445602264933595545776) (lf 8265042170506912530496) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1144037465621446862) (lf 137999044902938) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3440955) (lf 909828290805055524) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 8191210143922015158310) (lf 286739)) (node (lf 11745419427) (lf 9371972893730832941080) (lf 11745419427) (lf 11745419427)) (node (lf 1613893) (lf 8265105220901695832128) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 1103512761327796256) (lf 15369789635) (lf 15369789635))) (node (node (lf 918828891648401540) (lf 83569997447179) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449485359) (lf 8265096202707324796972) (lf 7449485359) (lf 7449485359)) (node (lf 13490512009) (lf 9150539935839179931724) (lf 13490512009) (lf 13490512009)) (node (lf 16040911055) (lf 138001461477438) (lf 16040911055) (lf 16040911055))) (node (node (lf 14295408773) (lf 1035944469373550603) (lf 14295408773) (lf 14295408773)) (node (lf 9002857885867424759972) (lf 8265105214304626065460) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1843345) (lf 8412724223781565628506) (lf 1843345) (lf 1843345)) (node (lf 2056411) (lf 1071957875511640072) (lf 2056411) (lf 2056411))) (node (node (lf 4228128799) (lf 819738702179123224) (lf 4228128799) (lf 4228128799)) (node (lf 12953559213) (lf 9150449853951027707962) (lf 12953559213) (lf 12953559213)) (node (lf 122610245001371) (lf 1130493675819008012) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326223) (lf 7453277320681902964756) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409392645) (lf 3539291) (lf 909820590197129258) (lf 1409392645)) (node (lf 12416491657) (lf 7527091331768779194412) (lf 12416491657) (lf 12416491657)) (node (lf 125907840344261) (lf 9372062987713613070400) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 134701181108260) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 837768490630152203) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 8412724198492798189612) (lf 16040583343) (lf 16040583343)) (node (lf 120410282221763) (lf 1026932872340865100) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056437) (lf 1130514569895690302) (lf 2056437) (lf 2056437))) (node (node (lf 1677893641) (lf 1035951066443415563) (lf 1677893641) (lf 1677893641)) (node (lf 16577405111) (lf 8264979114614571089974) (lf 16577405111) (lf 16577405111)) (node (lf 1744981) (lf 1117015860944126048) (lf 1744981) (lf 1744981)) (node (lf 1720444884563509310) (lf 5682263784414951669772) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12953329809) (lf 8043645190834743672856) (lf 12953329809) (lf 12953329809)) (node (lf 140200686117051) (lf 9371864826031473524794) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810637) (lf 1103472078591655956) (lf 1810637) (lf 1810637)) (node (lf 3227941) (lf 909828290133966874) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 108864000032838) (lf 7231862348606289805445)) (node (lf 90068884532267570048622602) (lf 837764095804915756) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 56630151028807) (lf 8043744296414825070664) (lf 56630151028807) (lf 56630151028807)) (node (lf 1108016365720846502) (lf 1103512761730449446) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1450129) (lf 900822184887795723) (lf 1450129) (lf 1450129)) (node (lf 12953460909) (lf 7084387492795500675124) (lf 12953460909) (lf 12953460909)) (node (lf 1695823) (lf 981901274113589332) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 1130514570432561222) (lf 2007269) (lf 2007269))) (node (node (lf 10404224882845061103626) (lf 6862963498122637312024) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12953526453) (lf 900819988146356278) (lf 12953526453) (lf 12953526453)) (node (lf 1108007568553951430) (lf 1103469878763061256) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17249018049) (lf 828747003226963980) (lf 17249018049) (lf 17249018049))) (node (node (lf 15235063971) (lf 7896125281440327368728) (lf 15235063971) (lf 15235063971)) (node (lf 175926223028256) (lf 8412724206189379584058) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025195735) (lf 1130494776270176282) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309873) (lf 7453340377673756033056) (lf 3309873) (lf 3309873)))) (node (node (node (lf 900803498022609028) (lf 3187075) (lf 999906876395864132) (lf 900803498022609028)) (node (lf 3288703013) (lf 8265042159511796252716) (lf 3288703013) (lf 3288703013)) (node (lf 1035945575462789314) (lf 8486529204579442917448) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 61030076604459) (lf 1130534359763107882) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 46732801155093) (lf 1035933474257109003) (lf 46732801155093) (lf 46732801155093)) (node (lf 12550840499) (lf 8486403092794760036404) (lf 12550840499) (lf 12550840499)) (node (lf 16040845519) (lf 8486484176279750525014) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 7453115184498247565320) (lf 16712130743) (lf 16712130743))) (node (node (lf 12684845197) (lf 7822230218754297856024) (lf 12684845197) (lf 12684845197)) (node (lf 1414164371814563866) (lf 9371927874227233570870) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 8120868889) (lf 1103490769484300296) (lf 8120868889) (lf 8120868889)) (node (lf 3178761) (lf 909828289194442764) (lf 3178761) (lf 3178761))) (node (node (lf 12148121765) (lf 8412679151501408124952) (lf 12148121765) (lf 12148121765)) (node (lf 9445602263833815416992) (lf 9371846814931498893376) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 193520556818464) (lf 1130496975696117792) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244351) (lf 7453376408669798318116) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 8781559997477323096102) (lf 1204357)) (node (lf 15503581351) (lf 1143997876692402200) (lf 15503581351) (lf 15503581351)) (node (lf 55531042054213) (lf 8412697187890150195264) (lf 55531042054213) (lf 55531042054213)) (node (lf 1035953273856082082) (lf 1130496975964553252) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 647185) (lf 819749693805658123) (lf 647185) (lf 647185)) (node (lf 4228243495) (lf 9150539918246993887276) (lf 4228243495) (lf 4228243495)) (node (lf 50033081294923) (lf 963882477557563468) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203773452463) (lf 138002266783818) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 12282175635) (lf 1026938369496236043) (lf 12282175635) (lf 12282175635)) (node (lf 9002857885867424645268) (lf 8412697181293080428596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5704933443) (lf 9150612001129799385178) (lf 5704933443) (lf 5704933443)) (node (lf 2056381) (lf 8191210127429340741640) (lf 2056381) (lf 2056381))) (node (node (lf 6375858207) (lf 7527109335172172431384) (lf 6375858207) (lf 6375858207)) (node (lf 1548461) (lf 7896107285733515526202) (lf 1548461) (lf 1548461)) (node (lf 9224371956933029609626) (lf 1103478675124649996) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326229) (lf 8191264177221939052564) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 7453340386469849055280) (lf 4630683653)) (node (lf 96768164659336) (lf 8412535047308448284716) (lf 96768164659336) (lf 96768164659336)) (node (lf 125908377247941) (lf 8486421118188385828936) (lf 125908377247941) (lf 125908377247941)) (node (lf 57731273252903) (lf 1130500274633703462) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2214731785) (lf 1035926877187244043) (lf 2214731785) (lf 2214731785)) (node (lf 35737416605713) (lf 9371954890327439704108) (lf 35737416605713) (lf 35737416605713)) (node (lf 119860459299010) (lf 9150621000632472748108) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056439) (lf 138001460822078) (lf 2056439) (lf 2056439))) (node (node (lf 12416393365) (lf 1035953265466703883) (lf 12416393365) (lf 12416393365)) (node (lf 16577454263) (lf 7379562420672666271798) (lf 16577454263) (lf 16577454263)) (node (lf 117112149942421) (lf 9150621013826612281444) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773386943) (lf 6272559594774731063308) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 123708011454617) (lf 9150449835259330035736) (lf 123708011454617) (lf 123708011454617)) (node (lf 105015911309487) (lf 8412670162993851039802) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825498701915) (lf 134702523645972) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260711) (lf 8781505947684724785178) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122313) (lf 3359091) (lf 1071967774337515594) (lf 1122313)) (node (lf 837765199746654370) (lf 7527136367765052981292) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 98531217821732469624815622) (lf 963880278534307912) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870067985174806694) (lf 138001058709546) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 10403094675) (lf 981886979388424203) (lf 10403094675) (lf 10403094675)) (node (lf 11879686289) (lf 7379562419573154644020) (lf 11879686289) (lf 11879686289)) (node (lf 6375989319) (lf 1008922871877861460) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 1103512763877933126) (lf 8523817079) (lf 8523817079))) (node (node (lf 12550627475) (lf 7822194189957278826520) (lf 12550627475) (lf 12550627475)) (node (lf 16711622837) (lf 8265060179407863906358) (lf 16711622837) (lf 16711622837)) (node (lf 5839167513) (lf 1103473177297993736) (lf 5839167513) (lf 5839167513)) (node (lf 3162371) (lf 8191048000041778364428) (lf 3162371) (lf 3162371))) (node (node (lf 12013887651) (lf 8486421091800106762264) (lf 12013887651) (lf 12013887651)) (node (lf 106115691389105) (lf 9150611983537613340730) (lf 106115691389105) (lf 106115691389105)) (node (lf 140202833862871) (lf 138001058578458) (lf 140202833862871) (lf 140202833862871)) (node (lf 3506485) (lf 891800694129475616) (lf 3506485) (lf 3506485)))) (node (node (node (lf 614411) (lf 3383707) (lf 8781650087062056714310) (lf 614411)) (node (lf 103915460059301) (lf 9150485875051465343020) (lf 103915460059301) (lf 103915460059301)) (node (lf 4899528773) (lf 1035937872572366920) (lf 4899528773) (lf 4899528773)) (node (lf 876589) (lf 1130507971886301232) (lf 876589) (lf 876589))) (node (node (lf 10268876947) (lf 1035937872303685643) (lf 10268876947) (lf 10268876947)) (node (lf 12282388643) (lf 7822338320538517733428) (lf 12282388643) (lf 12282388643)) (node (lf 15101190345) (lf 8486511197877514797142) (lf 15101190345) (lf 15101190345)) (node (lf 16577781975) (lf 720650714149552136) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832378005) (lf 8486313005409049673752) (lf 14832378005) (lf 14832378005)) (node (lf 105015911276715) (lf 1026920777712959542) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120770585) (lf 1103503963624030216) (lf 8120770585) (lf 8120770585)) (node (lf 3293449) (lf 7453376395475658784780) (lf 3293449) (lf 3293449))) (node (node (lf 15369412773) (lf 9371909843336049639448) (lf 15369412773) (lf 15369412773)) (node (lf 5033746499) (lf 8265060184905422045248) (lf 5033746499) (lf 5033746499)) (node (lf 15101321377) (lf 138001058627616) (lf 15101321377) (lf 15101321377)) (node (lf 3350935) (lf 7453250308979743342630) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597587) (lf 3424597) (lf 909828291207708714) (lf 1597587)) (node (lf 11879637157) (lf 7527082324569524437036) (lf 11879637157) (lf 11879637157)) (node (lf 97926681115941660810297348) (lf 1008911876761583680) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 138001058660388) (lf 7047258149) (lf 7047258149))) (node (node (lf 385055) (lf 981879282806915079) (lf 385055) (lf 385055)) (node (lf 11879702695) (lf 8486466138791496826924) (lf 11879702695) (lf 11879702695)) (node (lf 58829979639883) (lf 9150566957436944203852) (lf 58829979639883) (lf 58829979639883)) (node (lf 1958065) (lf 16845832296) (lf 1958065) (lf 1958065))) (node (node (lf 12215058578) (lf 1144031961552699403) (lf 12215058578) (lf 12215058578)) (node (lf 11437512784544503578662) (lf 1026919678201331764) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14698586323) (lf 1117012562409242714) (lf 14698586323) (lf 14698586323)) (node (lf 2007261) (lf 882780300735184904) (lf 2007261) (lf 2007261))) (node (node (lf 53330676293649) (lf 8264979098121896673304) (lf 53330676293649) (lf 53330676293649)) (node (lf 69823350956087) (lf 900822187169611834) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853205) (lf 1103490769752735756) (lf 14832853205) (lf 14832853205)) (node (lf 3277083) (lf 7453223280784909303834) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074084997) (lf 3457383) (lf 7453376415266868084784) (lf 11074084997)) (node (lf 1400875) (lf 7084387488397454164012) (lf 1400875) (lf 1400875)) (node (lf 8412670172896167502018) (lf 7896161336625625464904) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 131407143526599) (lf 1130507971215212582) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10805715085) (lf 864791188308672523) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132681342992) (lf 9371972904725949218860) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5167947789) (lf 8043744303011894837332) (lf 5167947789) (lf 5167947789)) (node (lf 2056419) (lf 1103492972534120516) (lf 2056419) (lf 2056419))) (node (node (lf 88520954912905) (lf 1144039658134208523) (lf 88520954912905) (lf 88520954912905)) (node (lf 12416639157) (lf 8486367065097252634678) (lf 12416639157) (lf 12416639157)) (node (lf 9003002017000365523092) (lf 9372063007504822370404) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9445881521099197104318) (lf 7231790286609372577804) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 2617548835) (lf 7896107267041817853976) (lf 2617548835) (lf 2617548835)) (node (lf 864796144299327662) (lf 8265105217603160948794) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 69825364451407) (lf 1103492969312894996) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195179) (lf 8781650062872800903194) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9740205143286557491204) (lf 3539315) (lf 882809987549134910) (lf 9740205143286557491204)) (node (lf 102266259726498) (lf 8265006130714777223212) (lf 102266259726498) (lf 102266259726498)) (node (lf 127007083520195) (lf 8412697192288196706376) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500738633) (lf 1130511270018580522) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1466515) (lf 102261695397899) (lf 1466515) (lf 1466515)) (node (lf 12953460881) (lf 8265006135112823734324) (lf 12953460881) (lf 12953460881)) (node (lf 1695943) (lf 1026937270387376212) (lf 1695943) (lf 1695943)) (node (lf 8523800679) (lf 138002266128458) (lf 8523800679) (lf 8523800679))) (node (node (lf 119859250946194) (lf 8412490000317058220056) (lf 119859250946194) (lf 119859250946194)) (node (lf 136902151184537) (lf 7896161326730020814902) (lf 136902151184537) (lf 136902151184537)) (node (lf 8120885321) (lf 1103478674856214536) (lf 8120885321) (lf 8120885321)) (node (lf 3252619) (lf 828753600296828940) (lf 3252619) (lf 3252619))) (node (node (lf 55528894341157) (lf 8265096191712208519192) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115557171361) (lf 1144016568390074426) (lf 106115557171361) (lf 106115557171361)) (node (lf 140202699579599) (lf 1130512368456482842) (lf 140202699579599) (lf 140202699579599)) (node (lf 3424567) (lf 828753601907441700) (lf 3424567) (lf 3424567)))) (node (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 792728653582860428) (lf 8043699245025388494892) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 4899528713) (lf 1144024264971468872) (lf 4899528713) (lf 4899528713)) (node (lf 1957999) (lf 1130512369932877872) (lf 1957999) (lf 1957999))) (node (node (lf 14295408787) (lf 1035940071326973963) (lf 14295408787) (lf 14295408787)) (node (lf 6863008549520194945170) (lf 8412634130898297126964) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1679561) (lf 8486529212276024311894) (lf 1679561) (lf 1679561)) (node (lf 8121147497) (lf 747672311913824264) (lf 8121147497) (lf 8121147497))) (node (node (lf 14832279693) (lf 6863008534118911098904) (lf 14832279693) (lf 14832279693)) (node (lf 9224227824150620029082) (lf 9372062982216054931510) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909840411) (lf 1103512759717183496) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244301) (lf 8781559983183671934988) (lf 3244301) (lf 3244301))) (node (node (lf 125905692565637) (lf 8412724187497681911832) (lf 125905692565637) (lf 125905692565637)) (node (lf 14161584323) (lf 9150503900445091135552) (lf 14161584323) (lf 14161584323)) (node (lf 1153045214564941984) (lf 1130511269347491872) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3522881) (lf 855785095410728998) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p40565 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d8475182ab22f209f48ccc1d104bd465e2458442a2f720343d1515f8e221c341eb832707813a8e3b08e311ca206fc0298dc904c21c5c388870d1d46024c04f915f1c22462c745827d054e0f1c1e1917786320f248cf50dfa1be0ae2751cdc91d463a2c15087110e1a0b3c1e14ea38ec238c472881bf1b92098438b8711056609f4153825f003a452c6f4807322f645a405d8e1122ee3a8a8bdc2a7232e133c05651698516014c388870d014a456c3c483c90ebe0f043da8319040d45268b487b08ec345243b08e110e221c348bd83c08ec31d848d08d808ec346646e482791cde09ec74582890e221c348a483c107921d828d0c22f1d45467e15c90df040d467643787b0a2f30a84388870d22f20f0a8cdc8710f3546666e4919905421c4438683c31b9245e48ccc7170e220a0414282a72325465e6e487170e221c3405383c305a6030c1409195850a464e0e5825e901b21bc4065191814a463e3cd918d90e21e1a8c5c7110e1a0a841ed83c29b93372475151898f46068a8bad1750f19454638b87130e221c348a85187834202948ac87a2a2ef1c4438683d9078537266e491578e221c3419483c69b93455c8b68e6f0e221c3414382a11d16098c718832907820f241ec8e110ec208bc6c047618ec204a40958dc922df035408f47618176457c0d087a90ec21f34160516990de1dba8b1c8710f25455e388870d22c60f248b68e6f0e1e1c448b78a471552091c44f916900ea1c3436086b722ee029c05582a107623a2c8ab8e11215a3b9c8aa915b016a02e46d48d81007604e48c2c12500de460e247854ea2ff0b6c1f7517b87b23a8a8b7d16d22de39ba8bcc3d71d4545be8b783c922d21c3c386807522f63b9c8bf80ab050e0aac1508e511d16014c8bc517f87921c4438683c706320ca419a8e5100a6070c14882070f621d643e391831d1645fc15c518385b2460627080aca2f701d48b783c922d21c44386915522f60f1c18c83351ca2014c0e18291040e1ed43af8789014a02bc8b080ad1bd213742bf8ee0a2ff02bc38b87131d160fbc05a80b91b52360401d813900de02b4278808ea2f7455438780ab050e0aac15091611ca23a2c6f4805322b615fc05a917b1dc145f626184b4a2f712d42618da8a2f3455c8568e10a2ef1c4438683c7068a3a8a8bac20722e71d943dc484790e6211a8b8c7b9014a1d943c6516f8e221c348b1516d8e2245ae153825aa2d3457c7088ea322cf1c44386832907b20f028afc7110e1e06348af51658386081a8b1d14907814586388870f22b9457e6f4915d81ba057a8adc2b9014a1f1c8acc86f0f09455e387870d01760ae43e387cd0eb21d843c287a9014a455477385e50bd606928aac70f09ae134c76c90e51dc1454e388870d014e0f1a8a8c0a7018e0fbc1e1514f8d7e1adc10c864ea29b25642af8952a2971c44387815ea1171b5c845514986523a8a8a3c7110e1a0abc1e151458e261c341d882db0d46450e2718698a2831d14346873a8fc31b4421685ab0a711dae3b587e0a22b44543f1513f83a6075436550f5872216bc87a513d8dd2441a89dc6d70e5d440688087e2a2730c1c89bc8650fa721cc3e951338da644ca89ac50d01591da643387690ffa0f32899c2ed062144c63a5912f8dde43fa1a3c6ef0d9a1d3c1a38706a25b1b343a58704a2571b343a58702a253073401147f98eda1fe2893c6e30e5d0d661c5810506b144960ce83cea2471db43fc83cea2430f3c190911f8ff21f6e43b87daa23b1b341b0870686b31b3417783590621446e0838184a2331b4428e85ad020e14ea3eac7d5079e1da43fe511790ea445643b87d0a22716b439251118ace2a42887c2e3060d4436557910b8ab62a72884c6ed220f1d3c366835d0e0d216e42d86aa903f21a440f51058e1a1ba439d5103905a20ec3f4510190ee218a87fc6cd0e0543f63b487df064143ee355882b10d2216a87cc8690fa90b7e16f82cd015943de2d780850362061a87ac1af010a061a84bc6bf0d62425a879c3910e49095e1538256a1e30a9412c50ef8d9e189a876c6e3073e0c7a875c017003e1102874c37f21b6072c873c2a704b109de0e5827704ad42e620190b8a1cb139420184b8a1c71b4c1a7838d061d1c2e3a6870a8003001c000828b0412438615e90df8f62437643787c687031c441c48380a1b71c441c050d989d6152c2f050d78e1a1d2486ac38f0e49434e23686f708d54346062813f00dd433e1c382ef061d07360e681cf0d954336272846aa197139c25c50c98dd21bb42f150c789de02b2862c4e10bc1430e3a7870a8e131bac38445ef8b6e17ba860c57d0e1a42b485a483190de20c285fc6cd0e1542f636686e90e0d42ee386871117bd42e627284b0a16f17f42fd87248beb17d42f88724a16b35d42bf8d78a1671b4c0fb862c8be717cc39250a387fa428a858c4df091642be1fd846ca15b17dc855c4e10bc942a626f848f08d9429e06490a5892201ba851c4c109ba12c2850c4df091e11aa84fc20103da008a84ec6c10d66426e2d783970e49426636086b3212f0e4484ac5af0e49424e154825aa123074412b483d90e620f2847c5a70e49423627b850b0159422e380872d10c6422643b8874a10f14842918022a10b0b9c1cd836aa1070744152821ca10316cc28c8580a0ff41fc2ad855f17cd41fe5f28571181d) (ReplayFast.packedGroup 6 0x3a46f1849b0029498e92f8dcb228a373c46e8dd51bb2090436186b716820cec1a49263015e02e40dd8d4d211a470a931cb4106320a34870926180a61c448b28207238e374a92fd1451b9e014c46e8dd51bb20a34120870f0e1a1c440c783cb01762e344788c19185a0ae48ad83a50f96133c2df88611bca1ed48e0820b24721a146f4514591ba45848a28dd4a4b70f5c6eb48dd85b6090446e9257a4821c3438883c291bb0b448b08dd911ba1c34563839d05b62992871cac7074a28ea5a0c70d16820e6c1d28c2c96831c345be839d16811fe63fc87e291bb1c441688a4e84831c3438888dd0482490492b424191ba090485d86af0d861afc38891611bb2375c1158dcd0c522f540ef8ad521c60cfc5c69245873e2cca46ed1611bae3754120925b1bb21c4485d82610e1e1c3492280a7015623746e6826304da374c6c4825d055200646f4808f0e52379428185e491bb090492d8dd50e220984110822f1a9a02e470b8dcf1bb23754146871111be237485d925f1ba5491614687110482237c46e90bb04c2096c6e98263248a37346a682210172373c92fc1c324bb09443e087bf10c221c43da87c922ca0e7c160525ba48245848ab8dd68483458412052598e1a495e16d83c2848309046eb52558dc216e439742418482494e920915684830904921524f85ca0c12926ceaf09aa3ae2924c7112499385e0e5825c903b49041e3424184c21c5c38687130e220e64120881d06320e941cd8c2d1c2e374c12e825b003a0a741f3835b023d385e386839904c21b0c388924921c62c9470b924d84ba492e00e914a9c2f1abc35f870d2496385a40ec24104c21c448b08dd3103a06f412e4acd81ae057a40ec2610e1e1c446e9825d04b6006401081cb03a2029c0558287053a0aa425c8dcd1b9e37546f48de304da014c103807709aa36243dc808f106e12ec40e84a507ea13246ee424184824584927924d073a2b346eb9245044208ac6a68dcf1baa014405c9251a2ca1d663ac87b095c7121c016805c959b37346eb86af0d7e18a45718b4116ee077c5664ae3868a0cfc57181df1845493635786bf0e1a2df49288dcd24a60cfc92652538e2e1abc36186bf0e1a0c3c92652519bae1c34130822b068a0d246ea8c2d04ca0f2c6c48dcb017e011404785030375493e8b0839904c21c5c35786bf0e1a1c4c18c83a5073630b49278dd704560d3c1ad8dd507d62c9450b82651b12047c05f804502e600740478dab040603bc313843719d1493e35786c30d7e1c346e690e3249b2c94925c1df0c5234f2924c7170e26491c38b870d0e2608ac1ae835b07d6351450b81b30aea34c2923c2db07cd4916118822f1baa098c6e65243a2c23762566c345069e2b32920c2af247f0a84751523da2ae0fba91dc2e7074a0db243ac87710ea44ea3c9c79310e21dc2916cdd30cde378a8a8c0c522a142d685a8d4ca3d31c3c38690aca28b48b48a282b31d460abc38b870d0e261c441e183ef247608ec11a80c5027200fc8f4523b89c648e635f86b70e1a48de3298698a46b138c056523385120a2c71951cba39638cc731820b0c6e39b2918c4ef0bc945161598ea3055e1c343889147078e08648a2521d89ae134c90e522f81ae452a916d22d055e455a916c2b31d4548ae194811ea42f0b9490b522980a61e2c3db80a50d0a08328c6c0a5231a1efa911c86f0f7947f691191fd1b29489e3878e6721ca398a8b4c2a70e22096c12f8261037a45a2907c70f096a483c25d802700f9489643087b4a4234844715522384da099470b52218f4e487e4308772a3f7014c8fd521d9c924394722521b814a48663c287598eb21f1c1605217860a44541b6521590ee1f8a909c345078d4846130826322da399a3afc7b50ebe2134343520f8e1e439425a84c31b41483605d80b91aa1482e133824ca41344dc380520789fa06ea8ffd1ff0ef948161319203849a48063df91ffa3560af28fec2631b1d434601e90d0a3f700a402c5139a2721c028fcce490c723b3a8fbc8710ef947d618c9164a3e71c3c6e78de30c7243946ef476d8eda21d4397475ba38239a42bf819500ee014c8b0875b014a02bc05c8d5d091e470a3adc07700a61e1c3c4875b0ebe1e6c3da8209001e05428f8c07500a6070c8e291ef849a47b63d991eb90e21efa8f4c48f00dd469e8d387b4a3cf06cc1f751e580a647128e0c4eb2381478e0c680a500fa47863c2886f0ef5470e38b8715238601bc09c81350309470e38b8715007600f40c451a389ba470a3c7c4d509b23b3a3b3c817014a1d9c3c747658f621ee43ac87650ede20548d151df8f1202928eec0a50f0a1e243ac875f0ede20448d1d1a300b9476e05284550f1247664308810a3af09e412d51d58bca153a8e9c7b1238947461f991c508aa473e3dc8837102947368d282bca397014c02a8e44a39308248e3c1bd04bd459e70491671d3547160e18208a3871c3c8be51c18e1e1c348dd51bf868a08d28dec01d04bd46ee2a585e8a37318cc74451b78e1e135426c91b59d02439473f51b3814a1e143ac87c7057946c68728ed0a35f377c8728de2a35b01ec15c877d235721c43e451a989ba02b28d3c8610f1146963b287cea347002422a51a180e601d46e9519f80b2456605291590edd46661e482c0a2f3213c3cf4ea38e261a8a6e4c71123311d8638b87111b92)) (q (ReplayFast.packedGroup 6 0x28fe1328a3ea5fb1c3c97f84b4a56b1c5c388825b04be02b40e592faa3c3114c02d82458a8604a4090414d829a091475982af22ae3a6a122c7170e220d9c73482a904b6097c0e584e325f90536028870f0e1a1c442bf91e1029a4ba415783c707860c6419a83c909c64c1434c90e50d3e18bc7248e8101720a2c95a414da3c215fc0a6814b00e60144387844b09ae4c04271930525923abc0588027096a12e425d83f100fa1dfc3be886110e21d743c38015048a0292982c4e30d7e1adc3868711055e0f1c34c9303866a194a8bad17501494c0638784e325ea399c72d84b5055e4bfe28380aca3c315fc38b871106ce478497382a904b6097c0e592f91d9e137c97ec0ad0d3e4bee0618284a5f31c44154825f00421c3c27484b8a5ef1a648f1c62f22e147861b3857f029601cc028870f0896135c8f180cd09c64bd4733929b096a02c401380ad097601f414391e0a3c7135c225857f00e6014438784e325ea399c6f7929b096a02dc01384bb23c64bbe14692eea5eb138c35f86b70e1a448c1549236a5e74a5c34f8e7ea5e3468c6d252c99d66366c2bf92c8a53739a46ca857f25354bbe34f8e54a5db1ca494a52eb86ce129633784a109494b9694892e4a5d31c3c7558eb321ca15fc75752e7a44e15fc73452e59cb60a5475c52e38e520ea2970c0a50f0a21bc3b7805ca5bf12ec25a52dd8902089474f52db81a2053a96cc0e9245a37a296bc66f09514b561cd81a0a5230a4c94852d3805a11ec02e52d18e2e1c540c3515fa2be3a6a252c24f0cfa129294bc70d252d128614983670022004c0aa84a104a14b3e24091dd80a24772966d0e51db91e3e3c78ed909a23b82965c78501494b268d18eae947f0f2c1b38a3ea58f4a641468e5aa58b02948d9878510de1f1c9458e5b04c638828d7c70f09a6135c8d75219814a0f2c90c52c38e1e134c26b8eaf2583439475552bfa57e0a6414d8e3ea57f394414b8eb8a36346c476e52bd84c20af295dc70f0e1a396c73387290afe34728d3c639234d129e33784a6a5731c34388872906ce19ac5ef52b78cde2f228b8d1710411129e126867d094d4ad63ac820a90e719fc751485990e621643554c1b85a2096a596c70f0e1a1c44596839b073e2f3259dc70f0e1a1c4459d8c1b074a2e1a954c05125514ace1b383a6a563487c3e552af84c24a9a956c3fb08d54aae0288060a55300ac02c52a7804e01ea952c62f0d314a8e73792731c614a8603d8d90a53f01d40388077253b365494dd1a31ccd467e028919ea5330a4c1448e76a52f192434c52958cde3b72949c051005a121c02d521d8e1e4872948c29b1cdd4a3e89187130d4619247318e7f1c023aac149928d81724a2e1e582c0a34f11ec22a515589b645525b7d1a704152cb6387870d0e222dbc1ce8b2c8fe3213c3f852898f1a092c943c8370f8949ce0e592728fe7064c03987f2a50b2184404528383960a02940c29d1c6549fe06a922a902f1fdc40b527d8e2209d412d47f3874e053c3f9927b906e1e828f0d1e1014949e63c380a4a31f0d9c052918f029d49de72a83671ced49d6212909ea4e71c44139825ca4e348840d0526f80a202c403d805b24db487c3bf526b86ce092a934c5b31a55499e15083c2a4cb01d412552618d1e1afc35b9260a4c7452c06b818aa4c3137c326525f873a0f32922c2850506451614e825ea2471c4459250e390f21f9643987e4a1bb213c3e14dc9849a36ae03d8c2d8f8a20dc3c14b41a3163752599c8670ff92c960e882a504bd2b5636b870091bb21e4414c87310511f8e89187e290cf21a443347638f1a029224dd1611bad0906172830681d3458407440ed85521a8a074d1450e2237643b180e907922d0492290ba81d309048a28dd90ec603b446e8dd5051a1c5c389849b07ce03a46e991a115aa09f46e7822f0386353412680b9142f1ef486e82b881d31c4c38b88dd228a37643b1849b07d60f9c1ad834f01d21c54357870d0d820aa46f48c2d164a285c08f80d5166636aa616c70f0e1a438a24dc71109351d8e07488dd1baa45146ec828d04821b0c35b870d063208546e7833b00a60d1419f83490ec608fc1548de91b92372c0c783cb017623c4616915b0e5213646f291efa382377a6e4cde90e1e1c348f78dc921c630b28f7cde90e1e1c3485d90e38e5242b46f24dc98e2a1abc38686c1073a2c9450b82e506e21f8c43b87d1060e039c599c0ef0a7633a23b1c0531ba646840e191ef22c903a68a288dd04821d8c0748dce8ec7376438b870d0e261c446e48ad50ec6293c563839d14ca0d141f347638e2e1d8a56acdd90e2e03b43b1c27d0442375a24dcb41171903b6386871121c6293a074c8dd228a1c5c389820501d20f241f383eb068a0d741ad88dd1baa45146ec828d04821c3c38680ed16fa49843d8886f0f8e0ae405780ad09c642b46f487291bc903b607688dd1baa45146ec828d04821c5c3868711074a2b1c6a2811f003a097c6e9827d23e207cc6f386591a7903b646e8dd5228a376414682410e2e1c445278bdd023e007412f8dd304fa47c40f98de70cb22f52074cdcf00a623746ea91451bb20a3412087170e1e1c4492f8dcb24c642ec5e48a4f11be2e341cf8b3324c2375c3dc87b5067e0d2441b886115aa268c3b187c1049e374c12f8021037a072c1428173011a36ac25b8bab01da) (q (ReplayFast.packedGroup 6 0x48fe09481248f1b05340408ee70e1e0ac48728ed109b201cc73491231c960a6431c92410f1a3acc0c9923ea483020473482b101724c2c14e8e84a47f2f6438790e523ba3b425ecc70f21ca3b4423d90a31d890ac60a680811dce01cc35f86b70e223b7415880af016e02e40588e091d0a36948c58eb31d7a39a43378367247e0a7c05684df1da21934772863117b148fe05c8e850162369475e8e69012a3b9c72581c304a21f0443087b5247e18cc772523f812a01448e251a79c963b9c35f86b70e223b4432b915f8c722f6275ec29d24f90ac60408edd05623af47594ecd9c96457c7514ebd829a0204751870d0e220a8475e83c28f1b01cc028870d0e22448c153916d1c96097c1e383c304c20a640de83190792081c3dc87b1106e21bc3c687c7014a0ae40c68e8523163822158c14d01023b9c26a807300a2064c14d80a50f0e21c43cd87bf10360ac489192eb1cd138ae128800f029d0ac60a680811dce1354039819300a20a6c052878710e21efc72582b11cd219bc1b381c304a10ac6040814d1dce1354039819300a20a6c05282b11d0a0a6c38891b304c209740e5826f1c590ac63c2886f0ef602040398711053a49f412d92af1b4901fe132807e81030534715808124820a7c751407fa5be01fa040c0811c56053494882b1234e02c496482a11d99469e0a68e2b01024a44158870f015612e41fe83f1050e45540ca807300a202943c48861102248fc0a6876100a24ba471f91a71d4d0ac611f839905960ac2948ce2b2483137497e520f89ba455e06780ac9cbf18dc77540818e1a1c440408e5f2246396c760c2ab1d730cd41e34e5f829a02043b08e2b22aa0654039870f1cbe3ae40558287054e0a7425c92e91c7e39dc1fe863901724c447534eb99cbe38ac3878711260d1d863b08eb89cbf020472d8e5f029a39bc71982991c561c3c05584b907fa4c4a72fd1571cad0206715814d22aa065403980510e1e3b04055828709720ff40409123053e4b9c72f8e55005a11ec05c92e0810338ac3878ec1015612e401082870e22490414e825d01023b368d19316810309840a6870f1c56439425c83fd22aa06540398051014a1e14437876f1d9a1ca48d1807300a202943c2886f0ef61c3c25a84bb0102483c6c8863924c13b360288ed925a63b32920c14d1cde4904058929a9d8338ac0a6930b1d82448c973912322aa01cc0ca8051252202943c6883710a239bc394868b0c6239b2985c0af23513b060a68399257e1c3c7159155032a01cc0288711014a1e14437877b1d824904983c25f00424ae626e84b880ff009c03f52418e5205348aa8073032a0e6495f8051014a1e3441b885125ce38cc31c868a9d8301cc38787111cde096c12f82610042072c25b8e310976130c015807f1b5138ae2bf8e2b248215fc7608e67029a4ae2760c14d22aa01cc0ca8e2b050e01442bf829d1d0202e4052878510de1dbc8918ee1054e3abc39492610c5e47e48588ec1005a121402e5261814a1e3441b88510d1538ae0a6857f1dc245540ca807300a21c343888e2b1cce0a5493093071d5e0f1c98680a50f0e1e2443888610f7e1ed419a930aa61b02dc05c930d1c094c1e05680cf260d49860a6857f1dc238ac733829522aa06540398051261e029405b80b91c0a3a048c58eaf06ce1ca426f8ecf0e1a1c449308edf0c622f6a987c14d0afe3b847158e67052a1c34388878910c21ed498c8eaf078e0c6498783351c914c663c6883710a23b8414a91550e52137c7678ee10d1618c476f53159dc21afc35b870d0e224c52715c57f1c5602e40588e8124fa368a920d2411d5d4c5632b91f917b54c2e14a870d0e2239249858eaf078e0c64987530b9c92070c14a807306ce4c2c125530f80a2459295cd2b91dc138ae0a6857f1dc245540ca807300a21c44891825f1c9200740de81cb053238ac052802b0f0a1e2443788610ede1ed402c8207217704a43e7c319023d053603980510e1e05343e790bb21ca13a497c84b91da239a41fe8ec5005a11ec8d18da50162497414382a3055a3a1472582650386092c02e921f0f81497627492fca1771f3c0a6807300a23b74987828705460ab415782a91d0a392c7598e690172070c0c993151da24c6424f925d21754c6602880a522e21e14317886f21621dbc7628ae31dc94c5626891710c6e3b92987c4e30f9e3b740a6807300ae1c34388869f1d0a4ad47728e69261e064c7599157078e0cd411d530f851202e438686990c5e014476a8ed1252e392c0e191c522e21ed424f88610f82094276ac0b909a24b3a75ec3d71d351f3e3e780ab0afe06540a680730e1e4c5487284b50982140c27f930f1d923af42438ed49d93120423d8ec8a62f02e40588d98a62715fc0ca807300a24a6c9138e5f0162009c26b9312a62b0aa415682a3050e01447338e811c9202e40e186911dbe4c5476790b11d8200b4243805d0ede21bc3de826704954c5605c84d70c6e4b3a989c47b25c14c4623d91dca61719dc12847cf8afe065403980510e1a1c4498584e30d321a7c31792b525fa3abc7338e81078602e414483c905821f2c3e78861106e1ed43c691c5014a392426b92971d9d4c3e3868711174616dc5cc530da3163a02985c57f09c64bf4984c4e30d3e4ad405693079d02399c1cc87170e261c4406680c31c0a0fac980cda30502) (ReplayFast.packedGroup 6 0x2042528d8ba3823aaa0a5d2bd02963b7c6c58ea2a47302943c2878910de21843b7881100b600242294d8b8896020438684a500e60ab434c8d8b0c5e47a492e9291260a39dc94c8eb71daa3aba76fc14b1dbe3a8a709c70f0e1a384a76fd2bd089648dc76f84d101021c3c38684a5028e1c5c38a9239055e49f67188eaea473112c91c52378d7e1adc3868287246d3b7e23f844b01021c3c38692bd0bd2150c039805124fa02943c2878910de21843b788111dbe114a93ec4a501021c3c386818d24720abc709d0ad1bf5052e225870f01021c3495e85e9094a01cc0288711029649f414f91e90d3e1d843c78d8b052a4a440528e131d723aba948c70d0e22063475c8dfa9c270fdc2a180510f12218440892dd08a5362e891870d0e223ae472d414b88964af4252808100e60144948876109b2362c3c6881110c21e24052818d029647a47028dfb0542483a0a5c4a508964af4948876109b201cc6c5805101021e3440888610f1202940a5818d028e1c5c38a870f0e1a12549508e13252d1e3626c844b0e1e1c342f4854300a21e341f883f725a647e423f8458a5a71c3c25c4d8b850e455a3c6c4d90f191296040870f0e1a129405b8d8b215a4b268e08e009b17020425280b70162362c05c8df3252e0d9c05792bd255e468c95052af853e02b26c5c70f0e1a42b46c552a188961c3c35f86b70e1a1c449488657215a38147088ded0cde457a6f9c70f0e1a42b46f952978e1e1c348568def1d7a362a6d4ce6f1d7a36a2948c6bf0d6e1c349574e1380f2384a6c7c677049512966c784a4a51f0ab492e4e458e1e139c38685e50a0612d26c7c70f25220202252c081094a19ac6c7928e9b430ab494b4d8f8102363c252870f0e1a133c2f283670e22125c24f850317552ebe1e58b8c8cd71c3c38684cf0bca17ac0c98051089613443c7847f215a4c2470282a302623a041e580612442069a252cd8f0526064c040807300a202943c388710f361efc40d866b175e12949474baf8cd6363c149807303260144052878510de1f1c1cc80811b42475c7228baf251f47047674e458e1a0ab434c8e4523d24a3a722c29f05664bca5d7c70f01021c346d085e51b1e0a4c039819300a202943c488610f6a1e1c43887bf06ce0e6438b87130e2239140e18251093a475c95090ad0a060fac5d78b83073e45928f1c05123c54a861518da125924a8476c52c980a21c3497b4da189d613bc76c466b9b1e0a4c039819300a202943c4886110221e1c438836701021c3c3868da1257a17a42a1847f08a61efc03980130cd6094295ec4e101013b7e004805c894b0d9c149819300e612926d0cedf1b423b8415693089dbf363c149807303260144052878910c21ed46d08e49238a18dc76f52af854648da6d0cd8f052601cc0c98051014a1e2443088110f0e21c43df879b010212846d04d8f8102363c953c70f25231c340a387170e2a38c68d18e13a15a061a6c7c08105624a44718829b032602040398051014a1e2443088111b1e448c73392c907ee3686270878d80a21c3c386878c9b1f38c414d819301024abc6c78da10102064c0398e131c8b47047224e138536014405291c11c25389e95e825c9c271e2443087b50f0a21bc3e3876f053601443888e7f1c26098412e801d037a072c1038e2706324aa491fc129023d384e14d82bc9b430a6c039819300a202943c488610f6a20443c2886f0ede112c6d08e4923f208241058013000e0c6422d80590a8648fa6d0c07300a202943c4886110221c3c38683f71b42384c055878d8bd2150c3c64e138f0a21bc3b780510e22097c0e58e13005611fc02e4da187ee0144052878910c22044387870d0e2218e422d85430bd202ac12f81bd22e1363e0398051014a0204388829d24e63af412d825f04c206f46c78da1254313ac8ab4da18f0a21bc3bd80731c4e3684015807a9b1f01cc02880a50f0a21bc3bd8d8f00564a84920c0512481363e3c2886f0ef601cc9538d8ea55f0a6c039819300a202943c488611022399c71992af2593470473152af80a21c3c38683f70c72116c2a192a389c217a2718c08105623b847189291a3821e3a718ce6f22460e6495f819300e6014405287850f1221bc430876f102238c48ebd1c11db138c61fb847f00a21c3c386871108a601742a18027005617a46d48e310156475a5ecc78910c21ed43c2886f0ede39bc8918e5107324afc028871125460a740df92a904be081c094801d0f9d0ac60c9807300a213bc5ec9123055a4a5c731929105622044430878925de02925ecc69f23922f64952d1c12523053497a8e62829b112c268814ca3930a3414b8e3697b313bc0c9807300a21c34052878910c220443da82b12382398c5ec916785524a92766c2a925692f6602887111c8a398c15491c885631c3c38684ef0bd2150c02882b107ee1e3623f84528563112c0a6d2f51ccd0206387814d01020ac48728ed10f1a2f6403f8eb31d9a06348b34ecd9dce3b3414a84d900e601440e192418c7245c203fcbd900e6064c03f4bd981624bc203fcee7052a1c3c8728ed109b20144052878510de1dec5ec8e852346137403f8da497b31c3c8728bd91dce3b4426c829500a202943c2886f0ede1e2443088110f6a490493ec29f241d490677382951da213640288e4b038618e4106845508b20c64004854300b6)))) (q (q (ReplayFast.packedGroup 6 0x3694718c265148d2cee03f80111c6239fc8da84d323823a12596cb2d167538c6008807f09a2135c7408e451d090536008807f010205348aa82b11cde136426a8e31236147a61e58b3aa3631c3c8d84e6f8e2e1c3c36186b70e1a1c4c3b08e6f1dce448c85683eb1c220f2c0988b3b135e46de1a4833a856346dc745414d802201fc5718e5b029a489c24a84d3056239a20a6c4d7029a4a9c7344ae3899e3b323adcecd1ca9004603f8ea315c61c3438882af078e138c34c82190e1a2b8c157807f0e2200443ad828923d20f0c1e4867f073201cc0288edf1c96065490d51e980221d6c144870d15c61c448ebc2af078e0c641e183c91cc70144928475b8e1a2b8c38882af078e0cd4008807f15c60abc27192770e1a1a64317925d1cce1afc35b8e330ca648cc3ad4ae3a3d2475c0398051002201fc5719123258e02943c388710f361c341568e63246e138c34c8da10c5e3aac9678eb6a46f0204039923c9cc70ab4891870d09c61a646d0862f1cc64b3c7364ae395c647a603f8ea2a3c701cc0a94ae3a3ae01fc0398051246e47a494c80a50f0a21bc3b792b51d5638fc0e191e321623a9c5718eb6a56b01cc02880a50f0e21c43cd8081247947a6271807f23d23b3472d51e9a3ae138c008807f051a3b348f484891cd9475e0c9818d1c26475a91bd23700fe4a64008808100e60144052878710e21e6c95a923d1c7d4ad63c488610f6a1e1443787c700a245948e283190c6e0b045968eb6a46f112c00884e325ea48dc72d819308fe47a2008c07f00223a8a93bc2a725690046008839900fe01cc028870d0e2219fc27182af256a0f1c34c8e55063218bc93b92f31c6e3b7c1488e85032a172293bc2af09c61c3434c8711078e1afc35b844b0ca60c9c739401180fe3a8c03f84e301021c3c3888011236a3b3472a927725dd004603f8e770326112c97a8e5508fe00428dac70f23694a4639486391a390046039805100fe4a64052878910c220443c388710f361e14437876f047e020493b815501a2004400291e0a3d301cc02880a50f1221843da878710e21e6c3c2886f0f8e1dbc0408e331cb60174002800702aa081c1cd82c0894b39dc92c8e8a80ff129414f807f1d73133c8ab407f894a0a7c03f81932522462c8f491d680ff129414f870d0e223ae403f84a5053e448c0409157256f1384271881b17b24a8492c9280a543137c75552598e1e1c3438883670e522f325ecc4e309be3b6240dc4df1cc501fe252829f0e1a1c4475c84a5053e455c252912300e601445ec84e325ca029403f84e11d6501fe3c388711036138c252912309c201fa5ecc4a5053e448c040807300a2138c97280a50f0e21c440d8bd91cb61d8490792591d5d2f660398051014a1e1c43887bf0f360204387871117b20d9c5e48155001e363a5ecc4a5053e448c040870f0e1a2f64394920f1a4219a473352818e1e1c447688e691dce43941b392b71db901fe04080731dce39a403f8edd24b30fdc96b51d78326065475944a5894a2dbe38882a124b12a9e38682a10e220f0c1eb918b1bed17265b780a4894f0a448b244a581021c3c25280cf094e133c34f924d154e4b02253c4a5019e02042538eb309c21a7c5538d8a894f12940678e3f010201cc028870f032a172434f92bf0ec202943c388710f7e206c5538eab21ca3abc056829d1cb6070c2534aa78ec238fc38786bf0d6e1c4422586390cae346c5e380ad053a396c1648243154d17262528e3f00e6014426e84df09c63abc75592bf0ec20fdc31c80a50f122184408845509023ada252c081094a172434f8e31a3821e36387870d028e1c5c38a8e310f1d1726267870f0d3e455477384d909aa4b3496f44a58b9213840c9807300a21a7c95f80a50f12218440884a50f1a1e1443787a30e1e1c342f285eb215a470470091c78262068a252c70f0e1a17a42a1805123ae11fc25245c981021c3c3868711238e1a7c2e48e4b1ca21ca40678bcd015a0d9c94045c9832601cc02891c70d3e4afc052878b109e20d4040870f0e1a1c4497890e5254217241b38bc925da2f322e4c5c925794bde06792e88b93064c040872923f21724040870f0d6e1c3438990ff0ab6348a950c19300e60144052878710e21e6c04092a0a5e34afc040870f0d7e1adc38687110cae4b7c9788639178e34741b38729257b4af473452f18f0e21c43df808100e61c3c3888bd906ce070c6c78bc8a38f138c95f91c709be306a8e3c19300e60144052878b109e20d404086bf0d6e112c32b91c71c9639442a291f8a38f064c0398051014a1e2443087b501560204387870d0e224bc431c8bc71a3a0d9c1d287291cd2471c10652f1832601cc02880a501021c3c3888ee717b2137498c836725df19b45e452eb901e21c440d52e9853a02b2973c0cb01594b7e387870d0e223b4476c8729179a0d9c73192bd853a4af296ec051014a1e14437876f00ba001c8b852bd8e22096c16bc2d701594a865ec923d86ce054a8fcc7290b99306e05580810e1e1c343888ed11db21ca45e683671836398a6c8ce331d7a3642252c44b08a611641f883f725a647e4770414b9b363af472d4081810212940a580af016e02e47098df310e70a848c0414ba47a21cc0a592bd0542455a91ec081094a1d8434f814b1dbf1d8438682af0e220f0c38787170e2642b491e414b8296) (q (ReplayFast.packedGroup 6 0x218415787b523ea0f1a24dc08100221c3438882a107860f5c24d40818022490c04080110e1e1c342e584a5224619ac947875b031e01fc27385e522c217dc6e5475b8e1e439400887110eb61ec46ef475b802201448b08dd5234237a405c84d9014a1e143c4886f10c21dbc40884dd25a6007c1f883fd1bba00b423d91e0894b1c3c2e590e500220144386875b0126028403f84e70bd24b4c2a183f107fa45846ee8ddf1d9200b4252805c8eb71c3c2e590e500221d6c8b08dde8eb702042e5870f0e221d6c3d8c15f003e4ae23add1c90e0a125400880511bd237546e791f309b202e426e92d307fa377423d92dd0eca002c10447058e1e4394008805109d24be4969801f07fa452c6ee8dd51bbe373c6e9802d08f602e402e876f10de1ec438291c48b972a9c59d875b154e020495f9161002237a44ce8dd51bc6377c6e7807709aa172c8e0807e8b9702e402880a50f0a1e243c5886f10c2213c3b787c70f6a20d405c80110e2247046f287290b96007471345cb802201442e592a900b23734012802d0396008c1fd8ddc8b9700448e08de500a204a408f81210632150c10385cb000e15cc02e475b954e1d6c59dd12322c226723c7c3cb03411d6e5538081257e4584225878f00221c3c3868de91bc6373c3ad863900ee00446ea80b9259e379a553c4e3010245840088de300223b346e9866d01d1206e061818a8eb7063c03f90ad1b9519ae94c92c71ca9020600880e90e1e1c4434f866b1bb21d840af801f010219bc95c8eae810319ac040829d1cb519ae34f875b154e448c14f866b10352a9e3ad80110e1e1c4459d8aa721ca12e46ef801f02bd2cee34f92bf0eb60044028870f0e1a1c4459d85e90a862f0c24a84b90042007c1f8914b1bd2373c8f984d908b6205441b87b9228a004402891c51ba52f0e3ad870f0e1a2cec2f485430d3e4afc8b0844b0f1e00440288de91b9e378c4ce863907ee49cc22d8dcd102a06fc41b87b904112cee35b869f0d7e112c32b92bf0eb60044028870f0e1a01fc55384950972007c1f883fd229637746f48de523e611ec26c872908aa251440888610f12029405891a31b112a9e34f875b22c24bdc4ce466b8e2e1c5438787110cd5267600892d88eb71d6c055869f2246458440dc01101d237a4907922c8eb7004427080ab01d21c3c388875b17b226740af801d04be206c337920f09be3b3a4cec4df1bbd1d6e055920f002201fc34f92bf22c2133c055801101d21c446f48dcf1bc648b403b8ebd04be36240de80b124811c1631b8de68cd7057c06b80ad0182032c0c544a588a60ac6406876e8103004438787111bb2396c8de815e80ff065c8b08de480230044057807f01023a8c0a5c2af2469020603f8011016e2a9a03fc011017202dc040807f02960ac46f984a51d090ac60a5808100fe1c3c35f86b705620a7c907866b0ec2455c75784df254219bc75b864d0c62346a335c08100220ac414f920f029602bc387871106ce2f2495784e10cd6496494a466b8102004403f80af05621c4438792af09be1abc35f86b70e26087c11286291dd619343828bc5178e19645e542b18296020400880b100fe02bc1588d9b0ec2468c757866f0932137c0a944999c7e1d8438786bf0d6e195c75586391a350ac60a5823f0102004403f80b70e1e1c34388836717920ac422590e5093249643379281215a381224cc70f05624394388808102960d9c03f8bc90cda3b82158c7110e1e02040a5836700fe1c345e68bc90d7e1adc32b8bc70d02394472f8ed8829b397c728414b8102004405c807f016e1c3c386814b1be639dc7458e551d0a448c3948e37029a46e468e414d802202e40a5807f1caa448c35f86b70c9d052e0408011016201fc05b86bf0d6e36a494b814b029a448c14f8e69241e455c26f92b71cda193431892ba829b00440588d91016e4a5c03f8da9015e05340a9c2cb01590536040807f0e1e1afc35b870d09be195c60d86391a3a053439484811dc9053638784f918c101fe00880b901021c5c38787130e22138c34f875b1cee0d9c03f8b2d07ce0d6c4ce811f01aa04bc6da407f89c61a7c00880b90eb639dc1b38081015e02b41568e37012602540a9401180fe3a8c0a68011099e01fc38687110cfe0abc1e183c70d320f2418c82b124ba08641cc80a31dbe1264731921d1c95126674084d31d090ac6157867f07322b8c92e8e6709a63b7c734414d802201fc04087170e1e1c343898711029a12648aa82b10cd60d9c5e48bcd0d063b9c85683eb1c221e361e58b868cd7004424c91550e1e493475990e50f1912660a68011099e19ac6d082ad24ba126475584d11d5d1266267925d01021c3c388836726122f2424c80ad0a0e2e9a335c011099e1c3c386866b16764b0c75991bb1d552cee3358b3b029a01fc04087170e1e1c34389871106ce2f0c85683eb170e0f2c9644bc397861c443878081029a0d9c008807f0e2e1c4c7228b2d07ce0d6c4ce811f01aa04bc6e14e4586ce02047228e4a978705341b3871101021c3c3868bcd002216ec5e1921d00fe1c5c3898e6f165a06cc1f54e6f8102391605080a302a701cc028831922ca1ee441b87a102a519ae59d814d0022051c38b87150e1e1c3426884d70cd649f4759466b8022135c268807f01020d9c7378e450cd539be11f87170e1e1c4476e91a30502) (ReplayFast.packedGroup 6 0x92c05f923484970534040871705521c4412d825f03960a141308ae32392064c0398497049600446ac8d51241a014c1e5915a892f00446b0824b817a48d2052c717050200446ae8a3f1ac102060a691c9032601cc387870d01023924733805303860d9c24b80a5215a00446ba803b06ce47240c9824b10e21fb424f84a502863a5a252c0c500de128628481ba893f00446ba80c5093d092e039879b02e61d846e040a59cce3a0438b870f0e1a1c441408da304ca02d4523824b14a61efc4388787014a16fc8568edc892f399c1b38e49038600446ba8e812392064c03987170e1e1c34389871107d638141e580bb171a076c05e803b092e13bc2f285eb0a1201bc09481a70f52213c3e18d8e892f1c3c3888b870e1a2e4438a87131dba16dc2ff8b8883b7399c74087170e224c02040c14d0e2e1c3c3868081215a03340ed87850f12129401d84970f62050c250449780761e141b3870f0e1a42b48e4819300e61c5c388857f1c96014c31388710f0e1ecc3f68497014a1e2c44c82b71d3620448b2489986ce03343888b8d093a2e0c09c920700dd1e2e066870f0e1a42b48e4849f83261c5c35b87130d820f241f392b302860c648c244978e1e1c3485687150d5e1c4436084d1093e125c7688bab091e13248688ec50a7e370c2998bb88c4f01cc55344a5819a1c3c38690ad029a472403980111ab242d402981c30f62129409d88710f661fb431391f51659189e1b3819300e6004435786bf07924acc18c811f003a005c06881550f3e213c3e1824b04c2098c0478d5509920d3c31382028f130d9c0a691c9032601cc38b870f0e220a043c4899d04ca02d45238899149e15fc24f8e4b014a070c944478980221c3c38890b51c6235223c2c367019a1c3c38690ad00221c5c38886c11ac23a142bf87b1028608bc13e8e1b148e09a46cc803b011e05cc03790a70fc236d473d85331765076e066870f0e1a42b48e4819300221c5c6ae8e551c6639a402984d30afe1ec40a181db00761286037822f04fa126627f808e83b700446ae80731b2a02d405287850f0e21bc438877b0f3602d40398151045e00148fe807a8103138c0a691c9032601cc38b870f0e1a1c4c38883eb010238cc71b8ded06ce0f2c05d88cb171a2e1c24f857f014a392c3c285e510de17ac3d181a481031c4c38b814d07d6138c8e480730e1e1c343888053010217942f4854325a2030c3c5836703862f0c5e381db09421e2424c8b3b056e37dc12587c110c21ed41038811873e294c117827c8f131344964449980a6064c03980a50f0e1e24438886123821e6c3df881109323802250c711079612825e3c0110e1e1c446a883cb171a2e1c24e8b83099213f46b68b81238211dc6b84bc3829a020438b84e30e1e1c342f292d1018600446b0803b1ce604f4037822f168313f413e808e96771c44250cb8d093a140c5c1449989421264229478b8e1e138c38685e50bd6472472a8def079602ec3c541db80761b0c35f86c10f622cb408e811b2382429c206822f03b51e2e0c98073034a1ea4427878b254a029251fc0110e22354451f8d488f1b1e2c052408180a61c4c38b814d07d647240c980730e221e349688b3b06ce2f0c5a0857f1c120f2c05d8b8d093e02943c388710f361efc04082631c5a08bc74d4b4180761c4c38b83eb0d5e1c3c35f87110f622e1c1e5813d214e08bc3158dff1bd62d047064bc380761abc38786bf0e223a142bf87b1027a429c1178e7b0c56386c7448b418c422f1259dc03b00f20324389871707d647240c980731caa37bc734929b017647a426987b1014a0c643c4813d10c201bc3da848f23951e36008870f0e2235746b08d51216a0d9c3c64aa78f3605cc3b08dc2933b1c5c140870f0e2236646d2857f148e47f411787b18e2e1b0c35b871306760f9c596476181a6053a0edc1db0045172e00887170e2a360485a8d7924b2172c6ae466d906e1e840a745cb9d7a061a0a6c5cb0d6e00446b4814d0e220a7412f801d1d7a1c5c38a86c30cd9172e0a6829d0b961d6e067870589be02b22e5c14d053a19ac2e5466d84620cec08f8135031119ae06791808b971a7c388814d053a097c2e586b70d7e195c008870f0e1a35646c08d71216a4a446bc45cb803a1b0c35b86c104620cec2a78126893706fc103414d89361a7c96c814d0b96031c0a9414d89361a7c270814c893311d48e1414d89be05347578edd1dc20d9c3949314829b05347598ee706ce19bc8d3414d8d6e1afc32b857f256e053424c866f0ec10536387871106ce49640a68bc68b97004438786bf0d6e1c446ac8d691aea36041b3866f179242d48e0865722be35c2252c7bf002235646b481c306ce19b4128449b802235741188e568103092c00781c302aa39242bf8e4a80231c3438880811d8245842e5916109361294049809f01020044028870d0e22373c6ea866b22da0a9c12f826107860f1c0de91768cd700442528093013e02043868711133a475c6e944a58102129438687111d8112968b084a50b97126c0088dcf1baa0a2c3828ea2894b020438687111d8212948b080b9016e02040088b411b95129625291610e2202043868287078600446e7828b24b63752252d161093602041cc80111baa378c6e784a509a6135476f8de4894b00446f18077010201443868711014a45a43c4899d1ba6))) (q (ReplayFast.packedGroup 6 0x34406a8f8b005202e40288075029e1e744308773025e01620c1c1831f563fec80e807303260d9c14b81c304a21f1441b87a10f623db43da8b871f9202cc5e682691fca08bc8194b878272047a3dac07325b51ec680e829700e6070c1b382510f8221843da9033007602f4029813d00de47148218637091e40fa104cd1b023d060e14687b1170e3e9c5e58fc7079608246aa901e8303060c39181809aab04f48b78f671f1a00bc7e38fa7017601cc8d6826d1aa308bc7f142099f8e0f2c7d38193051a407c09e916f04112f6626b848f2051082601d813d045e3f8c0df902f017a01bc7e380bb1f4e01cc7328f8d01a600d41048261011e16bc0c2871d07220e541b18703024603847c68e650f1214ec812812d0a6626aa5e5c19300e60a340628139024a047c00b80d101be03540378bd91ece407c7c6802f016a0314732822f1fc640bc0df826d04120f245e5839506292f660bd81790272047c06a80df024a407c0628e65045e0c545e583e387c61c92104c0530572456c3e588610eba1ebc3da801503c208242288621205212348124bcb83760d8c3a687038dda1c0a5c3c28d00ea070c5c38bcb17b23d547ce82651a9b09343df88710f920afa5ecc1c3051a2f647b78d49816a34761328bcc9a3703443364bd983862f641328263183708bc7ae4bd9851a01d41b382510f7e21c43e482bf1eb602d45e6c07506ce09443e288370f0619b4002807a857f0a3415f4bcb97962ebe7d781c300ea0a341178f9f04c62ebc1264bcb83860a3433680d101a62f1c7c88135023d2f1e09e811e857f02ec15f4baf8f7e21c43e487c110c21ed401d80bd00a60a3409e806f04122ebc05d8bc39fb6123c31b8fd4975f0a3415e4b91816a09940178dc8971b09941318f5c970f04e408f801701a2070c146866d051a3ebc09c80c500de08bc7cf8fbd04c647c431b848f1f7119b603a819306ce19b23d8c28d1fee3e8c0c983670f623f145c1c3cb01760d9c1468b8320091e6e03a87a90f4a213c43887c30f3638aa5c1c075045e3f840e08263142e0942404d1ab0f7d1ec603a8139023e007400b80d101be03547c588091ec202d4132802f0f61202609c80c500de1e7e23a80c500ea391c0bc814f0f3a1e7c430884f10121f0c128824f0026001c0e082611fc2023c11784bb0622080c30c842f083a40425b7c263045e3faa59dc28b24052cb60e1828b045e48147f5466d8cda0942571cfe3045e407a553c053037e09b4870820694a7093c336c66d0f89126e029822f09363f8a51fcf9f045e3eba4cec5f721890afe1e582be8f7b1dbc43787bd2415232e05c8059005a417413088998992023a030c05300c211cc3b7862f10de474a030c05900c200b423a92ad20b920463b988610f964a2a3f7c1731f051ee61b380b9004e09943d8cdab049d1e1e86e879e87db0a5c029819325660fb48b24785a4f61ee2357c71b0e460f9a313c29703260d9c8b283a907db1ed443087ee87cb0fb438e83e48b972dbc03f44a590de1e620edd1650486437a052c071016a09b4018807a80ff458403f40818022359203fc01100fe02046a682291bad020603f8011014a020403f91230e2e1c3c38681db094a172c114822304fa3a5c85683670e1e1c447398e9b0afe291c1318e1e8b9712941b381db010201fc89180110b96189c1108d648c4f00446b087170e1e1c446aa827d0c4d172e00890c0894b01fc89180111aba08a472b41db80fe089c0ed424b8042111a0edc011044a3592040c08100fe0044052cd6904523a3a040c7130e2e12941f5807f224600440408d751c0a076c01d91230e2e092c111827c81031294751807f094a1c4c38b83eb014a0202125c0c9011e13fc06491c2814b0ab427180c90159020689180110e1e1c446ae8d611aa202941b3824b079602045c68b871ae212745c18d7d09fe13245c084791ad91296252807f053e19aa252c07f002212941138d68894b01fc34f82270b9505368c68250810313b46d0407f8e1e1c343c390ad0f0e02046f18077029a3a8c6ec86af1bae373c6ea84e31bca46bc03f80111a9a47240a1822f1b9a1e1405a8d89007612923c2c1bf00a61c348b891b30c5e098c3d886988d5f373c6ea8de5235e376403f80111a9a031402991c90e2e1abc35f86b70e261b041e483e7028608bc3c48dcd1bba18ac3c28d89007601bc6f3848f0c42377c2a786530c6e151467f47b18552374a3c3c0811bc605346ec91c91baa372c3c38dd91b9e1ec426891ee8f6301dc05d818f00a648623c3c14d010237646e791c91baa372c05d8de300ee063c0298de5235e4862040c14d01023abc3c38ea30332384c759857f1d1e00446b480c50d5e1afc3888143045e1e24753862b0f620aa497a825f091e006403747b19c4239dc38b870f1cb609f41318aa50c423ada3c4c041214d1e1e040814d1d5e3a8c7478e771bf638fc3c4878709a2362a3c3c0111ad208bc71081bf09de02ec0c6828b00a601cc386917122ce1e1a3c5c2a90d311e1e0c6807301760a2c02980110f0e35a23c4cdfb031a01cc75984d309c63b340088d691cee02ec029828b0f0f08bc962478584da02d48ad462784c6291a040c14d01023a8a24fc0530411125e38b8711232a096a125c0110e2236046ae8d510cde0d9c5d74081829a1c5c38880810552096c12f81cb050a) (q (ReplayFast.packedGroup 6 0x408c80f80bb051608bc7f181bf040e46743e3885c8f7b1ef45d78fb4947f034c43047bd83860a2c25387b323d6094412683670f790e9e127807f03060c641d387f3a06e3eac80e875985260d9c0e1849b84a20f8e3e09225040d0e9e01d80bd049e014c03f818306320a2c1d38fa7204601cc0c9813900de1d641f183c9203e06ec24d91730ec62f642fb902c8eb311d414580970f12123c812902f20520fcc31b820b0cdb473c22a43e3a03e0a2c3ac849a874f093c145807f03060c640e18139094e1ecc8f58251049a098c1d38367147d0e9e01d80bd00de01d41f1424f9f4640347fb8ffb06ce0a4c1d38f6104ca02d4900824e874f3e8c80681931fee0a4c1b38ffb00fe060c18c866d1dfa2e0c7e283cb074e1fb48f58251001e1fca5c1cb831abb05cc7c54b8380523e8c06980b903260d9c0a7879d243e1e7e09780588cdb3e8c80681931fee0a4c1b38ffb00fe060c05e8b8300763f1409c817300de3e2c069866d037a1e7c19290049197014446541db80a6076a408c28910212f361498bcc9ab301c48d6487780a645c22e4c0530b9121c614c922890df01dc76a48698516398a3b2c0550ec92186149866c8c4f014c313485f80ea49aa42ec28d2515216e03b92d690af136c8fc485580e249ba429c71121d1214614891f0909f484403f405d80a2017202cc05100b1017e028805e80b7014402d414f80e6053a103c053040d093603a824c82a301cc0a8415580e6055222bc05508ad115602a845480f701c403d445380aa114a22dc05508b5116602a8458841b014c106420b80a6082a251c077094501f6038807c84a301d412844a980ee12a2127c075049d1c0e3668702909721a442d47df90d21f7a00ac861002921064308840904b218441247af90c21eba3cac8610f2920ee43792ca8eaf21bc3ab481990de212a400c86f10311ffe40087fe8fd720043f547d990021f6241cc83b107120b641d882c87f321541fc483f90aa20fa3aec8770eb91fde3fb8852908b1fdc422480b8fee202a41bc83710a1210e41b8842906b213c41a4827909e209a3d4c84f0f51201e43888068f5b21c43d646ab90be1aaa401c85d0d551d7642b86aa87f3200c1fc40158eba00523abc75700291efe05b80510f7d35561b3819305260e9a6a6c2a7075e097a253c053094d1d860c687609a931bac87f4d1d8e1a4502385c6cd0e151c2636687089a371b3486146298d9e18a2189c6d306250c5636983148e831c343a0473f8e1a1cfa39dc70d0e750dfe388837e8e731c3439c473d8e1a1cf229dc6d10a75165638785948b2f1c3c2cb45998e1e16622c9c70f0b2518b6367862c8c571b3c31545418da2150229ec6d10a7914e636885388a7f1b4429f43118da60c4218bc6d3062d0c3e369830e8e0f1b3438343838e220e0a1bec71106f9166e387859a8b9712542e54b91826e49fa5b7c6eb22552cee36990ce965b100c8664a53802235d250bc0111ad91f160088d7c8ee71d1c39241838306403481b87731f9e3ed481187c51e2a1e647c9916f026e411a408ca1704991e6605d81c300e60a2c09587988f8b1dcc7e79023206e1ef47da80bb038601cc59d47bd96de411a3b9d02303863ed4039903705161ec47c9877317223dca3b9c7b11f263ed43b98f15206e408c09780b9038601cc14587998f7a47ea3b9c0bf00e6408c81b8139007601bc1f1c3e308ea0a2c02980970f12123c82e906720c218dc8e843e3965a411a0c1c18307c61dcc3cc47b9826e047a3bec13b023d1dce146877d0ee63e8c7aa8fa71f3a01c413281c31a991dce0c987b900a61dcc7808f671f8e02e401383cb02621efe93880588ee7014c039828d06ce070c12887c110c21dcc3df80b90cda001402c8d1d02623d6a3dfc28d1a923bba3dcc073051a3fdc77e87b91ec11df63df8fa71ece3fdc78087b11f1a04bc05c8073005247ec3b888710efa01f433e807a8f7f1ec414680750f7e3e0c7d18ef31eaa00a40e180b904ca37223dfc0750f620a340c983670f7e070c12887c110c21f1408f8129027635523e2c28d0386346a3dfc0751ec23e2c13280d314a51ec6099916e87c70f8c3cccfab1ff64074039819306ce0a5c0e182510f8a20dc3d090330ec23e3c09b876122de3e3a3b0c0730ec1082609d820887c7060c1f18fa71fee3c040c987991f8e0f2c3d88f8d22de04dc80f47b1817204ac93891fa8f331e6409d901e8f333fdc08f80d101aa3e343d8812f0172064c03991fb0ede21bc3cc814f0736263a3d8c11f01aa3e3409780b9051a47ec3b988610f960b021f1c18307c635643d887bf1de63e744088f83026e3eba3dfc1c300ea0a341b38d6104a21efc43887c91ad204dc6ae8fcc9ad33e146aec267057d1ec61468efd1f463f1405c819306ce0f2c3d88f8b026e40126accd591aba3bcc7ce881122de3e0a6b2c1310341204605c828d025620448fd4d5d9ac245bc6ae4d61851a070c069866c9abb0a3403a81c306ce09443df88710f923bc49468f849ab30a3477e8fa31f8a02e40c9836707961ec48b78f8a8f6304ac3cd81a087c701d414681830f62070c1f18129027604cc6aa88610f8209441b38fae9aab1dcc7858f91179702e48fd43e383860a3408f80d10cda3ebc6f0817902f602fc1f187b5a16e06ea3d8c1831dfa3e8c3d8813b20091ec61b38193023e) (ReplayFast.packedGroup 6 0x98404785af0992061478e871d072200dc6ee876323be21dc8b98795002a081c30486e50f5d3776194828903863bc4069818d0f0e0d941e084cf1bba3c9426d8d8f1e51377639b86a29bb306343e191eb22f21ea493c815103460684267857d0b6a17ac1e48f2507821cdc2f08f2909b2152c7904dd7831a070c1448dd7017a3bc4069878706ca04b43d5c0a70176063419483bf0792068405382890f561e8c8d291991b95375e6eb8dd89b2336441df4dd79bae04b47784dd7845e375c0968f869bb3070c1448dd904ce09326ecc0bb031a070c029828900ea1f043e191eb244a45e43d49279040e479418c8dd91de2034c3b081a302a206841b285b507920f0479287371e5218cc7934dd985121f0491291e5007601bc117848f1bae3fc431b8fee9baf02ec3cf4dd584c2023a6e6c059004e3dba6e5c1c3233a488c6e4c20704a20c641b283be9b87152c2394dc18afa054215dc8cb057636a605c82671b0136861b28787829e1e1c1284d9b839a080a5c6c05d2292129a3d7c0f30f5e03d2529c6d30d9a0d8a3d7d24f0a2e1d743e842bb91960aec52981291b3602d477787891eea3dbc0e18289045e2e347ae824d00721f043d781e10c423df26cdc1c31b5235f47774b4197862142529c2bb0252232c1448a531dea02f401d806f08ea368404b8789091e3f447ed8fd507e618dc33691e494a70aec46581831682294a6c8c2af0e712d0605f8183025200ec0378b41045e1264094806f10a235662478bc3a0aa18dc8264b41846a05e405f812907b206ec01d8b4100dd294e7858179017e04a41ec81bb0f6b0ca46ac449984c2126215dc7b5016a0aec7ad8eef14a608bc7b74a53816a09fc5c68f6f0286258a15dc7b5015e232c15d8ef51b22098c4288fcd027a00ec5e1806e8577060c15d8a52909f04ec4274d8982e63bc2529cd7314a63c2c09d83d9015e213e0dd8179216d0aee0b9803b015e060c15d826104c60adc047884f045e366c01d808f09fe01ba427c17b02f2213c7c38e2909921c947f6854107ba14cc60442bb8306232c0e1828910a209343e091eb244a1f2410383191b1208bc0bc82bb079205ec74b8e9520aa1c94319873320ad362609c803b015e01bc11a83d9037605e45a047b59196070c3da8d891afa3d6a6c4c1c3051236a47778265049a1f0494392250f06081c18c87b11dde36247784da99b5208bc0e18f6f1afb09946be4db5855e36ae27680ac9b53070c5c68d7c9b1300bc03d47b58f6a05cc77a8da51b12364413189629b1336240be827c9b4b05047e647b591961ed477a8da18f3e36467e08d89845e3f323cfc1c30512098c3cf47b58306362478583d902f204ec6b98a53017e1ed26c5c737055e0f126c4c1831b12362c6c88d9b84c200ec05f808f02f63e4482a806d0992412c2a084830a6631226c8c18302f205ec6c58d909b3310bc84b90ee9b2302fc74b8e950e4a0f743da4d8f855e02b26c5c0bf02f2098c1ec822f0286213c71487b49b13232c6c0c1c31afb0a243cf4d6d86ca2a9e1e483be9197232c7e28183154e3bf48028d6d17223e2a6bcc0c3113135d61fd84449ae347343bb4d6d81760a24095802900b21ddc8d2826705792a9e4658aa69ac300c40e08c2d80f630b41264aa7954e3f12408c07504c607044084aa781764014144822f154e3f82465cd61200a3d844658fe1045e3bf401380b504ca0a241d348cb816a099414488ca9ac335840c18329200935a620083ff0d9535866b090048e670abc39983c49acb1d0c85e4d61830604ec1ec80bf037605e46acd22b024a037c86d83bf07820abc6a8c7470de6175c39c4baf8fb61f42571c289154f098c465c1c10f3f4804126424f8e9642fa0e2c7af0f81060e03f8183049e07147d5901d206e070c149863586ce071e18c849a838b07141278635038e408c80f8f671f8e0f2c7d381930f3e3c0401381310f7d1e7e7b38fc70796354414580b5006209b46ac463580fe060c12781c7038a3d9c18c86351e021e7c80f47f3819a14423cfc027016a1e7c8b9877700ba1224817479f864a0cbc09d8e6505160c6410381bd037e3f8c3cf8f8d01aa0c340248121022a05dc28e86cb0276048428e87f304c2080c31285388fe7009c3dec0b5074d1e7e01380b50f3e1e663b891f704e201ea31acae307c702d41458aa6874f47fc03d41c7849e070c14581c500fe060c18c81c71eaa099412687c1244a129a0e3c1c305160f8c128824d06ce09947b941c5849e01fc0c183190fe60e9c127807f03061e647d390231e02064c0e28fc702620c6481183cb0516071c10380070f7d071e81183cb01721edc3d481a0838b0c640b98f8d0f7a071c0e281bf025e00a4069902303260a2c5e5876f0ee212948ce9163029e054410580f501e6145431a87d1249d18d63ae8635205d1ef60b98f8d0516081c8b98777025e2f2c0b98f8c8f33093c14583a700fe060c18c81c30f7a2ebc78a8fb51f9e1e642538f930f6645cc8f58777049a010c09880c311952f6612891eb0fd92ebe0e1828b0632129c3d987b723d61ea412883671de63e7405c83cb031e35925c1c6fb06751ef618c8b831e2a129c8b9877702e61ef47c94b838632070c14584a70f6645cc8f5877704a20d9c77981731f061ef60978bca874f093c03f818306321fcc1d3824f00fe060c18c87bd1f8e))))) (q (q (q (ReplayFast.packedGroup 6 0x3694778836501a61e1a722c3d7077d1d7e14881c30ebe38ce78587b587ae2e446d28ef106ca09443e191790ec23bd409d81bb0f370e2c3da475f8f361d7a6d2c2a107ae0ca41df475f9c8a38cc15080ad099e0a446d2818d032a3f643cc84eb1fba3f5431c875f23c9369615080ad099e00ec14881c300ea014c8ef87631b12489494383d31c92129c126831904c2023c2d7818501aa369408f4e49852201d402980ad099e36241e491869c8b39147194e0587860f141c58e049c8b0f6c09c81bb054238c601d80ad09ee01ba6e4c3bf170e037c86d4d898522070c03a805323be1d8c91292871b9136060ca90528b6b03cc06780f30b6a35667798bcd84623eba2dac899038603cc2da879b1e2a09ac5e6479b85221e7c11682311fcd16d644c8291038601d402980f31b0238b46ac8f151dea0d9c3cd825103461f0c8f585eb22f249e48f184cf0afa16d479290d9015a3c8415184d91e5135660798e33113203cc718803b0522070c1b3886104a2034c3e0922504623e4409a806f1ab247926c0c8990386360478a8eef10c2034c6c44d8191320a440e18e451ee60d9c430825101a21f045c392251b0139160798231113205cc71fd047038621840698f909c6f1a7c7944e3384623dba718c231208d00e614882311fce4154825862100720712716c193031a3f3a44ccff71ac23bf444c8f610162009c02c877123ee09ac03d46a18d421c92715c02700b138a614a91de9c4f02ac2884e21819642dc2884e1f8afa055270dc3c91aaa0c643d84e118e921cea44cc0f30182358477e8fa31fee38447e280b7000a40341508e1b004a00ac0168fe1202209ec44c4e1b816e0634028807300b2487c05684cf23be0a540a590169c1b16ac39240059c1a1dbc02c8005000e2182706c367052612949118e0d001e0942708ce11200938261ed82a102f205ec39287451c1138466b08efd1fee3e8c07981731f16034c0148e110ede017c70d8861201a0a843ad847f2025386e0e08e1384563f82708cfa301a63fdc2528e0d1bba4032706c3670326053a704c3c3078a381617a90da9c030e5c1414d619ac240126f9c2a10cd507160e0824d038a07826f7c51d0fc1370e1f984529ac308c4079c0f31ac240ca6d4c0d5024d360618c84a69afb068c03e91f70f4935860798d81203d30b618c820a98370cdc19886ca979713ac6e148cb851618cc34347af87f2200a3ccc2af218d1086275854b08e10aee275846a8307132482540f3830610840798ffb1f5640747b682bb1f921ebc7828def1be61e623d7cf6d1ff60a447e480b30f3e08bc7f2479f84d2358215dd01d1f563db415d8f051bde04bc3ccc0d3004e02c40e180730522014c02c876f0ee24674911875722c6129c8f2824d04a21b94304826906d21eba15dc3d9203a3db4062822f028606ec7f2827f0b5209a43c482bb21a2123c82188510c6e40fa15dd03b1f1e15042998a9481e710840c188cb01e60aec6d48f670f3204ac6f34799804e02ec3cc8058874f0b941b542bb81760aec7b383a71e010aee0e1828b05761e7c777802f17223bc23cfcb9101761e7c5e5802f18352f2e05d8d7d1e851e7e1318d61006a3d0a15dc1c301760a2c15d8eef0f3e306a15dc0bb04ca30b2079c8cb0842060c15d8f671f8e2f2c78080f3172237de0978f8c81e72f2c780802707b202d47338e6500b21dc43bb91f722c6210c194813b17221df40928f8d003a005c06880e101be03cc03d830104c209b41b18fe30dfa1bb4101902f0d9618643129025090e199a5e5c0b5074f0a2c1178fe304da00c41d348cb91963fda210c18308422f2c7fd8fab203a3c146ee8df71f9137fe26f846a9bf70c143e987fb079937de0618df3016e063403982910386014c1cc8df700b21dbc3b884a5233a488c41d9163094e479412884cf05ce1b941908b910fba02b47c78829055e034c07a90450eae054428b84db0b0137de06182910386014c012802d207613240478261049a21443e091eb0c5e487c93c90b12556113c81f4df3825637be5c88f8e9bdb137c2884bcb8842060c6c08ff71e022f2c6f3cb911f192f2e05c8fa700e60a2c029839901a600a46ee8fc7031a04ac5e5876f0ee21dd4252883b22c61ea43b0815101e603d40d182e506d614542da87e9105a16026eec3d9017e04ec6f34d8191960aec1338d808f57372c3b7479787f61102331c021088510860c186631ff640748218fab0f5605047c780d3025200ec05e8ddd04c2023c25d84c92076120c01b8533045e03d47f287970c42202c21047ab852200ec05e806f0f1208bc23a848f2076410c7f2903f0c4200e431b83f310a2479413087b3011e201c25d841c8cc700ec05e87ab1fee0a2c09e86629bd70a2c31990e1093d198e0378789045e11d42479025205e3f8c81480390c4206fc31b83f3093e1ecc3dd8807102e211420f84570aaa198a6f3c1bb02f21ed23d5c03b017a232c3d5813d00de08bc2478fbd1f3e3ee41318de58c6e21426eec8510c6618dc8228db5207d1eae02b87aa9bb314cc07a4d81817636025a0c48f093312645a04dd786b60f123d5c18311960aec5c887aa9b4320ec8c447ab831a070c1448dd70252376405e8ef101a636843d54dd99bae04a405d818d0332070c029828900ea04f4778832901a61e1c3cf836506d23be40228dd9049a) (q (ReplayFast.packedGroup 6 0x1d5c7b983db054200a46e5876f00be12247be475783862182355c17f1c06004435542098412001418d80b7002203cc0b98e0302fe1aae0be86a08413001418d889901e6082405b8093012a1aac7c28fcd01a6070c3c383651b491aae6ee8f9105421d6c04a83db1b961dbc014805f08ea034c3c880110386024c3c380f506ca3a54826852f077e11ec19b83312096011c264844d9ad21102104c005063602dc44c81c30122025402982091f9e3e141b380d3005209443e0921f244a00541f8805f23ca11d4226862f0a363f52104c0050636024404a889901e608247c880d30052411c0e1805306ce09443e0921f244a005402f91e507e211d4226862f0a364132104c0af012a00441f0813b02f206ec0e38ead216d071e0e18367038e0822344c17b02f21a8228dc4df08d90c6e0798d59000a2264079831b0a361aac3ab82310d1208c401e82a107b604fc116817702ea03546e4812106620c3c08a87890ebf147429c46ab8a361aac3abcb911e151aae02181c3012a02bc118817d01aa04d4090822d023e01bc18c8331094e0c3c3d9811523d6147412687e11ba916d674b8e950e49146e0e18095015e146c71982310b6a1a2234ec0b31edd1a267b780b31f9916d615081c3012e025405783db027208b40dd8e050b521c9c0c4838b077e0c6425387b30f7647ac3fb824d0d1216d47bf82691fe516d634980ac8a37146c78580af012a070c3da451b815e025428d82310542070c0568fcd02961d6c34e8261049a21443e087c3244a45e42538319059e0efc1b287610b691a7601d84f5011d16d67cc86391f29146e0bc83db0542381405681391b9206ec19b844f8bb21d1c18e431b800a2264079831b0a361a7422785b51dde02cc77a45b5807a08c42da469d86362264002809501e61a740e18f1506ce09443e0922523ca3c9c3198e368d3b010c11890470b6b070c04a836710c2094406887c1244a025405784a723ca0c64317813500de048c5e1845d2151146e18d80f3113200140b9851b1e16025409f822d0a2e3dcc7f59067006209a40e286210f12417228bc1c30a2d146e0e1809504623c5428bc367038e1ec2227cf7301663f3a18dc8991c7e22640e180f304d708c40a4cf15147e3bc2002c0f3000a0524135831b203d0c7634987388637379c7d3802900b21dbc25280d307ae0a841948da5078a0d943b0814f1f8e0654065813b205a06ec2eb812484d7001480f8005113205240798fa7204609ac7b3802700b21dc48b191f70326014c03982970ede20ec8ce822b1fc606fc1d1849f06320c6c18e844f1f1a04dc8b7426ba04609ac7d343a3837e4aa48a4820684d7030414b819300e6014c1158fe3205e06fc954876f233a20ec24f84cf0c6640c415180ac83431ae4383418385da0c3a0a4c00501e63c04030c231203d001644c80f30b6a00140308faf07ae08ac7cf82a105221eac954406180c206540c682a10522070c03a80530342060c7ad8fd9004e01643b7919d2446129c8f28251063218bc1b28149078e1d5c39b83f11fba18e45e58fd4830706840c182a105220f6c1d141a180c2065400881a11be63b6c70441a1832a06346f98fd883070a8414883d71b961dbc9548517255501860c181c30522018412681a104d63dba1d1cdcb0ede37320d0c2a107ae08ac14887ab255201640138f5c83070e8c14881830ede070c911825106ca1dd43d4919d094e0c6428d8fcd05422a9c0d0451b83061dbc8ce84a706320a440e1922304a20d941508e4483074aa402c92ab004a00b428b80c11fce09ec0c1808e8a2f08ac2448ff087470a8414883db0f56004402c80291c1205cc6df40058b6a226407980051f6a145c28d869d07461dba34ece2b1ea918262fb81ba8a3716d400280f31132145c7aa82910386018412682691f3e08ac7d745179f6a145c0c78f9d07461dbc02c80290fdd0e8e14881c3233a488c25383a304a1145e7da85171f3a3ebc14881c30a361dbc3ba919d24461ea425392d504a1146e954822b1f3d145e7d783e101823ed414881c3027606ec0b98f83005201643b7919d2446129c128831907360e9409289b906d31bcc3a385d70e7900162da889901e6001406080cb06d23dcc148879f1fd608ac823441180b60fe6936807c86d338b414881c306ce018412840058b6a226414881c300ea014c00281931c5a146c7b9802700b21dbc3b8919d244647dc8b184a723ca094418c86e506d205243d8807d0eae3e4c30480f50a2e104440183f90c6e419a28dc1931c5a0a440e1807500a605cc7c980d3005201643b78771233a488c3ab9163094e479412886090dca0da407a85170d561dac190400581e622642da829103860014030825106ce3dcc01380590ede46748f2869f20d218cc833444f894a146a030c29100ea014c3e091eb243e489493c805925564794267802d004e11d4227862f1eea42bc7bb400581e622642da800500c2411a228c69d0e49018600280611f9e0acc228875f0522070c954876f233a488c25391e504a21b941b48321223e0f32228c7bf045600ac7f540618522070c03a805302e63e4c069802900b21dbc8ce883b0eae479426783f108a202b483082a300c241a42a584db20c9146e069875702a201f407a860908a2146c20887ae8ebf08ac7f545b5913203cc2da8d59019e1d7a724cf0b1722) (ReplayFast.packedGroup 6 0x173c48c82e110f21cbc2e888db073a23bc3aa90f30da2155448745d190a225142d886d705c221e439783990b3a1c3c42889450716056c1bf86b505ea1c944628755073e23ba170c5d10b3a1f4c3f28d5911b6056c1704d5990a22514039807506e248ec1b782e5118a0e641ce88b711de0cf41ca875511ff06cc1f442e187160b841bf90db054e02b40d890f7030e23fc0418d5885c30b841778d889c130e641bf4de79bce159c4874df78b4637926f3c1070aea22326f2c15b0b29377621890ee9bab18440114dcd8b5a14e26e5c5b70b0937263a9917e9b7f0a9c1e14da58ea61c92428c74510a1362618388b69b03043c29f4d618c22183c0114d5d8d9e1c9216bc2c905ad356633e88a49aab0e243924bd98d2a1a4c3554bcd8d2a02b25e5cb33079d06c60d880ac8f7f1efc3924bc382220c523dfc39107161efc477839b11b52d06083853a954f07dc187485190a216bc4a0c8ff0cea2502428c851147f24dc44cc6731281214638686cf0e4a1fbe1cb88a50f9f19dc4a047bf80e601d41c5836f11b51ed617283708f5f0aa43d5c1cb04b11e7e16783e68e6b1cd41bf479b8b461c923acc4e10d57143c056469d822214ea2c3c5150b0d1a161538379078d191637987408c6b014c40a91d922e6477c005849e8b6b01dc26a883a8a2f02fc05644a188aa126e158805c893303348c0431b805a02e4243805c857716a40c5426b8562016a0cdc6cb039a008c307820282930d2409340f38a4a16742e7859280c3051408f403987f600c62a582ba800b03cc00280311fee0184780803902623f1a01cd01f00c23c040a48039016205cc7b34039829201847808fa71cce39940b98f67004e2e443d8902302ea0c6414b822b1fc606fc10380390f6645cc26791f70eee01f402e84bb08ea38820a4c0611bee3c0201cc07300a60a5c0c9917480630014079879b007200c405b80b102923d6c355812f1f0905260a4819b02e63dba0e3c3db0375066e0a4812f1f2105260a48f5502e604bc7c141498522070c0a4817317221ec431a8f72829305240978f4282930a446ee81c70a2d00c60798d59006200e43cd800501e605240cd8f0b007202bc3cd8005025203cc116803d00de123c135869d0f7d09ae0028129007202bc01e806f091e12643cd419b8522070c09482311dea066c5c880d51e2a0d9c12887c30fe21f3c6aa41498522070c0a48231094100c618d826b00623c2a18dc26b1f5e09ac01c80af0f36001409480f31c7e0a841ed81bb1c0a16a42fb85fd0936062418d8f0a89370f6c1508850875305e4392431b87b606ec1508e050e8e05e40568dc90bb20cdc18e426b8f360a440e180f30f5e09ac3d88b9104620c6424d8f1484d703cc01c80af0f360a440e1826b04621ed2135c1c304d500e6002803906360ea40988f9c875300143cd8039063616d41d48b9102623f322dac5b5075116fe31f86450d9516d609480d5023e0c643ac85b489370d9c24d45b582623f3a1d4c12f02623e1218dc0390f360a4400280f3063604bc7c18faf02e608ac7aa879f1f3d0c6e07980390f36001418d87ef07520a840bb81751c0a2e442da43a981e600143cd803906361fbc2df80cb025206ec2fb87b106320ea482345bf81960a4409481bb02e617dc3d883190f560ea634f82910386014c1b38193002209443e087c3244a45e43f8820d23c60ea42df868520f51fbe14881c307b61fba430c6170d95200e36987248b6b032c09483db03761d1c2da47ef87c21fbc823431b819604a418d886105420f6c0dd88031c09218671f831b819604a41f08861063606ea430c3e10386014c43080cb025206ec3ad85f7025e3e4c7cb8f950326135c0084861819604a415181bb0bee04bc7c98f991f2e064c26d801090070a8405684cf0bb236041508d888f5708ac3d54517825e3e4a01cc79b0522070c00280f30072145c7798ef502923c2c779880317223c52401c291031a070c029812906ce004412887c10f8648943f881c30522035475c82a3023e3ca418c820d0d0a0ea20a4cef5031a39240a445178f36001428b80f28f7f3d6c7e08fdb1faa09a46f24517845a0a4411887bf0252031c01d8b4100dd12867c8812d1f9900e63cd8291000a03cc430880300631e6c002812901e608b4868878902e61284018851700723e7c1348f548943032c09483db094121860658291038604a44308ef302920f6c0dd85f71e4a06547244861979a04a406582311c7e0a841ed8e0503761d1c2fd85f71c620624428c38b077e1a7c427c6f50e71200e0b98eef0f3e3be41158f0a8fdf0d9c5ec8e1a8f7f3dbc3cf8fe68a2f0a4428b403185223dcc7f59067006209a40e288510c4218dc82e848d20c11ebe1188ef28f573dcc3cf8fea8f3700146b08efd0f3604c47e24407880e1014365479b9ac23bf4002879b01623d840978d5c8f37401407980051ac23bf40978f8b02e63d843cd8b9120191e6e149879f1c250c6e3cd8da4841301d4149918e829b0e54187401180ea0a4c1b3814c800b03cc00280af0022082478080b701623f1c18d8f668f0f120431b805f0eaf452424f431ba03e399c7328756841303cc0308011800a02bc079831b016e02c41048f9d1eaa00447d78de10eaf0f844274209800a0c6c05880b7012a226407982091eb61d5c28b8f7317223dba3abcf4301a6))) (q (ReplayFast.packedGroup 6 0xe443a483e8a0f71eb43d950778aae15742b18cd8a0d7180c32c9037a06e1c027e6c6391f9941a62d7818a86e716ac29f427786e609da833c4c1214641967188440a0c309b403d505d890e3aea82bc5ad113103d601780f4a0ab43bc829c6c50a7d41363b78058a097090c8424f1b88fa120c78d5047890a12248355045838621da791c29123c921d643a8ad49e3f3c8c23b8f1ea0871b7481fd209221d40ee0ad82f506fd40de3ae8862a06718343144fed8da63fb2818c7531f1919563e9830a8ca3195435c8650a05b16ac44c502988fe413a812c6a10475408e3a28d5ca03f1b5c395501d8ea643ca7f0c1bf1fc1406e1ce913aa0330e2c1e1501787ee128a80ac7d306091286009800709413fbe1c58feea0270d841274dfb85c637ea744c6e91d1140461c881baa01b1a7c11d4ffb9ff6406480a863120353fee7fd90750c6641da7fdc6370c7241f27fbc39f224e3fce1e68ff18ffe21fa725c3971c953fbe2d1815b03093fb61ca90949fd70ebc1c283ea9fcf0d846b24fe58c1a194a7f1c4530012016a7f0c28b10ed1d963b2849e9fbb0bd47ecc38906fd3f562d1818a9fa30fcc23b84529f9f06fc7e6c299093d3f266e681149f8f00ec05e806e9f8b006c01090870a793f06276846c863b1d1418e4fbd8dea1cea2c6c58d02bd3eae1d785db02bd3e761c590949f3315fc0aa4f97832e0a6c97143df87b20f7c1be4f9588161b2a7c9c133024109d614f827503a20962566c397030e2b3415d4f9189d2102c2594f8f8bae35441b487470e1a22dc77087b106621474368854f0a7242c431f86ca9f1b1c441c287248de31a3437887389f17147437d86ca9f0f1d5486a4f858a42110a1a0c3411cc53bae37a83b31dd53e0e30690ee9c8b18a4877804d1c893dd637d854e9ec30bcc08083149ebb008c84380ff0a7516062db85809e530e5c0468280886b109421a80229e4b0e7c1e74f219fea4014337900a9e3b43e418247578eae017278ad0211ee2099481a4d1d8de23472785c38d061d3c160db83ee9e0312748404ef58b5a0e4477a4efd8de6178277cc1f70c513bd63688da49de713549304ef190ca1f4c9274821893a1602373c6e706411f663ec88209ddf147c2cc4eeb8e921cf2773c74b1da13b9687e887a8ed70c843b5886c9dc3175c2ff4edf8b6e160a76ec5250b313b6e36e82e7060e3b665d783209dab1b74173839b22413b4637687069d9f212c43d4943871e250a766c6ed1d931d3c3834ec5808e023a0ebc1d703b21b2a75ec71d0e321c4c17d86cb03b2436a75cc3971c9112a626883f708b64bac2544eb789aa0fdc31c845a9d6718e422c4eaf896612e42d085889cff01dc269883a8183030413a808e8e6700fc03745f39cfe06ec39985f31d5e1bcc73d4eaf878a0a843a886a28be70d8c1ca86d324a617ca43ac87510c537962928de49d5b16a434ec51d0d391cce73f836324a606ec2d483950da61ccc3924e7f837616a436686ed0e9a39fc388838b0e493aae135845291bb23742c14ea78afe128a74dc04902291926324821c9d2b1d343924e7f877e39fc745c0a703753a263a190fe9bb300dc6ec4e85854e02b23c9c5330af10ea60bd83a88bf31214299805b0f2603d2071c0e302bd17ce2fc85f29d0301340114e7f877e0f0415785d71cf71d1c39c4e778dda39ce3a690fe9cdf184c736c6f90d95202614482b910124992733c4d90c621152732c0dd024d1f3e27287ce9cc70bb41ca83109cbf0de412b4e5b8dde0d0c3834e558182023a728d0f90ff9392e2d7808d031528fe43c860710b125162d485fe92870b3c1f7492f86ba346a492c105062124660f7830e921f042c1a88310918b1d3c39248518b4a1c923f7c5a50a711efe377912c8b1314942ca4449885e43ba170c449125e16a417089430e9a1fbc49286cd10a2251403980770e0643fc48c86b70dde14642de88c50b1220bc3f587be88930b844a18449121e1d2c17089430e06154448c44498b5a28fc2248e37886238ce29c89418d8a43ba47bc2a707891fbe3f785a30e1e0b844a188a58d9a392a224c2e112861d2c22447cf880611b2224c8f7089238cc2d6890e889323dc71b87cf114a0e5c22482e112861b3429c86c10e4911264a08449121e10dc51f488d811a0a12224c8f71ca20b844a1874d111910fe21f801b089139462b2892e9c971d2c3924e498186023a722c3fd088138fe87f86b90c5138de487888d85c2250c2a989190ada1bb488e888c9c6715942d4892e9c63167c28f853a85c30b8451f4e2d8b7a1622715c39d06dd38860fe831491b71684046815b03110b8617088f711b615c44974e1b8ea60b6c35142e191b624bc17085670ab6243c48c8e138862379e28e853c9b1310c42a048db8a12236a6acc06d028924de171839f0641236e46d88f691df1b1431490ef009a0ffc22048db85c215ac2af890f123222de2d288998a3a14ea30fc4370c550b860738de7125e0b844928899116e187c46d8d59103f1f9c87c82408c3f16a4388838b0c3e243c36885d08c3f21444a286d700e601dc2c38515105643e4433881f06161c0429a81dd0c3e103c316893691330444082890f0ade2232170c2e10a3e14944878555123117463a8872485c3379c497859d0e1e039c1708595113224dc367875102d61c92170c59d0e1e21444a286d70b62) (q (ReplayFast.packedGroup 6 0x14b42048255239a355425987510152008c04481890206061a913c3890b4216048b2521d83e609f290cc515206d47f63398d28a3f3155467c51e38ce62c226aac7111aa947468438538a39f1c3437986ca8caf1bdc32b5195871e47428c3d0870a7214ec1fe909d81fe008a3ebc5ab0fad3c7678e8c650aee27fa78ec5710aea270a6c0c0fb004534c600f84b899db16e46764ccf87fa14e2666c5ab08723602425c5710abe33e241cc743234d1f5e21b85388f6b007400f825f015612e2354c1470f6917be00f801b0229160684e926d241a02341cb90e5047e125490e91e30a0617bc3548839243216048ca87d70ce646c46718cd3073a1b5c2db83a721c61cba2c0cce90b02333a41cd219244e333467346a9a432461a2f7d09d24da140c90e920d21ca34c478e85ef243208fc24a925d0d5214542b38673179e212c93045efa43212542818d31243a478c2f78673244e34a441c8d3e90970b9442545efa432489c2f74f1d8a0634c478e85670ce6486458c4f1d8a0634c43399219244e2c82698d1f923c6487411f8f1d220634c436b85670ade2f448e78a030aaa0b941d38cf90fce046c3ef832116e5440e2b38c1e9e3b478c90e925b072e02348f18f1d047e1254938922717ba34bc1ce91fd22060e9a938d2271a89496e9138c2a9e3b08fc5e48c191a420b941ce836b0fce496c78e51f9a44e140c8fc51e3811a0e5c2d782d50ea613d414284b923c6007c1f581ab1d3649be0af81888a0314040564e958d9a3a52936c253246549ae2b884ff188949862818d250aaa33d437b90a78a9e1b1429490a6a4bb19cc2b385031a5533363398ce0907330942db91fd105a21f46ef8b790ad21544506811b1a051f5e3398ccc8d5319cc2b38d0e8bdf19cc68b458199be16bc8d885810a06335a2c0c5b724ba372c2c081470d5206240c380e703320c1c3eb88390bdd4976415882d10ce21f456a8ddf0cb22d949218ce49a63159c698525b83ba49661688284a4a31b8c1cf872ca49b1b74380524384321942920c1a9022948f60738147031148e620584b8a3f347e45855237819a061a919c4f525fd48b63a48738a06f181c36c9036a22b44541d3484b8c0e1b7c4255101873a2b5488083a6a453440c2c352278e964834351829d260d44de120913715a9487690691e5054e097c010921b89ea12e2906c4e90552483290cd20f04be02ac25c921188160ff4877520f83b2072c314520d84be008425c51c9a39221ea905c5670ad631a2903c6c50d72153a902d1170e59480e2178f82a1f7181c87d520190ca1c0265fc5b70b7232fa8d0c569234147fe2ad8571187d47f628a8580a3f714a436551f99636159c59151f59a5e16dc68f51f38ce630728f8c6ad0e4947be3398b18a1ab119486a51e3872e0a9c12f80ad0396463e1698284918b1b34462509d895a12bc8c7909ca32b19cc5db509d811a0e5c2d0870f0312061c2ca80db0d6642748e6875123c64654081c1030375478e1cb91e30045463e25784ad11b602341cb815923c6097c011829d231d47a63da9115249d47963a2873ea3c7072c16b828491b702341cb85a102b6236c6e981870b2a036c7c9484b9096478630386810ce1475e1ce8bd6a3a7072c31551d1859e0a128e7cbd1073a34c28e6c38f1b49472e21d81ff0c5547264338ad49097212c42451c78cba34928e2c39d242d470e0f9862ca38315942b38c72a37b15942b38c7ca37707cc31451b983e60a128dac673142946c660391af8ce630228d6c67318ad46ae34f864ea34f1ba439e51a38aca159c2a88c58a34315942a889bea333156c4ee5195819e463e0f88284a31b334c3398cd6a313438c3965187961219cc58551858aca159c579517f8ace15a44bd4acd8b522b32104c193041100460c98010a2ef13a47575061817641828a2c0b7238d21a605c8868838f032c0e340f581a603d2823c47f208d3e660ca8f989f171b447c55123835a2512759c4d91d65448615092e69dc31d1c7704e2d8a3238b246dc38b11b5217e149885e90bb02ec42e485b89aa216a7c7c0cd0295215e0cb885690ab009c42a4de98b3e4482492c395124937963a989429bc71bcc7c7490f871a243a324c2ad0c91377e1cf91269ba7168c6f24dcf80e61c3c03b8de321ca377c03a8dd32246373c97c8de90d7e1adc8a250f18e9243c2874c2ef21d109de1538276a2eb1d347684341820a0d02378c7450de144163a19104a1230a94848515ba2b645b40475171a2be23628b6c019003645a612c80ab0965459e31c84a0a2cb056c8b0c5950d92436a8afc07300ea1ed28adc0a70152096401084b2a2af13bc8aac2a90159451631c865705c145066e58926a243056c863511d85ea0cea87ecf750f6143e63759106a1e30ecc7de50e9870e0df2755d239000600347554e118de638422f9c3d90be54386177838706fd437e1f984569b5304946d481448ecb098c15f44a189421d9286ec4ef0e6e179286ac6f30a4a176c2a750cf8e8e1cf22c6c5a50a750396072858ca19b02f43cc50c78a3e1652861c6cb1ad2430630a8022a17b0fec6ff41d183a243c27d5c379054e0ca406e8127077e1a140af85251f561bcc2a7484f8786213c1df50b589ce163c2f250af81ba48aa856c5a9072e17423dcc0d5064a1ee2853c6510c9a0ce437b8126a103072410e507d8356) (ReplayFast.packedGroup 6 0x1b3c3888103099a022c877862d0d8a1b1c35c819aa6af13842f3534b89ce179a8ffd357234647fc9a5537f939e0df29abd38326fe4d5a9c1ccc119b2157c621537f8aaa15ac628537588d619429abcc6b0aa633ea9a5ccc70ab2312a6f4d0ef143b1844307936683db1c441c585ad114a4d2c21e842b071628741778111062a07b49b34a1d9bd24d2c218843726fe44649ba9357143a15c42b9897aa6af4d5c581537f9bd24d2c218843726fe4dd29c0d0e7241e436a50ec67d14394dfe9bf85710ab22c529bfcaf326fb156c574537b89ce13a4960537983ee0c529bbd37712d6157457453778ae615644b8537595fa19d458d5371a6e225cc2b18b0ea6e70fa411583eaa6e315d42ad8970a6df0e2c8738185031200640d7808ea6db273c1bf536b92ca157455153698aea156c2b889bea6cf0e2c4e7802302ae439a9b2d3650ac615dc62853659382157c4f64de98e220e2c2d690231bd14d8e05485e0939f0bec17e8022893b27cc24e89cea6c306140c480bf0375486e90d84cca6bf0a7412c535d85521cea8b6c749075e1cf26f4c5ad22da147c6f4815b0b32139c29c843726b70ff42595359a6b219d433b8a8aa6b32b1c33e8cbaa2db45b42d6838b0e224d2c21b843126b222949535359a57a19d49abc55b0aea15c4619911913754af62ba8571266e44644e352a7a57a4a9a9a1c5ad26854d560d783eaa5c7041c97153538df20864306864ea69716b47195349955219f464e4ff39fe61cb2966d0ef259a18b28b6d34b22da4d249a8c6770cea2a029a7c6530c9e13b4235516d860245b29a4c30115664d248b6c43722da16b41c586cf0e2210dc266808b21de18b436286b910a6055c0cd534ba6964d3627385e4a6970c046674f9d8d9e3e728b4c2f507720dfa8b2c2f507720df20aec5a322ca05748b453498cfa329a98ac3fd096d4b063a192c0999f333c98a92f2a68f19e45ad5345992e19e46804ccf82064c546675343820e15029a0c6791a4d4cfe33e8a74a67b2ff433e8a64a677329c33e8ab2a67310dc87753378ab615c462b53358cf6299298ec71126394cce30890ee99db16dc6764ccf8b56137425c8409199d4cc61cf9254a65f0a7c351532d844e1942995c6f90c2a1b2a994c5bd0b6e33ea993c06f0479439e86d90e706fd4c9636885ab20614c8e3a28f9ca0ab041c82a5321a232314a98fc5ab086e38ca98ec2f51f154c6e2de8cf4a633157c67a531781ce443a98acde902054c4e30881e70c514c4628f859f0a714c3e37b86ca995f0d2465753018ce630925acc67516b14a9637c90c2a54319d464a526b8b3e147c2c0c04d009214fa081c10325721602415c5b7105621ec6e58e09a276051c7044581a54249ac66f85810cf62a52935c10325724a94980926b0e961b342d78d54a61b0d7416d8234a6171b3438882f50dde1b2a8e9d1d304b14a9695092a4a603040c97947698ed21c02935c10325724c04339926a9bf70e7c6fd526ba5423224670926b19a50f4615983d0a60b20dc40a52e38356062a950c103260a4a8296dd3091a294a8698092db0206160495c92a0a3a718448e952a1a5c6159c95045818206160497953098cf23272983c5671a4d4b6e96d8103260b1d2c36692f31f3b1c447ce52db82064bf496d530182064bf628192f2a5f3013422252f389ba12d296dc10325724b6a978c5af2061288633b8a20a5db1a0436f872a995f086465752dba5da4b6c2b3867325852aae33b8aaaa5df19d457d52ed8b024a3c2b38ca2a5cb19d464d45818b020b4479452e3958a19ec69d52b9a4224ae296fc56716e14b6e33992c4957f19dc55f4cb38ce619d465952d98d5a1ac432652d79086205296ac60705c61b943ae52d18cee33a2967cc0914b319dc52c4dd58c5a18a421d8dd495232a44952867b19bd2a4654892418ce62a520aec38b0b420574256815b22ca165436286c910a60dfc315843b24814b363638852a597351433b8ac8a59318040ee8628a58f1bb4895516d8d8e43ba081d16d02064b1a95ac71125694b1e25685a102ba056c8b285950d920e2c1bf82a704b20064920d2411d094ad61c5815b25694906042818724820622962c67715794b0e33b8aae944f4b0c513867b163d0f460cc83d082a70b740a952c38ce619dc51252c18dd21ce293dc6d924f545b68b69164a57f0b8c18251078d7a441a8b2c5a3071645927cac4091f294af633a867715114aee2aa856719e94ade33b8675143d45a68b4915b0716056c6e981871f26062295ac5950d661c92952c6730cee2a428b6c10322d245b4543d2a5150d32be37c911c950f32bc33d8679150d32be55d867d195d4ace35d8594a54f2b1433e8cb8a54b19d4339867715054a8669392278cf62aca8b4c01d003e45a28b6d16d2422483c0114b01944e19f45804103a44e040a944c2e325112fc633a8bf0991319d43398c88a5370b4413e5299856609f294bc67517ed4876168921ca52b328c6938679194d328e33a867319454a469308d3aa51f19d43398cb0a51b19d43398bf8a51307741825281a42212ca93fc6810e590576296815d0b2949f626e84b2a4f71964380527787721bd439e4aff95fe19d458f52738cf23232938cc890cea337a930c6791971497637b864ca4b7100c27284b2a39b33e48b0c67319e9040e1c487110b46056c2ca91610d66)))) (q (q (ReplayFast.packedGroup 6 0x4fb6662856313c94fae9f5856b0aaa29b29f5ca8d0abe29aa9f4d3e90ad6155462b53e99892157c66253e797c6157c60153e3a7c627cc2a989c6a7cb1bdc32753e38ada155c62b53e1998a27942b08c48a7bf331c4f3856118954f764e4855313e92a8e54b8aa30aae25929edc6bb0a714f6605383c48ee716a41c58772a7af13ec35553d584761ccc11a47738e221dca9e9c34f1b91200e0818751071616a43888802a79310649e453d18bae1bc29e6c5cf1ba54f2620b8c3aa6bb0eec34a873aa5db1d1c5ec87388a0b0eec9ae837c89e7141427980aca58716b429d522793fe442e2b18cf48207489c08192c3244e4bb4081910b1a76159c2ad857519be340488c8a0aa223156c9e6510ba2164f2491381032222446433b857512bd44469e49227020619dc88853cf8aea2782885d3c9244e040c33b910aa79b15d44f753cb8ab6330a9e4c103244e4bb496253c78cf229fa57dc67915f54f1633c8a8aa7871d4c16f83eea7031bdc36590c18c264302109c615042533f62aa8cfca44f4e0491353c182b60dfa9c0d3810ab615d42b386730cf62a844b191191529430e37b90c29c1325e488c8b0a8b0714544328863105242247048582a77f1b442d69030a77b0d14923c753248d4eee0f281f500454ede37c82190c26117c3295381a5da040c9c0939ea75f0d6c6e453a18cee308a9cfcabd0cee34ea9cac7450d1a1bc49c5cdf30d454de633d9378a70319ec97693798ce62b128b4c38b22d2056c3a283b90dea49dc39d86930bc1490633d92408fb315bc2aa89ec8a6b1f6429a536fa6aa02b29a5cbaf060d4b0e9618d26a44f19cc91348dd8f1a20d42e245198dc214642de88dd0e5d4d260459068963f0b8c0778306944b289433b8b1e957f2afc69e533f828e0612976c103275e2a1a966c5ad0ebd4ade1b0912ca4eb377c88b92bea3a716dc2dc89eaa39f4d2c2cc51a3869a1c1a89ed1251ca339441835107885a4d0a280c4f10a013bbe2d6815b1ddd3b261ab8d649c23101c2394aa7830a061c51fc043022907b651f8c3f0aba26f2081c7110716040c2d18aa703d937a67648c510aae2702553c10302b60e2c177938083db22949d0410387161c440f69395020528762b98c4a820728740818b00943b1c441c581ed20460bbc9c0816d26f1149e3a48e110bc21cfa1a9c527239d07b60f686fd274228741a9492586aa24920f6c35302062a9c0f68a1d163507b61a981ed085e4e2c6f441ed954e4a9c1a981ed02061d2c3818a1d161615445894f9d86a22492553c35309fe4a9c08192b707160bbc5534a1d87160bbc1008a1d259a43bc7ce8628a1f7139c25a4aa786ae2a9a7cec15724e90d7e29386ca86a70d7c1a993a107160bbc9c081570402287487786290852427a1a9c353267531e68b1880e86a707b49cd835f237a4d241c581ed06be4e84177820123a6055c0a3871126b216dc76f882d10fa4bb42b28c7906a6468a63cc56718f10d4e30686cf0dee1b2c293835286bf0e2c38893ad267607b49cd835f0aca29a433b8c3886bf0d7c25d933a9d93154c2b689ec86bf12ec0f6835f273528fe2ac857313b90d7e2b28675267d0d4e220909f0c5508060868201062905763a78353217d040e0f6838b06024e8451f874f1f3a040c0ad85a302ba0d7c873936f00320074883811486bf168c0ad838b0d921af417e85991d92139c1af84b30036045405f4103a1f607b418093a1147e1d3c7ce8103227a1c0c33e939b0aa22a8289ec67521f707b418093a1147e040c89e874f1f3a43ec6468703276d441e1af8d1aa1f71d3c7ce838b220e051c5b7834726b24d249cd939f0cee3b7c28a86e305c643ec54253b9808e062251fca3f1d124e829dbc551192d28fe9d0838b0e2228fc9dac5a311494ece21a90ee947f4e845b7871107164e8445285af2766040c0f6913126b24d249cd939f0cea19dc2db851505c61b8c52b8a85147e377a9d9c103274207b41c58711114a16bc898935926924e6c99e939f0a2a16dc17186e31bbe21e43e9885925924afa47bd0db11ee0dfa9d8c6df18a9441e88393808207040c99d53af87161c449d6c5af11494eae27384b2a3a7436c1bf82a723a505760ad85a302ba165a31dc86b107e18ea92ec60d24b94b369c092cd05f60bf421a53a182064e8495342138426194a9d0c1032742159c99d53a98c1a18aa92ec46524b94e9e37c84650ca54e961ad8144a7471bcc8b6507d86b641f29d0c1ed27354e7e9cf867d0cea28ea9cfcb5b273b19dc517539ba73619f433a8a94a737323433b8a7a96034adc58040bf830a062405f808ea3a7474c12c9399803200842205351808208da736c6cf0c1a39b29a4d3490cea19dc53f4edf8a2a3b7a99dd35126754e5e0fc862c8207040c388838b272b16bc8115393885218aa9c4d38927054e462b3856b0ade27029c7c57119a94e36872854ea71716bc00d808b0876486a9c4c5690ada31aa9b3ccdb0ae231325baccdb0aea27a2555cb750aca2d42429caab1a3d040e1c5810326ce4e24314885305ea16bc1c584c903121ec40c353898d8e18448735387a70e30129b3c103087610a40ab8dd503ce4d9a8c2d18515e62c742b28b0ca30b4e248c2857115cd4e26575856b160d4e1e2b88be2a70b2d842b58b4aa70728144e4856513cd040e1c592cd03da056c85581570b5e) (q (ReplayFast.packedGroup 6 0x8ec11e81c9055a189417f86990c8f191c3655359872206cc15d430b9c4e1d44a1c8d790d4619fca4985a921d623bc367947f035a1c5c2ff85b12896039c02584410042183c17f86290d96077436a93590e5621e43e9830b1601512e0d687510b5217fc875818102be173c093543d8b6217faa1cce2705961d44a0c84fb036150662d4940b8cd617fa861c1ad0eb217fa4bfc39d12fd389e87594932186389c3cb940b28aa1c74a0c80a91af21fcca1c9487030e057ca2f811b26ad5066713940b218623bc762941928731e5ca2a871d0e261b3ca1e86290d8e1ae42268041009608f40c583492909502e713949305ba3b14a054797a066183410c949503f21e5aa05c2dd11de506416582dd05b643ac47786cf0c521afc36386b9089a012ca4b80ad289650e2713d0c321d623bca4986cf281650f41e08e2703ba18940f38e4505fe01fc36586d5293346145f691d3175e2aaa713c6cf287a40cc31486bf0d8e1ae4308844d28aa011c020804b0e3a08f411b818b06c608740d48e26a87b0e443a9941b035e030ca2b540b85660b6ca4c949305ba3b1416d82cb056643ac47786cf206618a435f86c70d72183c308844d043a0104025823906c61ae48ff8bed23a62aaca1e8ff70b62502409d940aa8974e24a0484dd0a21430e477871b0e2a430ca259455206618347368219292a07e41fd9414a897430c47782dd289650660fc93892831525637c8652a83350648ff544b85ba3b148619493292a512c2889411292f046c8ff50c3a9261c5438d90eb11de1b3ca4b9455206607e40f382ff218647faa4bd493292a0acca4b84410c1e18a4a4cc1dd1bf746145f691d31bf62aaaa4bc2dd1d8a0b2c00c81f9008240cc10e8239292652541b1813b28955256391871b05b6506c05381af07de484c1f554938d9e4e16a3581028fab0e7c93a82e30bda1f52555d3851555524628f852302bd523e30881eb0c51523659294890c9d522e06d8188a41f483c12f54898d22097aa43c18b030e035c74d5485a8221fcaa1cd41128154ca602581149a230be40af4ccba652332c6884c2fa87230baa41c25f2903029c713547f8ea206b4a2b547d896a01fa9b6c02302ae4db21afc6fb06bd51ee08381ad0bfe0604072853aa8f31a443265205873a481492754778aea321aa3ac04b02d611041ff859882cb173ca3881650bfd4f9e9f394738aaa15ac5f254718b9e16229b5d36b156951be33a8a56a8db4bcc03f546b8e2251a61c585d0a8cf041c718546584c60f32a31c67d0cee2eaa521ca4f0cea290aa30c263074d4ae633e867717f9484695c92112756517e477940928bb1374940545b8e3a1a8aa01c1592805516614e825aa6eb4f949ba5457a4c61c92a2ad41b28421a8aa29c04d21dd51461778310a89f037408f5263a4c6061aa26c3fd00452e565ca8b990ad62ed25cac5671729512e2d785a30c5218b430790eb0882012ca055449933e511e2b38998a88b0a9c12f54438cde0932969d2d300fd510620484b0a70b4e142b88b4a8fab1f54182543f8a063922a1ec7cf2756153aa15c2af0d312b26a158ac8a8771b8c49b543997c20e6c5bf5437873a0f3a8eac0ab08da4752a19c5a30a5a0564a199435a7561662a19c5a30b2a05640114bafa57e2ebc49b4b4b968e2d2c2b38b50a837506c35154078486501a9b4cc7d0cea30ea5a1c6f9282a1b2a59acb3516852c9e1ce8b26a6cb4da49b24b958ae22e52a18cc0b073a2eeaa17c0e10d9550b605383c2a85735141218be0a3f71bec8fd54298c521b1c3078611062a509e07e8022a84b29bc2b38a6aa8470bc41798022a82b0bdca0a4d79808e35e22b2ca77156a159454b5421814e02a434c541f8a4a5022a0ed3f51439506e2718510a8331bec22083fb0a9d505617c8022a713138428853838d46451e8a3807e99e333c44de8575188533c62b7856713812e3e2d6851f0b3205a47184b43971e0e945a14ccb8b7233c265fccbf199528769c49383143a33629efc3c306754d9e1ce872f21c60dba7b0cf61062a0bc401149b7a7be26da294c6fb0a520be43654f5d8b5a3d722e8c5a90ba1474ea0a91d326cd505e0828316a70f3dd437d8c218d920cea595c39d073e2caa555caab16cd2ca62b38b2897db4e1c5f68c0b0aca30829c3d3870ad6159c5f35415990233ac2b28d32a3a715ac2b38c6ca3430e741b549a78736269a665ccc10b7a332a4fcd1d313f216f44f641eda34207b24fbc9fd0b6627da755c0551d552ce65c283a516712cd61cf839d1669504e3ef887a9d2b16a474a40d981b2036c3655411815206eaa07c1a9015950362d784cca817057c0c054098b46164aa03d24f073a4452778cef115a950160d880ad01062b32a01c52d0b2947268e4901ea803020c14053ff875a02b29fec9fd0ada318a9f6d3fd27da15b42a989f6a7fb33244f4856118994fe69fe93f90ada154c4d653fd98062f8c2b089aa936f26dc60553dfa7be15549ef856f13594fee2aa85630cea27329fcc9a90aae2f929f6cc5b0aae272a9f1c52b09654f869f685550ade27ca9efcc030ac626aa9eed3e327c130569ef93dd0ada155c62c49b7982a155c4db53f78a06040a9fad3f50ad615bc4a953f594d615dc4ab53f3a7e615ac2b789c6a7e731242bb89e4a7e315ac2bb89dca7df4fbc2aa856f12b14fbe546856312ad) (ReplayFast.packedGroup 6 0x39dc540824f1df2287c1b0834b06ba25545178a5705c63a24545839f227a039c077905714f51b5612786d514f60d842ab89548dab093c77c8a1f29d62a043a690ff1d121aec36a86ef1516163451780e705c60d7452b934b126d53ae1278ef9143e3a245459131145e0b8c1ae8a57073e52c2a6dc2cb05ba089485fc0ad0d1e193a77ccef915121d2c77c8a8906ae42fa0d0c35703ee536c187871d034218a2a6dc6c70c513be677c8a850cb219745418a6903ee42cc31484310d8e29ec2b7895506aa536aa74d423004603e418854e78ca2123c11d54e5870e0c52a71c5670a122a0277ccef9150d538630984670ca5537e2b78a7aa9bb042c29e54db83ee4c4c85986290626100402580f9004553660888e62a9af1b64340872aa9ab1b142ca859908164eaaa69cecf0e5d4ed638793b4a7df04447184aa3954625742b38956956b2a5c55a856912c92a8e2ba856f151d20ce9f78aa28b8b17140a8919b106550865e783a516e144ce1c694d2a14b0b6c3a990330d4618b4271869928420ab411a823706b60104852433d867a44caa69c33d030553461c782d50ea60faa9c6d0cb2719533e2ed941e975f1b8c5d7504f8c7218cc8274ee58dc63b948935291a51e4a42a66c4992997137c2a754c984a6040a970c05125c11e5e01480d3016e05443cb805aa98f135c7e854c581924602a61c2a50159530626883f708a552fe2458038a97b034c0c681508823121425e84108bf317b40c8914487bb00a42fc43d587ba0f5439254bb87e611dc299841aa95352a43fd50c78b3e431aa5cc749296f0e44a5ac6d1222552ce05c805ca9631b847729254a95f445c12047358d7a1aec0ad8df707161cd2a56c15b07160dfaa55c4d9037e19b2a54c7e5294f0b941b654a58b5614e2a51c5b70b0552862cf8724a93f1d147de549d8ea60b543515471a0a618aa830c02f20c14d763a2935ca81b0234a065417872a505a9e9c38d27a508061ca8200a0471c3481151238e9a448a8d3c743234d51462ce9470a807168ca0151a3870e51427c9c0d51f25378e2d28de29de71bbc3a691a2848f01dc77941db848e076a336c6390cda3f32a4dc03f22510b1e16982c70159469e3748739055e469aa4cc03d00dd24661c98918a90b085c327547f8d3e1cfa9cad3951a3951d68779313086951561c98724a897012c220543f819a48d2a1cc2af019a02b25e5cbcb0e01501e3a3870d0e492f363498bcc895b12b42c9532785464b9a908c3b50159394672894369df3183477c520ba41631242b88cd6a40f16dc893518f8106463a8eac04700960602185c30b20ab0e540fb86290d8e0804a14430b83360c2c6fdc397011a07cc92c430b8336140c0cd843b0b5e4c4c18584371bf50c2e0cd9439087616bc989830b1f0618b487781dd0c1e146c82a91d500464d5ca0151d58d721b142a780230b620474a1f5055833616bc1858f8321de183c82a94390876486c04291ff262643bc30780230a361ae4362862d23aa481c08e90810cd64842185d055033650e421d85af262610a401194070d8a1834312830b264e500c0ac8599095a04742f353278d721b14011944b23fd0c2e1b1830b014e0b2c993544ba3aa0474185c363043a0c2c16e8234a87f46145f691d324ea2aaaa03c62903ba41540cd81032872501aa0ec0b9289547eea0a91faa80f46145f691d3143a50749f99407172941560cd85af287e10dc82a543fa87e43bc3079313033610ec011811923fd50fea1f91fea897134c104543f833610ec9898429089910ee21d9396a87316bc36783910ea6386c84b872521de132426092631f1e01fa226c1190045066e98986cf03360e5c0f982d10c5a18a414286bf0d8e1ae430780471eba1132a0cc6f904324d3aa05c0bd011d4fee307842b21dd4fe61c881b31b914fb631686290c1e11029eed3131eb9066e0cd918b0b5a4c4c6fd819b1683462c9898b40a31710f49cb4e27a31601fa6fdd0ef0d8a183c84e853e968310ac7ae430b86c601bc11c41c98b5a2d020cdc6cf11de07249cb8f830c5a43bc35f86c70d720c2c7138dfb0ea21a8c27d8699285608540cd91b7023a4f7460a93fb28be4f7e4ee8577187d290ea318a429bf707249cb8f830616392436788ef0c5a43bc71386bf1bf6515438d871d292e5214a434e278d7e37ec35c86c703ba389c3a886a3284213eca1f8699055a066c90881ad01ee03740c0521186c64f52713d1d315561b8ca4c4dfb87221d4c2e894548617072487786b90d8e18b4a4982db0596087c11593df039243bc4778f830c5a077430782b305b637ec3a8830b05961ae4a0c8e2727ba305433b93f49c4f146c2fb854e8f2f466c3b8430b839218b4115821f05960b6c87786b90d8e524c9ef81c90c5a0b2c16d82b303ba37ec2d48751035a502a0e4c6cf21d6389c2d487512872484435184fb03921e5ca15807f0ba20c2c025811502ea51d42ff811b0bd10c2e71386cf292650e4908875109f61a8c0e48797285601fc2e883910d3208548588d7921d623bca258789046e077418585f71eea4f7460a93f927da4fd49fd945f160a501c5d8545f8ade15ac4df430b8b5206042ff815f0b9e0c2aa25c11b06154fae2b5855518b50c2e95393e90cee4faa0e4ce270ea250e46bc84fb0d46524c90890eb11de1b3c18593290f124d641e0836300fe))) (q (ReplayFast.packedGroup 6 0x31f479486770ac9284635686b50e421c6436686d10d66153c08d8b51015a0b2c3518bcd0d220aa415791d321620df475283a517411e1e2bb865f13c1187636686d312f615b457940eb962a03ac66a82870156029c1918c8b0d5a1ad439087190d9a1b4428482cb0d4619fc5e682a9055e0ab41be8a810b6218743c38a111bb633ac5b39431068a0cea6edc6cd0da615a40778b1c94231b3c36686d10da6279c4bd8a11141a28644d285310c061b7c39582e51d9d1e1e71e8e5903863a9424587891d52359c09780290f0d187636786cd0da214cc30e8ce095031ad4390837d0e321a8c5e684ff0a121c7c35686b30a9e123c245925b0b26457470781bb1502047c0688ddb1ace3a9473a812f01720f726edcb670a6639040298dda96cf1b343688b6719d60e945dd4ddb9ad63b0c73c8e5d1d7e50746ed4e0f81ce542a66ac50d0dc9322e3678c8b0a1215bc2b3875d0cb227fa645c6cf0da214244f18659279e334a4f1ccd50aea278a3aec5670ade2802372c4f901590c8e36786b10d5a1b4435984650c9a194c2a78219055a13bc08f8017003e02b403584930a02111a075cb150d621ab4a4280eb08ca51e2075c6cf0d9a03ac1918d3709fe19e465b43238d9e1b34368850909fe537c191867919150c8e2b380f18cf23292075cb150236521403684750d9a508407880eb09fe19e45ae40eb88ea01b4a4280f10d9a1b4c07584ff0cf22c0a075c0e700da383c3728475290a2c5408d80f10c061ad439086cd0da20b8c75080eb1aae18cc6bf82a9055e4a241be8d670fa21d742988c0b07362eea075c0e700da383c09484750052017c3ba88270af614c407583229d431c647504e0f83564e92191c06d290a1c641918e0f1c723a86156932e9c1f0814319823b05463a82191c2e30dca11d40369485162a046c07886030eba21643e887dd1c1e0c8a765c48b1ad5383e0368129040a18dc319813b1c1e4a246bf8ed7016e0f742458ecaa5131b3436992889c1f1b343698e0f25130a8c944951c908b1a5435140f1962a1b3c36686d10da6338459080f1014e04a436786b50e421c64366866705962114351877905520abc5e6805f02360df469f8d6716f20e945eb54218d5a1acc32c95350ace54cca98854f023616c428480a70d9e1ad4390871916e20b2c17186a305520abc5e6837d1a56508477255358d9e1b4427f9270aa67029c36786b50e421c6429985670a120b2c24586a31d220aa41578bcd06923a941be94211a5554c636786d30a122c62a42cb15226a342635686b308c213842a74b158d9a1b443699485162a331c07789f51a121b343678d0309fe19e464c552f8596085411d4d098d9a1b3c681871f0d621ab438c86d123fe31640d6865b0bfe34243ac82170d22193aa42c6cf0d9a1b44a97856b290a47fc62985030cf230caa42d52f0ade159ca9894850a1227b2a42c1ad0d9e1ac43568cf50cb206a467b84f92a56521405655318ace039c28487d900da542c0a283491cc954be36786d11986197c61f86d10d9e330c27f8679190554b62b789eeaa571a44a1f55298d221a8aa5dc71f0d621ab438c85ff0eb2152ca3c49f9806e52ea4fbc9f913ee281a882c743220a1a8aa93c34f248d54961ae879ea5330e6c84283cd047e4a62889c6d1072e444aa91c0d90045198e00c8662aa4307f48194d498e863522a8fc0e7113147ee8fd8022a64f13bc993551d846a08dc0368362aa371494a204ffd852a0a441448ffca5634ac495454a18da21c3ca505105a58237cc882501f8b6e407aa8cc723050147462d691d0a81700eca055517808a3922a8ad2d307fa01faa89c8b70b4a5446025853886d70e94173836aaa1f130c0218e4881b7035c06d859483070cfc0c1550d855250faa85c7210e3e06127d4c2970415308635d8c20985301d40398fa897171bdc10994e100452cfe6148b8b074a2cfa8b3c4d922cd5426154825e88e3137c2385507868a086411a55058e92484439e55038b561502792cff11e4919b60e184d90cd906960d287a90f995406013807aa9ff0e440c354fd8b4a17fa15cc26505120ae2958d2b1057153ee24590bca9f3009c02d54f781c2049a9adc4dd26b553d6173836ca9e7469442e4f4d80ea01cc7a654f18c4a295a404c1c104c62022408cf391e66204479b42ff8042007c17f8d68a9df0a2416054ed81ba0482a75c03d0229538e06281baa9bf349466e85671a6d4d2e272840308e53f3e3198fcf0f76211433053058c6a1154006c00d002621da7e4c3fd27553be698286869b030e3c167827c95173f1c1194a858b3a174c2ca4a8381aa048a540c345067608ec1d882d9015929f605c8d7100b9287e2d685408dab06cc1b1424b809a092c101445d83560e449d7419b833629f436a8a890ab62a042af850914d1066e22e8ef90daa2a24534865f1506197454293950335117636a8a89143e2a1432c8a830a122a0422e8e130ace29ea22ecfc91516117436a8a89143e2a1432c8a8326264d2c53d918b1b014d2e36a94e315113f2636a8a89143e2a1432c8a8312aa537c36a8a890a3a10c43f7857515012a2e36a8a89143e2a1432c8a8326263be45458955269629ec28e8431231614f406a8fc8a6971b542b78a88951701b424981190869287e50f8a8694af01341014a1f8daa2a247c1843129c629ea36ac6d514fa) (q (ReplayFast.packedGroup 6 0x1d7a754c5a51b1139467928dde9c1f0b443514ddb8d7a1b1c3264d6785ca39425b3c237206608725a8c2631e712cfe79986211e7d2c762f38b158b3a1662586c38f0f3d2b9e10c86530d8e0cea508c1ef282d27b62d5843720a6187a163c397058d12be21384af0999255e388870f17911bfe1c981ef04f9188e06287328c3b20f480a86a70c450f8e36e9209257d0c8e31186a706090c0e4068822858f0b1c9b7406587c6019437f861d01de28442b389ed0ace15ac07785310a661b3c368830315ce0c8c4ab8cf095cf15ac3ae850913890c0e367830313fe1b3c28489c293db27b4284945e85630ac4a604a118d9a1b3c8da8a0c92af140c21f8ec6926f19e44ed461d8d9a1b4c8bf89370c3a142458e49378da61b348bf856b0ade2c544b543e38dfe1b3436886d307c625bc58685750aee2b9a1f1c6ff00ca1ad439087190d9a1b441f185eb12ae2844096812f0ae615d462589370a1a1a8c74e8e0b1af6052ca718eb52a1a0d141be8b6694230f8c37f86cf0d9a1b444f089e70ae226f427f8a1092af0f8c37f80650d9e1b441688b3f13c219ec4ab4b3f85a217ac36786cd0da204bc2ba8ce1156a077c6bd822d1c5d24de38c8e0b0d461a54a1f43e38da21b3c1f18cd30dfe1b3466c89df0aee33c433c84ff190d0f8e37f850916a22cfc1f186cd0da2279c36789e10dab19cc9f943e38dfe019407386b50e421b34368812d025e24dc67583e31f8e358c6a786d5068a058c194837f2862359a1f1c71f0e4206241f18319289d24de097806501ce1b442bb8c4d0dae2b5443187db1bb64d641f1893717c5376e36886cf188a19ec535808d0cf230c25a8c6cd0da24f7c66343e39d3a35ec118822f04523a1c7178da707c6393236ac6cd0da6358c36a8d4e967f1c7c1b4c3691aa23e3c7704b2b836617fa573cae70a122c1a58ac50912e50c0e30186d90e0241ac4328303107a188a508c67913991bfe3908a11036e142437f41b7836e4eba37fca110e3e1c6458a8b2b14221bfc07385cf035a4574a8546ff96562d4450886ff0d9e1ad4390837d167e175405682530a062a1a595cb511656284435a872106fe1c8435a871f0d5a1c640d6815b0bfe13ec3ac85050bd12cae508871f0e322cac8614ba1979a1cea595cb5100ca1b441658ba11cb219fc34a8ddb1c1e3aa49f38b2b21153aa636786cd0ce6340a72cc7190d45383e36686d11a1a4fac6644ddb8d9a1b449f48d0a97431ab435a8215236d2d4637f8b510f321c649c54b5194222cfe38f8719162b06b42ff4a1180ca2c545084a818dba2f2a2efc5df0639284636886cd23fe1bfc3908b3f275e382c5f68a11150202b2508c71905963a1c35183cb14212cfe5a58139167d2d2e35686b3299a02b258ac6ff00da13e458a80ad167f1c6416586a3055a04ec11d4b15825211d4032806d1af600a402f8777234a13e437f87191c1602b41658e870d462174508c2af1d69206e36986cd0da24614367856503be1e1e67091c11a511cae2b58b3e8dff039c40d440d98ca470462240eb8ce6482a032c0e7162a03ac3c38a11103601945a886ff0d9e1ad439087190d9a1b4454085110e56130c264840d1742119c05682cb0d460aa45e682af23a6046c1be8b4b172a0e947528533188a19646234ba19502383a206c6b10d6610347074a818d5a1acc540472b8a222e84260872b1bb60fec7074ddb8d5a1c643598dda8e571b34368871f0d6a1c8438c86b30b263b742d885db028e02b48e982cb0d4619fc15482af02361cac1be8b4b10f22e543f2923a9743144438f84cd174212bc707c6d30d9a1b448c286ad0d6a1c8438c86b3015a0b2c351869105522f34157846d23a6046c1be854f16962e542d882e3074a3b925d0c71f0a22133435687190d662e842018ddb8a9e42ac0568bcd1bb52e8638f921a96a31b3c368856b0cbe2cfe2b88cd294231e1c58a80eb142211f42418ba094231e1c58a80eb00ca1c7c36787190da228442998c450cb2311c5a885ff1c1e1d62508cba10d9e1ab435a87210e321b44359844b0a9e046c2eb850f0a061d642fb843f05964ebca5d8dfd0d4639e4156814b05523904752837d0c6e0f2c59f4787962a03ac03280e70e3e1ab435a87210e321b44359878719e22844287844b0a9e173c3ac85f705961a8c0a582a906fa322e8ae818494232c5407580650f0e039c36787210da2284429989bd188a04b40978659188e2d4415d8fc71a9d2d4627d87192a56376c0d84a11962a03ac03287870d9e1b44281843f1d763a445a8856f025a31146fe86591422311a5a8cb1501d6019436886cf0a0610fc74887870e3e1c644e18659138a2d44508c6b10d5a1c64a9594db0d451e1e36786d10ad61e1a032c6cf0e321b343688a1108fa12242418065143a13ec2878503087e3aec6b5806f1f8e006c28d8c8b2a56376c0564c8b81ce1c8415d40659916019271ec0411ae9019671e80651cb23a8409e8e909d431b3c3688d749cb304f47494e3d8e3235ac6b784df216202b4707c6911bb70b2c3514c8b8d9e1b440348d6b0a0e10fa5d0c6cf0da2140c21f8ebb0e3e1c640d68b518a9617fa508c0e70d9e1b3436886d318962bcc639853301de272440d8a110a0619e461d481b8e3e1c840d4881a94231ab43598a1115031384a654a118d9a1b4438c8a11015a0b2c9c486a30552) (ReplayFast.packedGroup 6 0x140626d84d909aa3d147a08f430a964d2a018c0dd1e5e064c1cc84a91e6a014c06f8337003a190479b81c306ce190c128866f1e86411400f84cf09b613642598f451e821404018464380e60cdc06887c323d645e493c815509b213542be8f4121ca3d0a320c25f1fb20962254d42101c2037c00e8d851b0608742548f410c86192c36544a99b06361407080df003a08743208f490c5e037479786990f5a3bb426c80d1003a13742708f431e8a3d1c1fb857f09021154254880f1e6e466c7e6cf9906ca097a34cc0ad256202b40578d831b0a038406f801d043a19047a484d90c5e03747978073066e1a6423f91dc8d3302b4323c18d25ed0cde19b86471e920a3ca0e464789c60a1c00e80ad0c8e097c8aa8f368c8f0a1c0568337003e005c00e8d851b06273c0708641043a1a6416e83b929763ce2320c6410c8d0cde79a82991e92138c19b4e5f813e065c13583291e79116679a81bf1e823f343dd881708b2532c0948e5e88b3136431c87c108b153be1519234a98702dc098805aa8bf19fc2258650a8871eec8ce88170ede1154004805ea78b0a54a214e5f819213849e28f4107da3cc47a3847d015a517c79c80bb2986397c15682a91e7a3cd479b83cb0c6e3c8c91287cb29dd530e7a38f411e9218c479c80c9015a54e4a618223042e3cdc13f8f3304c629caa9ccf471e823d24318865127d6271409e8234a78b00c400d80c9278a01baa9bc2990ead54d60eb825e9c3f097c25c83651c3d521605d80b91e620fb4776543f851e0b02a18c8351025507679c928b844a3cea6dad28b1e71232e0568e85050e0aac1508f371e6a3ce40e18db5093e02e43dd87f7119619bca0e8f42a5af13b423951558512033c79c4b519e7e0fcc96b43ed8f5a0fb259fc2ad1b551eb61148f3a87db54d406284e307da455479b43ed9e6a3d1c3d68f410c6e54d4a9b8f3f09060314a1f82af1e7a521479187bb102e437c2a18545024a53b47a283191e5e18241e483ec8f5b123c79a953528623cdc0e18f472a6e0314a42873300de3ccc59f801b004a3f043178f230f661eb479d81e104622d42a9ad5352a6f52143c455359e8e3cd47a48f3f09064faca99cf33167e3f3a236c475090e11b41fd8f3ea86313b406291549b6b18dc3198f411b6a3d22958c0c91dd9499614494309adb0a2413192b11ada4992a62c48901721dbc955813125ef0334798437788ea02bc06680c91e620ddc7764b1d963a17a2949c6331e8d42869f58f328293063c146883a8147028c0a48fa982763cea19bc28b05223ce497b8f368147046c6c28d830272028c79e8331066e3ea47a084d9298a0abc7a44fa9880e42820a4c14506523cf4051c11b022e028c06481488147046c0948319012e133c6c28d83278a3bb40a2832d065e0c9479a80a31e823844203862f1bfe122c79f8f4725261dbc8ce8fa88147025c05184cf08fe13647a480ad05523cdc0e1820722924aaaa98c4032141542e79d832d1e693a066b48e80a9b718dc7a354c589ae53147a243e187c23ceaa65c5451e8952ee1468f3ca90b050c79d54799e72517e1188f3aa863098c15e5421865a3cea96bc6311e7e2cfc23c8e6725ae1982254c6310cde1514254504580ea4112826c20b0b924674001904ca6b718e426c91d9244a11540098fcca1cf3cfc750c4c126b5397e064879890ef163c87242578c660a2c0de800b000e070c79b82a704b2097c1308379057a3cbc3e5921f00ba3bb443b8f4509b6065412b4877854e53121bbc131255509de319825700ea01cc0058f371e5e37ac1bc82a704c2096a12bc28b00a621dc7f091b3037a070c79982611e6e09dc72f825706ee439a3abc6330eae3a82a0ec4e50c663a1479b81c31e4637ac8ce82630ede3ccc92d84c11e7e0c6c77693eb845e3cea9efc19703263d142c78f2e8eaf000c0058756a0d3024c2a594ed025204e49558eec9fc70e2c8344fab84d63cea6c5c2211e751f0623e8f468be73cec1ebc13d08fe3bb2135c26b1e621df409d80dd024a3cbc0c98f3d019a17ca135c18d0322063c7978f451e7a513c7328129027a150c2a58eed1e8211fc13591d9243e3f8a135ce650a963eac79b944f0f821f2c1358f3505560884112835b1e663ce41df81c104c60d94932426b9cca152c7d58f371e82513c09e8eed08fe150c094826b1e92362c1e483d70cdb0b0479c426b8cda3acc004826aa79f3f347a053c5827a3cea9d8c81f294d069615f83cb031e06929d2c3970106062a9c8c0ad2717138418e536f85ba032411e4a1d943a33c667893910aee15c44ef4c2f985e257c33e89d4a3af19ec9e24c2f8cf619e44aa4bbb8ade15d46694b3d977615a45e946ff85a21bfa59ccc1d0ace301a59ad1d718492cbe603839d176d269e4bf89a713712646840823c92ff25fc4c84b29966a30ba55acab5073a2cbc1cf8b28956b2ce42b38b3d074a2e22544c67915112a8e5518ab4a65f02ec571530f87e6399a76bc71f0da21acc2c98cbf1d313a8614c92dc9c9f393c31986371dad393e72786311c8526060238ea092ff25fc4c052898186132c9c44b2f873a0e7c5975209819252628dac53308ee26f28bfc62118892c9e1cf8b26a18719f453c506b8dc24ec2829d3bb06253916722843ea02b00842224f258a3a4c3a0a4c14902893b7610c823a9d9f16a4a034ebf8862)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18c433580b71e624b9c0088121023e0cdca0886fb0a9e4234362864d13890cdea428f39016e0f8479842459dda521479c809700220a8c14f829d1e923cd479b86331e461eec40b83371e821204759824528850cde77694851e720a7c79a82a31e9218cc14e8f371e461edc41a87f105423cf405b8f311f5209460088121023e150c2a583191e8a1ca47cb88570c4e0d942be825084ef02bca428f3929de3d243ad80ad1e82137410583f71e8509460af8f2e841712047334209832239fa103c5ed0796069a0e3c0cf29dd0556a6d800d8c6a003422d40e18f5a3cd2003d4b3000e081a029d28b1e69004619b80d1003e037479780730022071c0aa8f4905460abc15482ad1e723cf479b8f35290a0d9c02980e104123d0434c8f451b6a3d0c7cc84d32321082600881551e920ab479a82a91e6e070c19b820929b6127a104c01102aa3d241568f3500a6037479782af1e7a0aa479b836705463ce4a4281c7015601cc19b80d1003e1ecc912919b0f86477a070c01102aa3d241568f3505523cdc0e182a31e7252141578f3d0156037479780e101be0cdc6c28d830c5e16fc7a0885f0f0a127a0aac01104123ce414e829f1e6e3cd40aa87b3041618bc791420b82aa1ecc00882091e720a7c79a829d1e6e070c9e7801104123ce414f8f3501ba3cbc1508f3d053a3cdc1b380df070619fc055801f08e6152c3228f451e8e1ca43198bda82ab0374797801104123ce41508f3d053a3cdc1b3829f1e6a070c0e380ab066e034400f91eb233609440aa866f0c8108261058f3504ee3bb402880dd1e5e00441558f3d054a3cdca4280d1042e1404104427781ba3cbc008820b1e6a0aac79e82a51e6e0d9c79e83ed1e620f2ca42880904463cca105d485038e0374797807304163d1426d82771dda4a4ca428fe1214109de0e3825704d712247a34257aa6e3d1a105d485066e007c00b801d04ae136426a85011e823d0c317854b1bfe52fca9884751e7e3bb47a3831b2a661dbc3bb919d234a210c10582bd0cc20c641308619024a3cec1aa820284af014ca4281c701ba3cbc03983370ec6469412b8f3d04d63bb41f6885d1e6109ae0e3805301ba3cbc039833723be0044055801f04d63d0423f935a84d7152c239846b0c5e11d496e4257a90a09dc7a341c7802202ac05380dd1e5e0cdc04980a1032a06340c98f451e623cf43cc83ed05563d247768f3500623d0423f91668063232c7a34011806202b497b82571e82071c7a48031015a007c00884db1e8a152c2868dfe80230374797818d04d600447a18031015a02bc2548f3500a601cc19b80d1003e00743c69179208a387c79b426b838e3d2425492931e69095e0e38f49006202b405784a91e6a037479783370c7213641bb4011838e3d2401880ad015e12a479a80dd1e5e0cdc26a80111e8218e41bb401184d61c9c0e38f4909aa00c405680af00223cf42548f3500a603747978337003e1154239846b0c5e11d47a382470d1606344268f31244a4b9c24f82571e7111561358727038e3d2426a8031015a02bc2548f3500a603747978073066e150c2a58f45032a15fc3c688350b9909ae0e38f4909aa00c405680af00223cf42548f3500a603747978073066e034422a8f4104d604742a583c71e8a0d940ca91911f3109ae22a8f41038e3d2426a8495006202b405780111e7a12a479a80dd1e5e038419b80d1003e11cc317826b163a3d1222ac1c71e9212a479a863908a9071e0e38031015a004479e80e101be007c6c28d83285618bc2df8f4108aa3d0c28384b288ab00c405680af09523cd406e8f2f066e13441bbc6470f824c12135c05300e606542e4878d063245e41e383651f31071e01880ad015e004479e84a91e6a014c06e8f2f00e6038419b80d1003e007439b8f45032a3adc7a184d31cfe1e343b187c722f245cc7cc836504be3cdc2538319077e0f2416f866c8063071c0188f37099e02a40088f3d09523cd406e8f2f066e137c0a584e11e823d247a28639032a41120e3c0111e7a12a479a80dd1e5e03843218f4909be138426e8f411e8a166c7a186390afe09ac77680b9016e3ce4798854508fe517c6778c61023213dc0e3426b87da0602018c4cf00223cf419b80311e760ca4135403189ba03747978073066e133c2548f3500a61e348bc80311e92477c8ec80d1003a3d0c12f83651f323d142758f410c720fdc3e084548063034400e84ef09d23d147e68f428023037479780df01a200741cc803106ee45e400884ef09d23f047a2401186ee45e4018864301ba3cbc1cc84a91e6a038406f801d1b0a360c008862f0b7e3d04325885f83260cdc068801f06ce41143e1c15509a219062be84b91e85004600f80310c8603747978073066e064c2548f3500a6037c05687c30ec64a1c1cc801d0c823cdc0e1885f0cee00427e0cf431f320d9c3254eb7897212cc2d085948f871f0c7a284d709a63d047a18db5a2ee4b5a3e1c6991e821f0c2688f428f87141c9d546998a964b5a1bbc01f01be0384018877501ba3cbc0c98073066e12a479a80530c861e3426780ad06ee3d143e680cd0cd636d479843779b0a360c26b8f410b7e0ddc7e04643815e48d2018c0dd1e5e12a479a8f49006202bc05684df09c213747a08f451e8615fc2a286428c97190479b46439d6e50c442b40319e9212a479a92930061) (ReplayFast.packedGroup 6 0x490a250c6731a4111b619f814c88b7184c233864c88b311947f24457872607bc0c1445583f600221ebd07707ae15bc2ba8cc087db13748be43e18eba278a1ebd07719f641dc2b48cc687070e0c50289e70aa227d21d0c2f51a210e0e1c187d913bd0e0e2b3919886ef27344e9856713b50dae3aa839111fd0cde22786aa866714743eb40fd87260bcc07e8e20865f1b4ca2a42a5885a540a13bc431128214f2135c6b91bb9095e1ca8bc284a31aec0e442478cee2a6a122c67317a1082e8e785948413090c1b54207a4060c2a0edc67b156d06f60119087034f109c29e41558b5a022c21c84cc81c30e2c38894b481471b1c35c833a80bb07cc819405792fe269c1cf83a51325014e1c883ea8063130c724801b24f900ae1c6833c80231314762400985de5392003c009019e00240708eed1e72001ca628f46800f0384776826b01c23bb479c80311e6a001c3d38831005600447a0854b1e8a3ce40188f35051603847768543001202bc02880cd1e6204c40c885ed0412069c7a18f3b07920f2c79e832927b21c9c2e380138afa4392008cf3900623cd4145802b0a8600443b7880d233a1f04a6d849f0026115a008c0e11dda0024057801100a6047c09485f32555014e0708eed1e7200c479a802b0a86002405780111b0a360c37d80531e8a151c23f833300ba4aac799802d03b607347408f3e80a70a2c00484d700a6064497b4053801202bc0aa4031802200c4a10811e80633ce40158009014e03847768d851b06046c0188f410a9215342a5913f1e8a0874324862f1e923d1c26d828f298a206434587270e52033479e8dd7028900c60948009015e038477680310ede11fc9554031805604a479c8543001202bc0708eed101a3cec1eb822129823ccc7a192a9037a18bc86f90e680570044093950b00563d04a6d80311e720a2c0708eed00563d0400881270242028c00480af0be61282018c0cf001100ae00881270242028c0948319001202bc05480e11dda36146c180cd019e3cc40a28f39065a0ca419783251e6a3cf4708828b031e18bc82640258ab6159c6014009804a00247a0802b00a63cd414580e11dda521402884df00623d1c05682a91e6e01d402b91df208a487c317831b21623cfa02bc03100123d0426f80ad055e3cf41548f37004a014c79a820b032e064c0c7805708ea3d147978f31094e452483440319e8e081c0188f4300ee3d240048f4109be009401580531e6a0a2c0708eed290a014431988cb1e7a082c12385b50b920e7c3e3943e84173cf426f8197031e3d1479884210a9617dc68e85e6840f3d240048f4109be009401580531e6a0a2c0708eed290a11d400382571e8e1f2c4268633119650fc34583a11e7900c602980091e8200ac7a480311e7a009479a80e11dda5214103847504ae4f7c872420780a600247a0802b1e9200c479e80251e6a0a2c0708eed290a2cb42a58f45032e3d1c244875683b70044094811f064a3cea018c0091e82137c01280e100623bb2012c0091e820384776802b00a63cd40088d851b06076c08f8121063215242a58f4509b6134c7a48f431e8e100c8d4848905523cdc253919d0ede52cc18d80251e7e505495290b083b702840048f4101c23bb401580531e6a521400881290146049c2a58f4509b63d247a384890296001c79e87a71e7604ec1038f30801300440ed80a10012150c09080a3024d076e0298f3529b600ac14580e11dda521423f84a08013076c26880091e85076e01580531e6a0a2ca4281548013038477691a908fe00ac0298f3505160384776948522ce3d247a382a90c6e3cdc79187bb233a205c3b78457001252ca02bc02b00a63cd4145948506323eaa029c053054a3cdc1568f49005652140708eed1e8e362c7998ae324ca19bc3e58f43243e3a8418d8f3e80a746a47a187051e82014c8c08f4480a73d1c268802b290a038477680ad09c63d24318828f10de397c79d402b9e723d1c029802b0c6618dc7a48f41054636aa015c1c71e92038477681db00563cd4328805725d202b479b824505423c8c79e87b7233a1fc441a876f04a203842448eec8057076c0e38f4901c23bb400892af04ee3d0424084dd1e860fdc10588170ef2086410f8f33005648fc02f4277853e1d6a0edc053038e3d240708eed0532015c97480ad1e6e09141508f231e7a1edc8ce87f1106a1dbc13b8f4109b2076a13bc0e11dda11b40708eed04a34aac094825080af0a640708eed0156133c02b81db0eb63d020edc4810941015e0708eed002209dc02b8815025245cc616811e81c351e49f581db1e92032419b84df015a3ccc0708f47050e52141f68f310c6606fc24f8deb244a098c3e58f3710ba0a9c79e41db81920cdc26f80ad290a0acc1f68f3100220ab415482af1e6a3cdc79e83cb27d63ccc11a88111012076c18c8bc6866f03241f68f311e820cdc1bb8f4909c602b415682a9055e3cd479b8f3d1e4648943e5876521410dde7a08f4727d63ccc5a8878909221eb422c433781923d1c31b86311e6a3d241569234837b08847998777234a1dbc91181bd1e7a0cb48418f37019a1d9479841bd814e088479980af064e087484181bd1ada3cda199c02b015e01720e9c1d306660872003c28b290a004490f9225255642ec0034057816e3cc47d494851e72015c122875b1e82120405794ef1e92)) (q (ReplayFast.packedGroup 6 0x243e02593b8836b042c48786c90a7616ac38d83510b1a0e348cb8c61036942ee638867714e106d616d93af036a506a630cc6129d2108c85d519785e2243a565c2e705ca2b2a719c43121fe1c6c71951918e9638fa8c7cbcd2422192a8c3c2e50fa6493c9648858a2fb0e5c13e5177964a09f28b9c7190e420fba8b3c7530d45455668b85b71a5145260c0810302bd44fe1cb82849eab01c403b8f548b17162c2739440a25734a4681855119c144a61c4837ca23f16942a05117a10e14fa1afc35f23f50e0e1eb83829bb7117c6ed50f180aa13648ed50e78a660c0a867c533006e107a296c70f0a5942ee84394dc8a5b1b2c148c52d0521429e0d685a909ed0a462958022849b1d1c8678f8f0bfd070e0e1829104991cc639885e6a14342448b5833a80030a2c05c800114f935c605c8d710635427e98d8d2aa0db16dc2d98c5a9c1b1b447065027a0e2409c337906c94df15ac2b38a6ea11f00f4a91504fa0b2413c8044fd599d615a46994c6b8e764c9c39e49c983023f548ae455d8a864d94635855d13910f4e1e992eb29813fae3a48fea9f233e44a4784349cc70cfc731508d8d92148429193bb04ad41a69b289f518b215cc67d50538d7a1b1c327504d811a486a544ca89196219f455e4a898cf62a22822d379273d40660ee924e8c3f1f5c362861e9f83051c7e050178dbe16dc397481990320f3a80ac23f06dd3f861cd87e31e8d3f665938ba29f9b0e745994fc1a9520f3a7d5c6f30bae1eb2599c3cf16662b527c8cf9121dd3ea65eb867317b93e6633982509f2335840ff862c91bb01cc2bf84d311b93e360f181f100453d3628e87ee9e93406c8718f369e8f0e6ca7a4ba9974a159c5d44f458ade51da7a1c9ff0ce6280a768c34b1da13d063398cba852f0e6c1738ee485270a5c1498ff49e7f52bc80d4f3d83ba471279dc28903893ce67c885929e6f0e74a534f358d7a1ad436186c92a69037e06f81269e671b1c35e86c30d92075ca464f31874a4952797c3a5224d3c966328f238ce631a2779cccb1a45042607d8109004535b60c68d6c825706340954767805a1d9a776c6d11e4912be2cf84ae857302d415c4ec587224d5275bc38f2a4936ae00e8daa963b0e448c741658b5205921e9c4d1202d0dd61e983748f7f1d5458e46618ea619821a6c34d0f7d116e37b845a8be317c49444a1186aa2842759c1cf29e13a9e05894f89cff04e4a714e5f8dee5382710c545298d177e37985de9c3f01c47a64e098a3a544a6f4c395285137760e594829baf0e2c9b64dd585f250ba6dac6eb0c9d36ae00b94329b231c5c9314d8b8b5251ea0b2c71d02c930562d6918690a3214460a4d8585ee4caa62ec5a32569313e6278c630b7231724c8c9910475360e2458dec809301248944d6d8166068a19cc339080d35660a0920896470994a804b1b808e0ff42628442962701042488789099235e40f98443087e0ffc0e44b0b88f24c3a4f1c10f01fe43024d3c3fb232d0dd61ba926684a3094459189a71636156c2b3857513c525e61cd8c028fc31f8435d912a84a309449638b1284a3269c58d855d12f215445858251225534f61a287b69a230e4416c81af07dd1ede3a487b690af215ca4e4cef8d1a43c2663c1cb2a110c762ee831c99830e9417394b0993b0e5c4524c61821230b6219853c98070b9c3734bef8dc20e7492f8ff10e5d2f6e0908ef3024d2f1e2d394069787039c99f4b518dee11948534b2b885e470a58ec5a916552bc62d38d5495c70d8438545f38da217ca4d3c50915e2269c591855f0aee15ac4f1ce091625277e21b8f82934f39dc589850915e2404c2b089788f3f0e3c3a9879e932720c4841837c92ff405410148ff8ce64cd2465c61504bd21be0f990330f16487242fc17f065d215e271838f248e50e46e4485190a2157c9f8485190a2158c2b78c3e90a326f42aa89be83db07b46f48c4313be1584660484d8f6217fa065c0cb03751e6e387879a906b1bb495b43679fea0d9c7ff483185560872412c67314e9208e2d890c68f6f1edc39e47b98a3a226429c804b0886007c20083fd026e48ac08f87b900fe3e2a40cd11f063d205e0828d588c87015432148158146193a404cc8118da156c62d47d985be1d4c02947c3855e1d6427782af0e6e1f0c3ec880907224f0c918815b2425204639b84ef2855202615787370f861f641e1815b0eb243723ecc18729fe40623e1c5a30b5243723cbc12d1bb104ae09587968f831d2c70747bb885e18b23dbc74907d20f9c993873a8f67101c2354579803a00849cc8dd50889135e3aa8f8c812f15e44118825101a1e9c22980a1012e068a181c4d70bda151422983030af11eb66c8873c8f0b0e6c1d28bee8ecf12142fc922129851d9606983dc893711ec24d476389a63a9a3aec187008606123abc049008a062224dc49b29811aae1aa85a5021614ec36485210a46414a34cc78b28560df2336c6790cea34f2330c38f29411936296852b213d192e37987450e75192633e86791549191e6658d328c874c3c26c87668c830d54a0b4635881612da313c751211d17ce3a888508b9b19e43398c9c88ab043422a45c983e249622e3c51d0a4250622cdc745059621122a6d4752626358421a93968a8f4afc88b92508a030e4ca11831486e710e41b9433d871a44cc024833c89ef0e5c0c244a988ca) (q (ReplayFast.packedGroup 6 0x16a43d988510b8e163429c89e31d591ece2d4875115ce06b42ff850f09f61e643d949bf937e197c4f747b384321be48a790530c9e194435887b29e873d0c4b7856316093d0e2aa856f12e13c1630980690a123b6a231c68f08c61942034c34505b6215ca838edd007e3d0c0348f050c464f4c1014069868a0b6c76e9507007e086437c811715ce01a486083b1217d3d0e01f93b700da00ac78282028c27086437c868d0de234741de864f0ca2184c275913508d53b6e76d8f43239a15d44f9867313dd3d0e76d855b0ac63d0a792c10726092d4e47f8b529db71bf476d91ff0b8e0722791c5710cbe4c6276dcae7069201b4a978edd05a23b6a782c01d02413b9626f87b295cf0d2410c86f9236e2b9c82984ed0d2202b40a980691db93b6e08183c29d5b50641fd94948673085410881d30046108c19c84929bab495c9694d678d8a322e4f1853a8203040401142d9847644741598399079a3fc489d41b983720d1416c83e4849b16741264c7f8ac615544f048158df20a841518814858f13bc1634c4181fe445a5a9d3a114c100ae01580d516a530fe6ea8120975f08649d34b53a77644ca579c35b16a52b5e177834f1231265688782508a6b145429a824080c30bcc03048098b121db69318c728dab19ec53c461b871a549a2c4c61b0b123c942ad8575109a19cc95e45898c364ac42c4461b8b121efc28782db17021e6470d42bb8f321a8a030c1ad057642b4313940b00c116268e787851916162436a88090eda186c5f3855b17ca44642ba89a88c370b9c36e91cf132a2b5c0839119039238c42898af325ee2e8c30d88749747313c2db85bd18a12bce84681c895af16b42ae889901ce044456b89c112d63cfc2f68d6695af15d476d8aea932b31942ba855b109b4c844e1476d9916202417391cf0f0a162436a85ad0dba0f043a88d8b132a26a42b18be51d5a22dc56b80e70eda21324cac75105ce16b44ca8ba306c63a3c8898af3116e4ebc4264af395e630fc5d78952987f158c5d78a6c97470444846858c932b16b44e1856318a63ab445b8aed01ce3c12404d1cf0f0a322c2c486d510122e642ad8b97223215d44ca48098b5a1b743a88d8b132a158c5cb8ead116e2b44073884d05c61db618385b10eda1f4236ad1cf0daa31b42ba88092232272a36acba30ea2362c4e5856318b63ab445b8af501ce3b6a2c4cc8b239e1e1463f92870daa10345f682e71e46310c2ad8c3f1dca16c42f685b71fc231040a385a30b113c8e2b38f228dab4a1c8e78785191631fc36a8f48975f077c5d746d58b521d4417386d5035a17fc9d7c5b11dc93d262d48751188a2fa49d78aed0ade270c0d685ff0b623cfc7a492751fee039c0a3826f214e29c29d7c5a90ea20e542b789c3035a04140c2814724761fac43f943d227531fe8e78c7f18e94aa61cb8fd9811a16bc0c34c7f8ce631fa645cc8b16993c1642685b11e7d322e3398b4e8dcf0b9c1d286e70fba3b943f285b129ea051c863461ba9a6186c93a4c6b822216b4954490f921e02346354b818eaa06cc0294b538eaa3c125a3cb470ade260a59bd1dd10e92c9e2d481ad19151e165938b37164e1e145c04b279fb20e6c5938b52a6fb075c12e537986b6215a9add11302054d56386874522254aa6846853aa39f1c34954874522264a220fdc35b161907a61c9853f239e148c29081fb03d2008a99fd509050131ae2d68e310a76148c93743db8e920f6c63553358e1a52e2995c3911a79243e2d68e310a761504291852102be243a993c15f29fd11562ec83b5280906f61c585ad011a06240ab8455001207a40de4af395e625ac2b18ae8a63731cc4e1856318a54c3e95f910f03ba039c1e851c585de4712487c90f08854c1666681bca5ef4df457543d19c960f444465267872e499a8cbc239232e08d2975c239046a01048cbc0c700dd3b160888e628b8f1b142e34d8b8b5a362c0e48107035a287c2ff8047099203948cb42cd859a0b6c762518f8bbe463a762c3af0e923b14975873517414bae1d787491d8a2f3429384e10e7d0b361d783850e9206cc1f582cd0cd61efa954ce8925524bac92c86f326ba4bb62ef92fea5d74bac8ff4c3b987615bc4dd4c618da63182975c70d255251a4356935d066d4b9e2e98a8527c6165a96ed1311691499633c9264a5af1bd49765243a48630d2964c3cd047e0acc7944d3d8dea34f295bc1dd23294ad68988b4ca563117450e52af8cee31f2954d2a9251147068e08c64a5534964952c7450e1a426c35682d12527223479481cb2517097ca8482a70e754a2685d88258cf62092943cb9b0ce62e7a7f6c7450e1a3fb269ec3b31a79499e0468282a4b3496461a92658ce630e2931c67318f9496633c92438cea31c27dec6f51f7a37cc39c506998964f246394caf877232ba126c5d3049a39ee2e98e7a8abb1574834523f8ba61d1c2ff4a4187160e5c52043ff84aa16bc046923f07fe1024266523f8716375c0118379291548d621394a4a4470434a13522181aa0482909c749213147ee3a98e0ca3cf1d541c891e6a3bb16c43df51cfa39e0c5212bc11104ae1b2429d4e739ce61aec2c651db8d9e51aa81dc38b2075473e364853ea38b07bc12b519d87365194842519985a222328cbc1851d720602446c397111918ee08883950a7a1b2418846038c0618ea630c3870c4d) (ReplayFast.packedGroup 6 0x3ce60d98102973b54ac1f24469a182193a0e9c68f08d21942015c02b03a6462c9fd93dc83a72e7419b81d294d71b142e98f391cf510d61cb921c83a7074c37e843507052136535865d152510d65ce8435066f1bd46b38336886b00ac7de884d03f2079c08b8434909b21345ce4fbd83a61bf48ff484d909a1a4c6b3834926de02b279fc60d1fca0fec9a7484d8e8a3ef43514327847a0c9c11b41d383a62e74294c5df064b359c89a41d383a600ac861843d173a1c3421594151e7e3e2a0e9d0c30a522e7437a870d00561b3c2ef8d67109a4c4c0a980ad21d603248798e8103a60c9411d50f3a6de0cb411b50c38056423687793971e7f04746b04d67877a1a54a4f49e38856278a294c02b0d9e2e74386860d0a52086472f8d669d8b16a43aa90f2830707dc0c14ebd868a3ab616791e69acf40cc687d31303f2008a309d0870c25278e306843d13c52e766878509173932d61ca85d08c2704242c645d5802e10f430985d48337066c65a867d158129ce63b867714e5184e9fd86cf21de1b1435f86b90c25066e33a86770335343e0158b9d2626153400b8d0f0862421c07f853c9a6b01b41a4823c9a1f34d437e8d0f070534d60158b9d023a1532687c02b173a045c2a64c938ace15546494cdb868a33266b38ff0886b10d46b090ee995b10c49a145cb8b963a5a10dc6f90d22086c3274c3d99b6156c6644025804a303c2aa8c0497d74cec2b3939a973b00ac37e830a95df430c61e4a018ad64e3a4e2c67504a11ee69d58cce8bab18b4314843d1ac110a63678d611d0243ba200c0231ac203c621490ee805703c4284840101e200ac8e7865f0cba34d42818cac880303c4284802b0baa271420086fd263615dc32e8a088bab27148468a0101e21424281851d1e9a382437d8ec50b4a1b443dc844307f6153c2ea8b9d15de42b25cec5030cc6295c8cb82150eb12bbe92b9514938b280463f80f0880303c4500802b18fe100428486590cbe31542b189c4880303c45008ec50cbe1964846802b0a062fac28488b701ce3d3428e86fb18f63ab457783fb0802153c98e85b11e7e2e725f5c50917d531fe2d286d10ea2041c0d68d8b143e0e2c6aa8d7903152806500850901e1318663f952d198530de3888c609403280461b865d01e2140c9214c3780562804637856b19b9280632f802b0cb203c42818679186d03c601580f10e1a1d145008d0f239e442c75e4d0f8cbe471a500c0f10e8a1c346878a012217444c84fc4ff150d343e0788571239d32b633a8cac94c319fca4f49f18cea27524ebc6771a6921362cd92ec867319e43398cb485b319ec3398ac081e3423407889f10cba1b6475e884d1a5630746328ec516320b644ff910b0b5a275c44c8bcf01ce0e7412087d11a4e422493f42d9a11a03c44268c1d1d7a27c432e8c651a561b440158349223201b49a181c928ce0204a9784330d76148c6878339213e308416c83c2909b03c44268a610aea283a530c0f1109a3af488c855b1a09275e36886fb13ad213653080f12222298475e89f10cba03c42a1884d1bde15d44ea8675141521362ba884c94c33af44f8865d01e20d2453091512232041c2ad81c91c62287c62986bb0a4233b4219806d05b208447ae515194c20d2475e89f10cba03c48469151020e156c7188bc118a6178c676839d00da4124a9783c2a2a3446475e4a6186923af44f8865d01e242345f4910717f201b433e8a6105a208f40f181f1222f421c0e44ebd93e219740788a0118ca45444ff856f19a528060788ebd1776280275ec9f10cba03c48a886fd0819319e4ff8a018ace27824f8c0f113e200ac69285751412156c88c8cfe93e303c401586fd29bd275e28e871107164d6c2d688990ebe018c07f84231eba01240818ebd03ae445a078d1b718ce196401589d714020f842b18cf71bde03c24ebd1b718ce473432c802b0aea156c4f88def0cf2275a8e6d1b70cb200ac1f051b7a2a2319a8b9c6731a0d45461a4806d2a5e3352633c02b0cb2197c63391510aea27128a8c02b0cbe1964633865f0cb200ac2ad8c550ace4464623514f8b3a1c9288bc169050542fe1c283ab2779423670d908d068a0b6c3a98f8f07220fba846c3451fe30e449234fe187224b8a76ed09f1a1d1d763ae808f29fd3b6e99b8c689bab1d4c16f95290159359e1d88cd499171b4436587150a7530ee031802293c71b448438b428f674f2c669463f84aa09f230ac3b70159044e2b18577172d040608981008b7f16b46b3406998a615546224063aa2214ea015c6f9043201a472f811b00c60d1416d802b10ae08d476e803f282a080c19d861504260ec44f18baf08d202b4311915122e6366a254c56f0ad625aa031c069043216fc3a880630ca211a476d40638b7e1a443ac8069023612a42df86fd00c6140c9f98c890cea15ac61d45bf895201a408d821919e214742df93e50ca211a40a98f49191516fe03484a9023633c4346806324621a3c28e86d10432397c38787b3282a04749c040638d1e147436882191cbe1be42a78dd50c7e16fc0318b429e931c6c3514063864a018a782c2b30d453b6e0a986a29d5b38242218f4c95cf1e2411b49e38d8a1524a4a47b3a4d64c440a993508c27012429f40638d221a3c056815300c63b72254c06908c7086425484630d2244d2034cf050c2601a476d86fd0432)))) (q (q (ReplayFast.packedGroup 6 0xeec056469d836616a49ac80d729fd153656b81028627444491342f38b5a1a7207cc1f705e60d5418980f90a9909ee13d8e548247048c54185230b190dc6173837094c7298c2b38575130d2d7e5af8c3d16c12d7e2b3855b16bd29ae2b38555161d1f5ea3f83ea8def2dac2b1898c85230e3c1678af2842f03540a241e9871223da075c0eb0dee0a4410b83930b5a04440f48433084607bc7b04589886218b210bc0eb0dee085c14884ff0a1a13e42c48661293a1d4c9798c47296e50ac03f45898dee0b4410b829101d600ac37e83970b9216241c0428b851629f2347c6510c9e53ec9ed4447888e3d7210bc6f701d6143410b87d70d1e29aa3ebc3930fad29ae07586f70dfa085c168829100560e5c2e48ce50b13078c84392c301fe3e34223c42323a1085e14887111dea1bdc14891c50dee03ac27c850d042d0a462c480eb0a12111c14886f71422172453583e088cb11945c54c6f8ce633a255acced1db9217e87494c90159111e14886f7072e03ac22387d785a207bc14286ff0da633745928f33091e194418a92f50d36217a223c0eb0a121bdc1688397052207bc1429521001205cc22342918dee0e5c075802b0d221434148469185a201740f991c3243a420c248823685231bdc075850905224de41f0868f052303ac284829118dd117e92792bf16610e06a8e908304f90a4607584f908be1bdc9ca80eb09f2172428482d1072e00ac37e838300da28b41c0821719ca078c14885e728110e0637b939501d6142434886fd070601b43d9862f05a20e5c13084750056178c1c083c119ca2ad43eb903920923c5c1108001201d33f62b38cbf8ab6331261ec55516d11f5e65f867919251a4661e856719f9117e23280ad0d221f5a1c0c0eb09f21bdc10bc2d100561bf40568691042e094c3eb90532a3a117c1c081571f1917261cb80890b9133968bb951c98df31bc672856724e133966518d2699bb45dc11b4c6f8cb20ce2633c389003e005c9bf82530159311e3a282d7179a1a8a613c3910bbe463c0d793c28c972f343254a378bb61eb23d9d2bb0f651bde0758a370dee2f3e2d68e3694d707dc6f44a63931615bc5b042f38d8e0bc417993b2947713f45434a37a13e03aa410c51510410f861f08659109928b692d8ea10925282669c86731a850b6616c8d38909b2eec633481785b608f411d9081055a459a0f2c6cf203905360a681f503ca213237bca090a1203aa320c38b139e4f02223c02b0dfa111c40b8382888f1bdc23282130c82205c223801f023d111e0fa884d088e08bc249481786aa205a320c3950c8228b48b78314945b0bcc08f4a098b122faa0a6c395029a0c5c0869422909b0e54911942306211f5e328821719a91a3e3478dd48d5f0b6c92383c70d22085ca734245848a2f3a32ec0a7015206bc1e387d88b1313fc075445988b228dc3398a3a88b319dc33d8b7683373d243578f8f07dd042637b845881d7066c36980eb00561974084839514d21bf42d7938513be1622100cde90c521b1c100465d80560ffe1c986ff03de0b448418285046e08d41aa8fc68337042442680eb00561bf42d6819b072e277c2c492590dfa16b41cb82d10da240c4015808d111a3ca42e481e321060ffc7ae801f1e4a0d8c28393d483370424534819b263e21320cdd2890213197432f884d01d61bf42d68109072e277c0cd8c7f0aee28220cdc6fd0b5a0e5c4ef8f228213213408480eb0cba462c989908703361f5c42641098cba197c0758108937f0e5c516484d94c6213407586fd072e309c5358c470cb226fc6224c27872e03ac01586fd0ea216a44ef91cf0b1251ac16886b50d4613ec34c4a6b872e1bf44df80eb0dfa29ac32c91c094d731dc3398c6e940316745004a63909a03ac2b583970cba197c66e82d103e628b6446828501124fb24dfc6cf06161c343a2909b05a207cc97d941a909b26fc426850314d1280635c8a6a909b03ac32e856b109a19dc67249dfa0460c2a4dfc9bf232d275e5a78677145926fe075865d14011756613867714c504264eb8ab881d700ac37e80eb137e277c0849521238a1622084c9df137e03ac368810924d6116e38890ac821326fc07589df0baa49644df80eb13be4a1c93f85d505a21b442d68d55239e0e5c046888d0b92078c7ae845b0d3604222eac5ad291e17549fd8f5ca50f03ac9df927f93be26fc935c02b0dfa01742c45263a802506a5a2c675168929d60e4855c93bf498c4df80eb13be29a661c8a690cea29d261cc6770cfa30e2931c9bf251143060fb8640895f3f1c11b445b884e12bc26685e3199d042693181f103c614741c482d1272a00ac37e845b1e923e344e7810906c64304221853f01ae23da860d0c12465498e1c482d100561bf4142911906c63f1c11e51cd872e4a62084c1091131442e2b8933a937f1bf488580eb239a31fc015855f0aee26fc921d16f116d3c1633f8f04a39b03ac791c5710aee197c791911913fd471e0af85d30f5946de3e887db21d9465e90586772849454633b8250a26b19dc54740eb81d61bf4885d3950615330e2af856b1985334e3a885fe80c30d543698925072a0414361806081d703ac37e8cd321e61032669c56b0ae2337c6698503191103ae32f80eb21e7140c92c50c3878e4306053821727a93f961e083c70d22386a347c68f1c353ef62bb856b13c1) (q (ReplayFast.packedGroup 6 0x44c7d58def048f19cc5ac41138ce61bda07ec67316e1015e12380fd00ae1b74075858d0e02218c844876b0fde044c33b93f51fca259c928867f0d0249744b0411380ae091c08947ef8dba03ac38088650fca1bf45518103209651223b5c0fd00ae1bf433b88328b1b1dac123c0fd00ae1b74075856f048e1c0443190890fde25442c68677128219d42d38a7a92a315bc2ba91348fdf15bc3f74941a7ea0da454c92510d0219fc92e8a928fdf158c33b8a8c8b1b015c07e856f1521091e2b780fd00ae296207ec05701fa091c2c683330cee19d44aa458d8b1a19dc4ac86750ab6255427e895c8ed7015c33b89508b1b19dc8a6424780ae03f4089c6770ce6257a07ec0570ac615dc2ba80fd048e169408983331d7e29a2089c0570ac615d407e858d01d6266412386fd0ed6044c2d28f168ed7015c2b1857501fa1814123c24706664cea2c6c0fd0aea15dc2b180570b1a16943b58ebf066630e452a476b97ca181621889410fdd163633b8a5e81fb15dc02b858d0ed603f436e80eb0c0a1c04432856300ae19cc3f28f330cea30dc64a476b8aea15dc2b180570ed616362c692888ed72a6c33d831281fb03f492185770ac6015c3b58a6d0cf6314a3b5c0fd00ae28ea07ec0eb01f918162bb856300ae296c3398be90b1b37bc54344a98ce6443c570445b8ce627c207ec5750c0a16ac651405781fa407402b43d18ce6318207ec05718d633c407e86731099015e36e80eb00ae1c04431908907a216343b585a908b63d0c4b78369095225f46ef92510b6219fc3408b5112ed116e075805707a21b74380886d0ffe21943f287d3072e4afc98781dd2532266c075805707a2163436e870110ca1f4c43687ff261e19cc4f886cf08b61dae3b589a992de159c4b9476b8dba1c0443687ff10ca1f4c37e930f0cea0dda2c6c6dd01d61c0443287d30dfa16b43b5858d0ce640e44ba458d8da2443c073858d0d8242b24cdc675132d1dae3b5897326e215c428e896b0a7210c43c2c67312e91dae36e870110ca1f4c88780e70a8222649b2867308620c4a1e8c6dd01d6015c380886d0ffe218c3ed88650fa615bc3b5899913361e141e886cf00ae1b74075870110ca1f4c43687ff0ed6116c4cdc5750ade2c1c98786751e890f4607580570ed60f423c2c78515a5266636e870110c61f6c173896987360c823c2c56f221e04b4a1d8ed5177a2a0c4cc43d18ade478c2b786dd0e0221b43ff88650fa60f423b5c5770dba03ac02b870110c61f6c43287d3072e1b442d6876b12d23b3c4d4899b0f0a2a04096910f06420b9c56849a98da216b45d88968933710c475487ef021e1b148e881eb0c5525a62ba85770ac625a45758c512a3e443a4b4cebf1b124c5c9b8476b8b5a15dc07586fd0c0a1dac28488088ed703ac2d686050da22ec2302c5750dba1c0443287d30c0a2264073910f23dd18162ba856322c1015e37e83630ed618144b489ab136e159c4d88fe50782015c7468e8f215925a637e836313361b449aa90ad0782015c74746058ed625a417186dd01d61bf44d489ab136e159c4d893cd1fca26bc4dc851515aa40dc43289b510b2181402e89b293531dac36885ad1762266e2d689b10ae2156c4d489ad1d7e3d523b5c6dd01d61bf42b7857513362b3c54589b7180a2e147f28c0d0e020e943b54a8b8aea15dc2b186fd0b5a2b2c54585ad072e14244ef4acb933615dc37e88090a122b2a567c2e3159d2b2e4cd85ad0aea158c36e80eb15be2e245658c0f1132039c89c4a8b981e3afc5f3499b8aea15bc545899b0a123012545c5750dfa0e5c54586d10e2242b48f95053a4e6337a595c5af1656277a776c60d1dd941268658ccea0730e5c2d689df0b123e44218948f03fe310280ec5a90da607bc8568bb105a24074387888d078251b2545c1f300ba2a2a80ec3972039408e33b946e959f0b9c567501d83de0b4437f900f050a05fc2cd80091e6a0c52545c36305a20e04545500f8e1a1d141974fe58b520da2525c67714950f4695f910f03ba039c1e88c889aab1d146aa4a8b85a22a2a7d5c67316993d868e78c4c929b19dc4a64f558ce626ca65ac6d3196903f607e8f909e672a748258bc09e5719cc9504d439a862aea792c67913b13c8e33c8c9694b7296c33d8c109e3316b431594712666183c087909c9e2f0e2c4ef4a8b84fa0a148418a8a9deb19d49ce4edd9ac218a275bd463149d3956339898c9c6f02aca66441181621042080c6c9020101861a08060902b0a7c40a4de98e224d6a0dec1110379375635a8f32964702c459142578b5a095a3a7c74f1d6d182606686089b57007c6d54d918e2a364263ad1cf18e903c630780f0866301cc7aa40df8662037a0d3c521034d21be1cb886e882300cc20845c5832a171224dc02d093515e600c85788ecb04bc3b24149817605220d2c0bb03492d2e0668b4a87bb04bc1ee456594de15926a1d19d17a9078683d81e097631d446aa4a6fa84a29bc2b88a8e9337266c2b7856b1351266e4d5857717c526664cc85550ade266a4ccc9990ac62ec269cc5770abe27ca676d06f20ea11ec7954ce9a0c63c6423d905e988f4f4c1aa838d248e30f47f246afa48e0b6c35790c2987b1bc41da849893d315ac2bb89e896c31bf4426867b15452b5ea2c823483eb07d4025831682030bc4080837328452a0e3a38faa8777) (ReplayFast.packedGroup 6 0x4140808a8686a707a4074802504a20d4c1bdd3f7150d0d4e07583e30dba1c0443687ff10ca1f946a186dd01d61c0443187db05c619ec4b48a4e83d303a45a941a98dba1c0443687ff10ca1f941f182e3227200d41cd90851e760f32085c59d247d03a601286dd00ae03ac1cb810b0e02219443687d30fca1ffc33680e90b5e02349878e4b031209440cc81a9035a051c28089551e8e2a041cc839f06a60dec0f48bde86f7392c2d78397011a06240ab877d23450d4e492835309ea217a1a9c56717a103a636e80eb0e02219402b8353004a1f4c33690a7028e03a41cb86fd089a17cc28490530ad649621a9c94100ae0d4c88c802501d60e5c37e8a1104a20f8c0ee903306f5250602b8353223200944a08ca70ace32324a0c0252682015c1a99119004a159c829466d81ce04144ca435386a600942b391f886a700941a9866d124b32fc66b466d8dfa40e21a9c02520a61b7408580eb0e02218c844802526aa0d4c6538cbb2662325a1a9c6790cda34049988d26821700941cb86fd06a6009402b810b2232440c604410b872e009437e8c1302160d4e2268c230cf2140c5fe410b804a156c60f4025924a009408583530666140c27f867714dd249608583530d231bf42eac39716550d4e02b80250216140c88c83530ce619dc5488567155d0d4e085835301d6009402b86dd0e0221b43ff88650fa64464281930f0ce62844584856716310d4e1a986f70ba914060fe83150a021b1c9c9450183fa0c5428086c723951756012810b06a60ccc36786910dfa13fc298938506161c749ca86ab159e296407586770baa486452e46ab8de628da348c10b0dfa0e5c1a985318b5e13fc4ef435380ae009408591190a0619cc59c41e98de64a949ae92328217042c0f4802500ae1bf40d685a90a123b841858a8683d307a41a980eb0216009402b87510dba1c044319089035a16a41b485ff0b62377c659444d8d9e3b3c1c0c50906150d4e94681e9872e042c37e85a913be1424085c02500ae07a45f5910b06a6042c5438e1314d10d4e0758a87160229a41f181dd0b1107a602b8a1100ae009488c86dd01d61c0443288630fa611340f483530cea2bf402e910f194a14c496a43538cea321a0f4c0eb00ae009488c8381089a1b74380886d0ffe21943f287d3072e15c42b3867515ee30c41f1910f03ba039c94c8ba91f220d4c17e815703d11136651856719110e0602b802522322fc42b3929686f707cc4a882d107010d4e1cb85df0de64d742c681ff03d61b3c16b940f015a1134041860f06a606041bd82808b1b0b5c97d80ac81f33e444ef402580ae1634860802500ae163434880f90d5619cc27e80688d571aac07cc0eb0dfa24944a080f923fd250608584372a05249649286730f65249636e870110c6422408582a512811d1e3a391c68d231a4437b858c8203069c080892492ab042c1528395037a243a348ca8700ae28442c6c58d0d22259c281931f12a9259e348858d00ae259c284867515f2157c572496792aa259c65692f692cf15c42af8b0e92c3321c2ad8c828d2303ac1f181dd0b1a1bf4348861f09fe1fbe28191fe8d231b74075870110ca1f4c88780e707c607742c680570dfa1a444b38113035a1fbc4b0496781d60f8c0ee90330dba1c0443287d3221e039c5f582e301d6072413b8513206e29cc2b8855f19ed1a4607386fd072e40e434885a90fde277a348c6fd0d2247fa4b0c30b0d9e51ac314862d27da2804875815f23a925460f985c927d9163602b80eb0b1a25443398b110aaa2c224aaca6b160a156c58349518dba1c0443287d30ce6443c3d980e70fde01a66618068928319cc4a08cf50ae2314a4a0c55f18ca4cc463a458d80ae31fc2c689410ce619dc88649418b920e5c08381c9121e148c25490868b1b015c08386fd054a2a1c0e48523268610cc211839705a2445c7c6858c8c7f4c4c8c58613a7f6184a2c6cce5095300841688f8d071218fa012c057095243040128057095203ac2c685a90dfa277c1cb8503204516362c686dd0fde1c0407388650fa6443c2aa8ada8b1b43042c689408227044c3b5c71d0716362a2c6c6dd195a1fbc2c68ad889531dac02b802509521fbca3944a981ce041436e80eb0e0221943e984a88ed703ac02b80250ed61fbc4a0cc7f27cd20ce0d685a9072e062c0448e4b03923e1450f47ef8b5206b47328185030213f475c8017024d1dae36e80e7020e041481f8ad8822716a40d681071cca0612012c11300491bde860805682271b7402b80eb20fe044c90046058a3e50d48634113a8ce20a43399107195a2fe460e8c111e02305a02bc0570226263c2b185770ade15d45b68b4f16ca2dcc6f785a516b63afc33c8b768227015c089860513ca4fcc2b385091405181637b8057022627cc9f08d390ab6271c50184fd1e4a181450541138aea15bc2bb8057022631242848cd68227044c37bc0570dba03ac28e85ad18d614ec128858d81ce40fa089c5750ade158c02b8cf90246331202bc057022616344c3856b1306298c33a84fd1309163602b81130b1a1bdc199867513091bde02b858d022626242af89830ab618144c5458d80ae3954089c0570aee15bc0898a63168e19d427e8b54822715d42bb80570226163419986f70b4a3afc5a246f7866619d45ab458d8aea15dc2b18b490c0a2da2089c57700ae))) (q (ReplayFast.packedGroup 6 0x15a44ed41f583ea32a218ad1f919ad0bbe17785750ab62562177c95d0ac62a6a0fac5511931068667c85631405060e66c8419195105362d7904c821b011c9224009801244c40048ec903e900260868395001207d422b8183208900267f680090342043400482ef072a002418a814d08ae0cfa19dc223067601ba18ac009062a3b241c3433f83062a1a18ac39312310bbe1778919082a2cea186c3d320d1090e59a8d3e83df090c69d400980120c341ca833f03ea0d5c168837e80130e5419f81f506ae07bc004831507271bfc2cd8f3486af0d5c1c3c10d254d0dfe807817f05090bb667085691a51099e3318d690c2d07de849916b0e7506de06a8022821b043422b81b6821b06dc176810d03ee11b2086c1b704ce5364086433ba85a0cea086c1b7150e00ac37e810d06821532086c3411cc632d4086850f09fa0d5603787c48643495c03f42f3a9da0dfa0dbc1b700490b9e37e80fd2635099e0db833f004907d682a81f5036e0e1c1e086d3072a1d4465a879b25fa01fa0fac1b7029a0d5c1c3802516520d5424381f51a66192411f86ff159107d60db814d06ae00941798487036e05341ab8387004a2ca41aa86af0c3607bc1c982d1050a02340fa8267033a0f3c3fe87df0dc60b9c19046af836e05341ab8387004a3ea2243c1b7029a0d5c243464997c228645bf819d0fc642121c3c1b710060e1c0f782d1050a0024177816911ed191e94792608c7f4a3c69d46338c92326a30dc1b7004a05341ab9044890f00949808c2a884b0b5c11b426784ce2dea187c30f19d10c5e33d8564829b0e540a6430f861e3c44240905a861f121c23c8f1284872f5c1218abc829b05342818317029a1b4c18786c30ba105360a682ef1232040a1ffc0ab078905360a683ff03de0b4437f8b2504690ffe1ff909f084a42ca1ffc61b12321bfc6ea83fe8c3706dc127830b0719153627f8a1c882f19cc68f41a1834244b435e8919150d104e00d80210a5a12d2206c40d0e561e1a1e9c3d30826338220ac1f71511104e209841719610f4e20a8417191d0e36012904486d71c3c8a7433d8cee2852063c0c7050907d649b8a0c836f0e3419e81b703e90cf62a681f506820cf21a7d2691a310cf60fa80df00da0d3c623881683eb037c27f81f5062f07bc0fb8a8685e315bc50342a79faa28620fac34f01be0e34369913316760c5c78586c30d7a1b1c17881f5211e0b6c30d823510621abc3468dda847b332c3238ef30b6634320fac34f05b608f206fc38d0da60d3c1539133067a037c0d985a90eaa479c1b583b128ae13cc13d40df81be0a9c1a0834703e90cbe05c849a854f0d3c9fc80df069e0a9c3618f9d1d9a07d2153c34f01be0f4c3a9832f05aa37943cf817702f654641538c270c650f4e1a780df071a0b6c3a98c2707ce0fbc0d78103049a363c35142f3a3fa34ba12bc4bd07a507d61798a1c82bb411c78d863e82234fd454b856d12c9037e0ae80de820b16b42d7843e81bf04143a9838d03ea277c06f811104ae1bdc29d40df8ea6037c42841f58b5a04142d7843f03ee07d20cdc753033518ee1f78f8f07cd07d608285ad0b5e10fc1a790eb071a07d476e41058ea6037c1a7863b27f207b206fc1ab020a037a37bc6c10a42013470684428d5748443eb43538aba4d941a94633a3460f1a1f4c3e90c6618dc82843e9a00618c480543518096111206fc351071a037c1f446919fbe3d7c1348ff48aa74fa46858ce70aa631f2257c66d204e11ec25743119746313c8368c6c81bf037c188466d9e4e3c0c3378f2c8c7f411c78f453189c217fa280d0291e1912be83c90730cde40aa226cd031a2e16f469f435386a615cc2ac89f486a728142b08cfa84cf19cc5bc424d81560f1a123c673155d07a638785a31ab906a637a824c82033584a0a8f8a81fb15dc2af89ee81e73d3475080f281d3041c41940618a3e18141fe859880af0b4410c84af05090096012850301d10096030802501d2015c37e80fd020206a45bb410180c200949a340fd80c20094074805716da03f42aa8b6481d300940308b7300ae03a488c856716c903a6030802516da156c5b940618dfa015c03080e9020206a60d685a90a123b841854113a5024b9ca0486bb0e8d0406089810101d2009433b869114621554519411381d201840128ef50dfa0e5c226410180ae018431f80e881fb446408940e9804a0184281824680c3015c03090c101d1018608080fd01d206a4030802501d61bf433b8a311436040c29884ff14561c7418582e5272a1aac51c9219146906a61cb80e900c21bf4298410181fa00945af40e981fa009433980e881fb018498f8061004a03f42ad85710ce62dac6f78b4c80c3009403086750201018601280610dfa19dc33a9039145d04065aa856716ad03a696f8b6280c3091c012c06100ae43040808503004a03a412880610c3203ac0f481a91d6e01848ed810083d303a4012933c8203040437b80608203040401280e904a21b74075870110ca1f4c95f81dd05c644e407380610c32099c0d481e91d6d06a636e870110ca1f4c95f886d0ffe1f948ce81a884cf4afc0ee8a65257207a63dd89ed24150406074810280c30d4c02b80610dba07a4075870110da1ffc43287e501d20094081810117aa2aec1cd908504ce0f32080c057004a03a41a981010cf649042b38ab28203) (q (ReplayFast.packedGroup 6 0x314c367909b0cea30ca492c67718ad08261048c55124a1c9c8d68c53061625f42a392dc92fb082483581dd12fa3fcc159898318ae19d44468c32930709bc536497d873e2d2439391ad18a625de898830a924b1a0462b46eb8ffe4732346c35d10ad171e0048ae8841308248d68c52892f125c7944209924a18348dd8b490b8e1a3462d86e318ae19fc5369493172e08241d291888b8f002457485c718b203ac37591ad18a64d4c1f18b488dd7315c0ee90330dd5171e62b85c70dd719cc62945c79a92316c87c8be50dd60024574860d00ba4d4c3278a6d1692081417190ed0fba1f4c95f81dd03be40cc62945bf8bea1792228c1ff03d6008a1abc3a506ae2cf422842a785e20a9a0fac1f5191d114650c83a51349035e0c5818701ae53aa219c0eb017f177437c80be821b013408640bf8b5a02fc29c85dd0b8e14249a1851d0ce606821e1c10304b502fe2ee8219078616fc327949507f625dc360851f0a46171c29b8433091a3d74284897d0b5a1b44228823703c6040c05f497d8c320e5c54349778c321b442ee85bf043252544bb83fb08862d0c24687c492ef172454343c38bba16fc4be82190da2086c4bb94950c9e10b421c842709da1a34a0c85c7263a2d0c1e1951492fb0d143a98e9f296d25dea5284ff0b8d0d3e1a78ab51a0909c613887bc92d3072c4b387510f5603b69af80ec82bb146c0ae49678206385a4b0c7490b1110be217830a92bb0664a1b4941878201fa1a7cab5069d1eee772815c8e474d8c9c446ab8f760cda21dce1715ad06e60dc834706a70d1421d42338e46066a0dcccdb0371085635d86aa837306e41a983b127ad06e61a981b9042a01bc00b8120842b0d4c16d8755068a2c340dc82150466048400e80170405085610a894086a744c41a949598056422a13fcf8d04fd2556446833692a31b3438687432135250627d80ac926f1d4c6cc443b999224641854401a62610ec20049258df23e0c10c8f3e92330e4430d435fa1de18a4026835e921f31d42db8c5e91bb0e5c9da48619f2a12da411c447103b043c61646ab8d8a30fa342ca7903be2bd2266cb2d217a1332105c59f041512a625480228417147c105465d90461cba044cc9312c1019e1d5911c809f02240f880670866043c02745dd858e0092282c7d30fca1a72256c1e303e231047c642c780120b1a18accfd06290bc61788b74858f03ac16343db8e9223da1cac7e31eb90d562ee84ac862f34c40af42c7872a0b1c18b85af0da2435c16a88dd10390c5e163839507220c5c0d581af0ea6383484c8ccd1b9a10b4037808107b201fc26e9514862f0e54281831707b60b1c1ca81031bde44641c885050ea619741aa8e0c8a0b043c9a44317862e0e54163932507220e542d782c7020e06143559491099214fa1edd335058d0c5e37e81a10cee0bba163c3950b5e0e443428749062e435c1bf86b507b61d241c883af0a0a45b4163873a87b70e442d7874906fe4a4c1ed83910b5e1d240468e4b29fe035c43088f7859e10aa342c395062e1a1416788dd9e52217ea86949c8d0b0e5418b808d0b5e53fc42f8685059e3ca242fc395062e02342d7885e90c3521c08a80192489217e1c882cf232a0f941ad9486903b02342d794ff05aa53443428f288e571d4c84b437f8d6e47c218bc39506fe13fc18b4455935215bc2ba8b0686ff140c1ca43778dfa3d141bb435786fe0d5c5da410b859e06cc3df8b8102163fac22a442b87220d6c215469d84822f0ca53446d972242bc0c24395872a4cd41ca846d0cc3166c66a446d88da1174678446d872a0b6c5c083b50eb211b2324c69d0c910e561ca87530e561bfc425866122264bcc40e807e8e57117416d83950ea62e04284872b222617248a983548e57475c16d8b8107320e543a9908b0cfe3a8ca5b439588ba1cac22e884b0a120e5416a8b8107322cda425c619150d20ce7b186391ef1200e3318a568ffb1dc402f464790c621b484487ff0e5a3c141e646058c32191a030c59f00c108062cf860483fb07f410047e38a4248d2135c26b1c651a3e9f2868e8faf0024a8e47b7987a34723cfca7523fd1e1e1cb890e8efb00246cd475d832a2372321c4790c851d5e28e90fc8d3b030c724869d002e057a3a3d2b3245911b60d983910e92143c236472b8ce619e44ec8c8d0ad2329a0d0c1a10ab615d44f946ff8ea637a218bc6fd062d1bde15783ea8c6718cc33d93c68b130e443cd41e9872e07a21c0c6cf0e1e147c9888d8513c50cde1c085890dee0e0419b84190dfa3e4437f8117822e3e4237fc11d07051bde1c08589066e2faa35ed36322ad0e061c08f1916820e0637e8337143a0cdc20c86fd292d0cde1c0833708310e0637e8380887b212c76d442b83560fba179c6fb05e5042610c8108820310f421581008d5f4cec2b88a688d5716b47f0469d836616a41c8875c8c9306cc2d4869d264d186e1d986f50f6d15362d1870f03c9129e1678ea2890f138c3c5446d89f61aaa22bc5db27451066012862d2066429416d859b26260874573835b04690bc62b382f0882b1bec365832900fd0dae3a8836a872b27a4626856f13950e4e0419236817f057c05f427b9ad209ea123c24715650e1e6b0852c85df0bbc9b541c3894e47b40e1427b839a218205fc757017d0116022827a86ff15d4a2343578ade267a19fcca9191e) (ReplayFast.packedGroup 6 0x95c7af9007056213842a180ad0bce359c73242c393e203ec06c81151f863e840c6848b2006401426884911df602dc23a806704ae401c27080ad050e3aac2a18da90bc2179c1de85a31842166212bc54504ae17e208ac0d5009604cc08a403d81aa00f409a811481b303ec21680d9200211a477d84850852473c8e9840d005a28748ff80e700ce002402f91850eee469408d8aab08e62fb416d8ff90cf602e4161447385c646dc887442981f603642168a1d23fe38ec31690ef272e4c4c36386b9023210a2234c0fb085a04d450e442d9dce03ec0f640d981f603648ff81eda02607b206cc54301b2400c2168efb08d2019c26484c11ebe0d1c802446981b2400c23f80fb00ce27c4a2583fd200a0d1ca608f5f102605cc3d48fc30bf24e24803442d809627c409a806e84af45eca60424f87863fd206cc0fb009635d41fd8e391c76093c12b862501b2137c869425793e203dca4c8238849f03ec0258d7507f6100422040fb93e203ec127900104ae40141fa842d1bda4e2480390030a5e019c23b8545060608243ab8fc2885b041c1278257200a11a4988900101f6019c2168d6508e612747af84bd13a6156c4ed449d81f6095c802824f262211a4216804326aa3922239c49d13d511a623a900107ea14bc03385430ebe05fc7af8033097a106c402880b101a1de4a608ea708a7400c2478efa885b019c2f189f7200d095e07d84dd049e4c44258802100363052127c0fb13e2360c1278491031340340c4424f81f627c46c1851109c60626804824f0ca20fa40bcc0eb132903ee71c8e3b02f21f8c0c4900309be095c216804b0a6e10dc85890d31c1a0e5c3be82390f1203ec11a869f08d1095e26f87e30b5627c471c8e3b294a4c4435d86c50d9214743838ee508e6480c34790d90296401c610873d047a17741a741898fc614bc03382571f86114c80094a5262211dc1f9851d0606062480384f10bc1114e12b8fc30a5e019c264842d098210dc7af900507ee0da477d847f068e473c181854326ae401a1b4c1350f110d1e23f82b0867f11f4804425782f238ec706813304ad0ac61588ea684af27c48084179820e05e20c4cdff200611dc1048545218a401a0bcc4ff0b56482438e80db9c7238ec812406793e238ec0948a011f86019c77d812f1f123e4c3d886fb01b605e40dd9011068e287428e8e3723f61fca0bcce3b14023f0c0338efb025e3e240ba8e39216d036e71d8e3913e204a45008fc300ce3bec0978f890a1206ec80881771b49019e5008fc300ce17ec2fb81290f1240044f881b301b63e2488f817900de005c00d8121023e0da48ba81892152137c0d8881527a906262999003270e11dc1cc8c4d17c6312c0158b3282f304a43c4900101b63e240338a011f8617dc80381791ebe123c8018e21101e201c25f89f881b728047e180670bee401c2fd81290f1240049048161091e13f40048fa1200606547108189101e53ac2f7919b01a2036c25b8a1102a1019e094878900ce3e24004818903370354a75418994023f0c9668f9280cf04a43c4900114023f0c4f880e70a6639fc8088a1f00ce1c6c2d785a302ce3e840c4900509ba0b7c0cd418982f23d7c09484bd190a3d142bf833f200e4324383406782521e240738a011f86287c4f890111cfe40040bc8f5f03120374a2794ed0c36019c1a3854324de28742be852508ea123c7ba9003216a095c802417994023f0c0948e3b02e6058c0bd81791f12286450184bb09861324802900107ea281477d8fc708ea123c152900309a227e44029361101a231483b8452940b28047e181731409280e5008fc302e63e245018a1914023f0c0b1817302f205ec094940b10ae4d8250cca011f8605e471c8e3b216d28462bf9004940f448411d4a05825e3e22501c12f1df52806500812d1f11280609481311df61e2406a812902623bec00494eb259a488208ac009022927d6a6187750f5245124f9c489201127c606480cf047527be1bc8ff493db371c6e2872493d3103ca0643e381d60f8a4f2c11b21aa2872354c189047e1aa24f1c39715aa3f341ce886510da06643f287ff1fb20f341598147202a3ca24ecc1f3066d26e60158874870f07ac0ff8386936f22346638f28936b50545c145d58b5e0e5c45285d4936326c407382410fa21f4c90a87fb25920e9a4d8c5af011a0e5c725818903323f024d7c39d011a26bc3fd87d30fca090491e94a6935f50dc92f819905663f6444681471e7926b6a3e872493570ebca4e84e3285526a6129828093371d4c2c44999868a250a4cacd410cea19dc3398cb71586175469b498f801209424c5c9750cf225b24c4c5570aa225ca301c6d90c0649ea4c3c6fd00560b1c1b147d980ea38a23e1d0cd0f85112e22587d9044e08b41f48fe9201252ac82c47d99e1e18c478645c581a615fc2e243ab868a4fe2179c7d9035e02b2033c3ab070a0bd41798066930b0e44367870d0e9242524c1d4610ed125f63a481b326e524969a980248e9f445412045c78dc60c7ca099126859b0b8c1cf913c8413171c49282cd18b208245f291ad12aa314a166c20917ca0e3c166897d235a314c3a783b505aa44145e6920f28011d3e104874f17c90b364be8209059a2f924bec20917ca46b4629830b0d1a24964928a6c92ab0b3c0f9895484132494536820918b61d1462b870d235a))))) (q (q (q (ReplayFast.packedGroup 6 0x24c0c983dd1ffe3bec60d8b8681b7010c7c480971f42034c0338dd90f2a036a04bc09f1ebe02d480384c309ba058c7e184b30bda010c7c4806707e20ff42019001200614cc23b8545012d02d62c783ec813f010c03c80b51f86027c80380f51f42163c26e81b1096903d605a8fc300863e24069818d01b61e543cb812b20021e94851919b1b81036e3d38176816b010c7c48067016a3bec05880f5200611fc75380db1f421d940ba81232001036e05a8efb00ce03d4801847f1d4e1dd44138771100e1dbc406849501b6401c0218f890b1e428c4ce90010a8614cc1f98fd121be15ec86784d90cb2180a07ac495016a036c8038efb01ea21dc7d040f58162010c7c48765042a400205ac0f5091e02d207ad00301ea010c7c4806713e204e40378017008204848008de7236903d680180431f12019c23a8135200240242998139020a401c2a28e21101e204c8b1882701ea15ec7d0802b289d041609c86091a36287c07589e6813f125406d80431f1200bc03389f11c7202cc0c885ed1afa068c25d81350f4e40048ec8e212006123c04f40b59c7227c404f84c10f9e2cb42a580b481b73bec0588058816b401c0218f89200214cc816850316de3e0c50e840d023617746258cd9090a17b477d81391f85027e2728b2d217214440b2836a80b340140218f891df600a403389f109ba016405a851108ea027c02d40b580863e2401480670976130c2608f5f2002121409f40598a06010c7c48efb0052019c02c809f8ede203475090011c42496c801407d813e01f4804409f81b6140c11c92eb18fe01049f6843e80fb010c7c4802f009a3f7c805807d1ff201e405a809e81b7124411c40b58d220a7413083c2813f010c7c4802f009a3f7c805807d1ff20b44165809f052a093a04fc06710aa3bec00484911fbe010c7c4802f05b60b4416583c31fea027c30c81c51d423c8204fca551c7238ec8e78a71020a1a143508a41073a3ffc1ba8e0480fb09b414787bc809b010c7c4802f05623bec1168ff9009a402c1478270809b0ac477d822d1ff202d40218f89005e01343bd807b04c209944b48ff4809b138c1588efb045a1e2424889f100fa013404f851101ba100204fc4e31ff227c405685eb05520abc7fa8fff04ca06940d68fc2809b138c24889f1013e1a6c026409f898e14442d2843e809b12448e780431c7238ec392804d113253ec10490030a8a401c71885e8809b0024248804d088a00841cb8a5680fb129427182b11df608b47fc80b50922010c7c4802f1f42034c03e826103e6078c03d91cf0f06469415e809f0512053c7fa836529121e2a03ec0431f123e8440682b11df608b47fc80b500121244026802f00f2019c0c084bb00fa1dfc3ca884101ea14bc4bf861901b506060048eb309c61e24248804d008627c4401851103ce184c47784411c8a0fec8028b15200653042a18545200e26740c042b180863e240178067027e19f442a425787fa419485c42158982496a0bac0431f12034c3b78771094a47dc0a889f1032a064c8038fff09ce3a14890817483633f8c8ae412b80863e2406980670256376477d817f826a40020bbc9f1235213740218f890f3a1d840bb8ff925d20a841b3417780863e24069818d0f3a05442be89f12352058480580670176068c2f590a32002010c7c480d309ba019c6ec85ed0f22401c40685e121b2150c80184d91fa1058603382a3055e3fe408a8ffe826b0ff4020849120cd04ae0218f89016e17e43b29007200252fc85190030afa11fc09541238afa428a08ac0bb0f1d03ee7108c791bb1036e075866681b300b4a6140439c7638e406c80db1ebe27c402180fb01b63d7c06c817d1c7238ec31340fba15a023a06dc1231f4205ac08a8fc301f63bec06d90010096036405885eb00ce27c409a8161200611fc75387710eea47dc3d481a30bf2063c8038fff09c23a146f981759fea2c8c7fc41618b52122ca7d917513be269a09ac027016238e471d84bb00fa17d43c090070f5217e2091c1151f8603ec77d80d90bd6019c6b687a7243e27cc753411581f63bec06d900101b205847d08f930a86514405880510bd6019c2fb90a3200e40141a3875d20060a1c26f81b081f7036c1b4900081b7103c06c85a91c7238ec06d80fb1df600f409a8f4d0246085429c40fb9f4200cc06c85eb00ce121409f84111d4e12ec802877509ba1ea46b68fc30bee1ec47c986fb2a36514485c854e81b7103c06c8e391c7605840b58fc301b63bec3b385f5200d036e01e81351e9a53b206cc06701f6036423a81152002095c06d84bb09863d7c019813f007a3bea09fcea701620fe206dc25709ba03ec0bf8fc302ee05d406d813f001217bc259417f822a400407d80d902fe0ac401e849285633d7c059803308ea019c2478efb1d4e1dc48fb84bf00f905fe12b81152002036471c8e3b02fe543c0b9817d02d209847e187250d423e840c690090d363fe4039900b01760a3c6b8864308a5095e08a900101f600f477d802d01b211d412b876f13e203ec01e811501b2124c26f80ad050e0ac47af817f1df6014480290011c7238ec0b9817d02d23f0c3928fa1016e1d9c0c685b5200e402c2a58730856303ec01e81151df6400480280670821095e77d806700bd045675089f101f6036408a8fc30916400c2488efb08ea019c80282c302d2) (q (ReplayFast.packedGroup 6 0x16e033804300723e248008533012a004c802805f200e0fd477d8029001e3f0c20d8805101620043bc87631d4e016c7d0405f805e152c026402f809a003c7e1809708d6101402f802f200e17dc03e405f8072024a017c0431f12025477d802900ce017c1048013200a134c017803920020fd40218f89012a3bec014800f1f86019c3b787711002201c20e84a30c3215f42de91cf062206b44e5402f809a025c235801b00724004009900513e238e471d84bb097a00bc7af409789be013201cc04d216253ec26f900907f6010c7c480951df600a4009900500ee019c4f88039091202b48038ee7050e134c04b8fff032e02840e38ff90172467a050cfff200e0134869900b26ea1d04394860d014632042ee8c74812f013426f8095001e281c7e14095801e3f0c04a81390f1102560078fc30272010c50f8f89200214cc026848f0026401403389f100de3f1c39989bd00363d7c28d84bd0e124ea44e689e1281a19ec088404d801e3f0c009900500863e24033900309a201340c481390f12400450f85331fa2277440790091dce458c4f38dd9005603445c3407d80864b0c0f6879e80b7058c7af404d8a86400c009804d29ee399402d85a30b31016e2a290070a86003c4ce8fc2809b400c2a29007009a400c2a290070a86003c7e193571ace1262026c00f0bee3f0a01bc379288900be6f68eb90ba1003e017900100863e242998037143e036c00785ed0b62066462185a919a500de009900500ee00bc800800f09a6064401b80971df6010c7c4853307ea019c23a848f0606400a01bc037050e003c0268545200501364f88704806f0254017804d1df600dc77d9001001e06640218f8900ce05142f68533090a270488f89bc806f010c7c4802f200200dc007806708ea016c3ba88270bda1e4a026c013200a00bc80083f5001e010c7c48067009a11d424790e72005013603e8ff9050e00bc800800f0b62004c0218f890142034c7d0804d0eb64574801941f08ee0822050c07d1ff20a1c0179001001e010c7c480670eb603ec801407d93e20a341478fff0296402a026c9f1050e02b4271900b05360a544f78ffe805f00bc02689f31df501360099005001e134c0218f890bda013403e85c51f4101f63c48041005e11d471c8e3b01ba01f480184df07f653ec869802322321524a4d857880fb0cfc017404d8a861514a7d9002805f003c0c880670bda00bc0d180b301763d7c7fc82d11af100be3d291f7005e13240218f89001e06442f680a11df612446bc80411626004c8048235038e0b5c06084df1e424cb41f48c76805f3d7c02680431f123f7c03e9061005d028601489f4801f401c0099005001e134480184d5201603d40218f89020a3bec01494c30eea1ea405084cf13e205840564105a00e004c802800f09a2400c07a80431f12123c01c90010a66152c2108dff0e12007c7e29009189600ac09340f588ea00e4049c0db2001003e007900701260414800409381b6003e007900b01263ffc0c790070026401403b80431f1227c407a8efb005202dc091811e81eb003c80580931ffe401c4f88115024203d4091d1570525048680380552006152c0218f89297e123c6ff90011f8a14cc47a4115817600ba07ac00f2016024c7ff818f0026401403b883b0f46019c08a802f8d3e3fe2007c0931ffe063c8038013200a01dc0218f8900ce19fc14d800f200203d47af802f0166048408f94bf200601541fb90f10b6a112c3d181151ff1047e028811e8243003c8009007020b52fc19f900281eb003c800900713e238e471d810508ea13846bc84c901e904160498fff0536063c009900500ee010c7c481051df6014401480b7023f4564a614105801e400480389f11c7238ec2708d790992124407ac3970bea1442007c0931ffe0a6c0c78013200a01dc0218f89081e14cc04b8efb001e015480180db143e123c47a400f801e036e2419008801f004c802807701263ffc0c7829b012e3bec0218f890a66103c803800f016602ec7af8ff92012036c402880d1616400c247822d0be23f7c316854122fd036e009900507ea010c7c48533006e433c20d8621097601147ef400f8026401403b818f0536025c77d83f500863e24299803700ce477c93c85b50f2a4a148f587a3083612ec25e8f5f0076502c13081151bb23fe400780c1278a3fd204bc051090a02dc8ac80d88127401c0cc8013200a010c4f884e11d0a3fd4049900107ea025c77d814500a2121405b80d90ede487c400879920161f6442d818d0afa3e848ae80dd0c2a047a04bd00713e2025c3cc900a813f034c7d040978126401c4f884e11d0a37cc7fa829500264014337867f00863e2480085332012120c04b9003091e3d242a08c48812f2c2c3188ef88127401c4f884e11d0a3fd40099005297e400c1fb900908fa1e646f9900b1e423ff41f48ef91ccd0136026900880b321740a487c68027010c04f8f5f00b200ec06d80132002131424682568027036c04b8fa10126401c0ca80431f12034c0338dd90f221294009815081b7024c803900300b2010c7c480971f42034c03380fb02fd01660499007013e3d7c24a8e391c763bec02c80b9016e3fe43448fc28127027c7af84c31f9240042c584e700863e2404b8fa101a6027c7af80671c7238ec6ec8791094a036c7e1817b096a36aca6a857d02a2) (ReplayFast.packedGroup 6 0x41c42ae8a1d0a3a14bc2a181951e5a00b40d185111bda133c83c8dc307e6203c4039265083d068e28e80cf1e9214e20cad2090a790626004836281af035c0c489a0832746640ee8322831f177c6b380ac831b00ac3804189831237ec4a78677134506264d28997066e19f40f9894e830319d433980eb0dfa17ac393818102060e2c0c689d50616048c7c88189139a2b5417e94a313a106360c0838b0bd6040c388867301d6021c2ea89fb0b6e2b548e488670cd2159c41589e105ea1bfc012418181d606043e986770ce6063400486fd0bd61c9c0c7895f02462a8a0c7c0431bf602344d089e3249e4adc4d9418d8cea19cc07589d5132e002419b804303ba3bc20c4cdab1f21060636b80eb240105fe4e3817f0ce603820bfc6770cea254c6fd89ba82f7187c19b405f80be1ee20bbc3970725036624280d882eb16841aa4165807e0cea0b0c3970b19053e5dd82ec822311d4088414981c225dc070830b0256275a09fc02b15a90386944814917d203843468c7281c305245f482d50ea604fc5cd838918ea31c40758ad510ca20a40708c45029e1ad40b0816518ca2e041d693d682c3218c8448c752276160c1cc94ad18bd053e3a980e1188a0e243cd92f1029e317c4108c34829f51ac0b28c64829305241e4814f004a31ca0a7c149169a04fc5cd83890e22229463a800905a21f04576867f0a8e077492c84cb050905260a78be9226205220a7c13f217e2e6a0a4cc75027e2e6c63986d700561c040a4886510c60e6441490891fba051c0a7875118ca31c463a9259010e317c48785850cd2407a0a7c13f173605241cc8fdd028e31d436b802b0e02219441483890e2249640a780871c1a319462f8edf188904fe0b0813f256a31d41d2817517d205ec3e8924f03ba05dc3ee87e5074e08fc6c090ba82ef05ec3e8924f03ba05d45f48c75074a1b8c09f82e502ed05ee63a83a50fb605ec601820882f705d45f49109027d05d663a83a50dc60b9476c813f02ea05ec4e18c751bbe443c58f80e7188a16b444c82090b7a1b9c62f417598ea0c641b2887910fe1f4c3f287ff08be421492f81dd233a05d20bdcc751bbe16c48918c651e624b1c1044177863e0814986413f98ea31cc36b8365101200ac38088650fca3bc40ee817717d24a243a98d81047e0e9c1cc813e82ef31d463986d706ca2024015870110da1ffc43287e51de207741ce910124be260c0bac23f056645f4538416598ea16e410485b11ba6243a0b0c00915d9053e0a48c75073a2e6c1cc82f525120e2c1be825318e219d42798c34829331d44dc814921e631920a4c5b10ab6243c6e98208827f0d1458641398d02481209ac273090e1a8a07dc05d293a138ca478753071e37ec07d850d1f22470c09c9515026a357209cd48f00ba37ec07d850d293a138c908886e826b138c16a838f29a2319c0bd933e81f75274271875329021fcc07d94d11a9a26ac1e3412b83e6464208fc11f04a219cc33a8b191bf62bf2091cbcf0615047e8a88a22822b1474411411387120b244d44105848a045408f8bd3020a044a08fc1150d5607cc08f4121868a215a08ac121022a2e545e94121822a004c5cc90130ada267a08fca490cee2f4208ac11517a62e6408f899f0ac24b1c5df411f822a404c5e94115973215dc2af899f22322efa089d013133d041613592c70026155c5df40fb871e0b5493140f590663e02076cd7b1da611ec76340db8352036a06ec965145203bc54b40db97b2354473d86bb1cca2a1206bc6731345017e04390488087010c06e8f9912ea028c06d805f1f3225d405180f4808703ec4b680ed0086035c4bd8f9912ea028c9b840d792da09ac06b40fb84a24c7c3c240ed897603b44b980a3131503b6076937681eb4b1c06d405f9f3225d402f8043061503b6021896b01da4b1c4bd40ed9f3215c44ba80a312e5010e96380431f3225d449b80dd938a25b206dc96f131225c206bc67912e9010e021897a81a342fc16340a381a2028c2818dab0a120c2c73b8bda81a3028c2818dab0d9e0dac1c8946b0b3a174c27d92d7022503069ff8615004902cea298628814702cc3a880a3128902ce28480b30b361d62059d2a31cee175c18540a38bee02cc7c785fb0d9e140ca2e80a30e2e02cc1ea87510d460a84a35884e81471b3c3a890b701463e3c71386a28167142428780b306162f348f240b38ea243fc73b86ef20260492051c6cf06d61d4428184fb0bf626b2050c3e9209d027e3f18c3a810f140c0438102812f03b412c40878b420e2438780970e4a236c93682d10d6a0e241409129010e0aea04bc719011a16841c4870f0d4226a4919409582b6168c6aa87350d6a0c74a5683930775024e7e380d680fb37ec4ec40679ace48ca02fc2510e1a19cc4ba85d51299010e128894d004a0944339897503e60cdc355896b0abe010c4b8405b8ade338a026c5af072e023435492668037008400d8202808704742004039873a2562009c013151e335c8c686751bf6321a017c39f1fe5004e33b8cd6801f0134017800f09164002007c02f08ea010c7c480951df600a403387fd00863e242998067012a3bec009900507ea00bc0148475001e3f0c4039163083612f47af8163013e3762017c0951df600e48008485005e00e4800804d001e3f0c0218f8900ce27c46f38533137a016c25d81ad1bd9))) (q (ReplayFast.packedGroup 6 0x27e094809f01921cca04fc12905b601ee0d6823480c3265407590351ee2408478a82890572293456087cb0f92092491291f7093e003c11180a51fd101660e8843a80af1c444a04023a23216b444c800522dd007e011801f00650146941828480470e5c00f85f3258e008c966843100124464002851d25864d540738025164230945068b791a520b3469f4023a58e37bc30280050049007e88c80050d6e147436186bf22de322a002c023000a078c08a4005a232008c002801f00671d4c889401f8e260d144cc86230101001600f80230202018437d851d0da2015c086822b000a09ec3898d9116364e0a002c0570046032c080801f045600143888713009200ac4ca86a3136e03ca002c6d10b5a1bec03080cb0202008c00f84ad1f2a503407f86d10b5a1bec03081010046015c08684ad1f2a5034889869b080e147429e8221045608bc18c854304c2031c03d84cf065200cc13c8169021e49640288c29015e0c3c2578059000a40f424d90408067008c88c8057045e032c08086fb00c208ac2a186d10b5a04341cb84ad1f2a101c06380af00f61384194940d1e9a444c34d851d0a7a088418c8261013e06541b28032815f02dc05d8f0680f7150c36885ad0df6018406581010046446402b810d072e12b47ca822b045e101c063940d1e9a444c34d93550a3a14f411081e30632098428880af010605dc04f8281032a0d9477780370b7e00ce92c830f19da3e5c14d872909b61fb43fa87f123ee1fdc3e6868b057e03d481e803300f5043602b801f0046040403086fb0a3a1b44086827b0e2608ac3518ea1228d043602b85ad2232008c03086fb0a3a1b447a6853d1d1650440b984ad045604347ca840b092e104a086d40d0fe5015e01181010a3a16b42c086d10df6018488c8057039a007c13d91d081ff00ac4ca80f38c7e196c9b440c79fb63bdc7e98fd7065e3f2a02bc70d0e22059404040499d3e08bc3e2401f804607c400f86d10df6008c28e81cd072a147403086d1003e39bc37d80230202110c2d6853f01fe012200fc0232232147438a858100ae031c00f80f301020884011911900ae397c06340f384462e2a063c6bf0df6031c35f86fb01521ccc040832d0ca5031e98192d280af119c28e80230e2a160435f80610df6322c0f181b68047446402b92cd0846147440e905701fe008c108851d00ae4b340638f7508c2123421240c7818e0b1433540c78a3a015c0638def20ae4b34211881d01fe008c36886fb1f920c840eb917c818f031c02b80611f1604540ea82cf237d031e06380571bde018437d851d0da21afc38787150a724c5403f8b1d076202b4230854f082a20442e58ea2818f015c06386bf175d031e02b851d0da2361408a4057818e0e5c02b40c781e60e5c28e86d10df6043406381a7020201847c5861703ae4a6a086c0c70a3a03cc1b9839702c503ce063851d0a7a040403083970cc6070c388810d01e5070e37d86d104ce3e2a087cf031dfe19b40e140c7872e040403086fb0a3a1b4408e92cd0096031c0878d690886008c0eb9266821f1c3c08783fd2719058e38880f2821f0204915807e8203043c0f9811d020218b2087c6bf2375032e37d80cb0e2643fa065c5ad0696018437d86d1041e35a47c588990a3a018c1cb80ff125e359401181cf03ae07544da827d1c020a840b48e0480c3032c03082f7021e4742079c2d1018e3372065c0611bcd027e168821480c303cc0b182f705f2027c01183fb084e1bec28e80cb02d201842a793552155032e17c809f02c60bdca268b8f01960e5c1d085ad030903ce36186d12159027e06582f5013e03cc566409f85ee0bd41cb924505f2027c7c682d10846085204fc51d0b56027a0b1c2f705ea0e5c08640cb8d86444c2fe875302360bd41cb816302e6032a0b1c71b02360bd41cb936102c6032e0dd80cb014e07b210acddd0501031e7e380c700dd083e3af871b1da107ae84685df02a6019c3a2945d299e063c06181eb019a0024386811b023a0404994914883d71bd438686cf072e44fc6ae81eb2a3218941af82f5251507b679a828083930b1c42641ad844e1d4c0d6839104520cd41f341ad845206b41c882270ea60fbc06283e70556215c05687b71e7209320e2cdb71b721c920d6c1ad041e00641c882291b92031466a806e835b0e441148831248d05fe2228047050901a60d6806918fe05fa0d8c0a324b101a60d686fd038a155403481b10aa619e427e8c8c836319cc034c1ad038a15540d8806919be13f464441c58dfa06c40d681c50a12154a0e2c6730cea01a427e8c948363028c0d6c1ad062a1bf48ff867509fe02220d6c17f020e06c40e29295054a06b20e2c5710ab6082413b855b0ae2082415281c4835b10f433981ac838b07142ad9294838b3cac9a241b182fe072450f8cad086e1abc291852108a205ea0d0c0e10ae206b20bfc17f03da07140d0831326ca10c437e867723860bba0d0c1ed036207b40bf84fd0146116c33a8563192905fe0d08d390a1205fa0f6c6731a7205fc0d084fd03da158c79241ed8ce634e40bf81a109fa3c8a0e3c6f507120ee48b292770d7a1cea0e2d3e107a21bf4051838282ff05fc2b182088363028c17341ada63203820d4c743034b0b2442241a38e22327466785a321f506567a6819520e248242428f2c832b157450e851d294a) (q (ReplayFast.packedGroup 6 0xc44544037802201aa018c673127a37ec33a89048023018404f8037020600c4008834b00e601dc0388e971ede02bc7d740318022031c01b807300ee01c402b83c10062028447188bd073e3ed47b9816f02e21d2c6ae93ad150d0286063801100620f0402b807300ee01c405088c907363ed47b9816f02e21d2c6ae80f48143031c00880310782015c039807700e20e747da80af1ee500c60398077119a23cc47588bf074a48ec3f487eb105a21fc6e591271e6223a42d8941f11cd004603980110b6200c489880a1119a22fc91d90e31e5d02860049131006200442d8807300ea029445780a11159029601b80110b6200c489880a5018e0f0485a8073014e041445e839f1ca23eb40ce83611105029e039807526ce47a436f86e303ba077c1709033118502960398075014a226a018c0c7002242d449a913111c623cc6e786cd00e601c41e088c907363d443a583a91f360674449807306c23eb2008c075014e032c00880711ed205c473480308197031c01b80cb01c622842dc92c71139038e0718037018e032c2dc874b0cee1c0c48d40cb915619dc4a440af82e200c2053c011006e1b3492480af02b216449be86ed0dde049a018c16f1149004601b80f3212600dc0799091018e01cc03883c312ce097405380ab004207647578db505c24d2c07f8011020218e40188f4a802309740ec916b00e601c47ac8fb701ca0044065862b0b7203d2080c25d03b245ac03980711ea63ecc00887290c5603d207fcfbf1f4a18e47dd40f3806e03ca072c8a101c719dc49840c781c600dc06380e501e700c470f40e58e861ba40fb40e38e861ba401b81f7018e038c9bd80e50b1e0c5a072c07100ea20e48d383bf06963d92063c0370e861ba4039807700ea031c0fb8fa6818f00dc06380e38e861c34366816f02e21c92063c7430dd201dc038807503ee3d9a01bc0c701c600dc072833081c7038c0638e1f006e039646e915c81c7038c01b88dd241a4b046df80af01c64b0401b88dd018e01cc03b80711eae3d647a880e50e52008c47988e3125624541cd8587119220bc3f58f4f22be0d0c45d40e58e52032c49a85b31255038e46e8037018e03cc87d90c90d9a01dc03880751b463d9c198815f01c6039400e86cb01fe17943a1928a81ff01c403b80751ece02ac27784eb11963dfc7bb82e10c623df2079c951215500de1cb8711275a03fc46e80371fce4b1c2f14037820201dc03880c71ef601d47b38255066200dc41c8f7301e60454087410181fe0d640d140ff81fe237497940ff818e01c407f80070e2201dc086810f2822040208ac07700e21ca42718f7e821f031c0388077066201d47b383791ee61c4446e83970bca3dec45282d701e6059c7b68f5b079623a42db88ea821b0cc41cb86cd00ee01c43a1872502ce04067ad812d110e19d444740ff8e22031c07f8101066103fe38888dd018e0e5c07f84b526f618d425b840926160ffc080818721c216b42f7410182da327207fd411096903d649f86731291032e473891f073a2352063c0c70dd2020c0d49390818f031c04680cb01ea03fc47e8673120503fe33a8679127103d63a5808d00e601dc03a81fd03463e9c13c8e3e81e7241c33a894881970e5c9da80c71b9e1d2c889808d00e601dc06588e31256241c48a8587105e19e43f5893f22be07f445d40cb872e4ed40638dcf0e96444c04680cb01e623ec33a892681e71d2c03980771b9616dc417882d0fd621f407988cd22be3cbc4588e5b117d03ce03980771b9620b443e882f0fd616dc03a8e2b1bbe44c445e40cb80e601dc03a88eb1242041400992291c55031e3a58171072e1b3403d8724813f027c1cb807b1d2902be3da815e80f701dc03880750e221c3c6e780af1b2a01ec6d140af9b9e492c3878711011a4a7c01b825f00fe02ac25a409f80ee01c403a809f1b9e492494e409f80c20024284809f112a19f428188b2813f3a54571809e814b225c050c6e326cd027e1c580af014239dc1c580af0e9a029404f88d50ac2233a04fc09f01ce39ca050c0ef013e226c05180a0815f220433d80a311150296472890911a6457c3f387df12f244bc46040a181de19ec04f88d880c324bc030407b8f6a452a030c94700c219cc49e406181460182035c677128d018649780af112201ac4708061075e41f2030c07700e601ec030892f125202844898587105a21f44a580af112201ac47080a5123a046c4639207073206aca688102814b018449780a10aa2244a035c07700e601ec49789290142244c2c3882f0fd6457c03540a1925e028403d8061125e02bc44881b5117224a40398077014902be030807b125e24a40398077001222e42b48913266a252c052cdcb105e1fac8af86ff11c1028699a894a813f207c8af407b925e1c3c2d189470ce6079449e406b801222e2030c92f126500fe094803f27f20e1492383ad0dfe33544978a1c80b31b4450e403f80b20b6c119806110ae346c094878901923e0c035823527aa00fc284848f0406007410984650d7614e41eb406b80c204a40d6406180b20b6c11d93951c363b045ce405985b61d4c3518059102e54bc48c914280b30b6c094807b07920b6c68d885700b2027c27f940b00c201ac09480a109f248447f840a184460294035848f09f21424050942b2022491a052c2db1b920f94a2d84f92855) (ReplayFast.packedGroup 6 0x42469685750201042601580f501f603fc199800515aa04245774101942632b463d40ff81f60014015818d0db22b5407f85710202118c16c41018daa038207fc1db1a5503ee0158ad502360bc207acd6703d603d407d80130ad633548e740fb83d6359c0158ad50ace15c466a8f6081eb07ac00280f50ae215d48e78def223230ba07ac00503d6063436c80f5272a349207ac67b08662ac2001c0031b4103ce00192e081e3000c3c6401580060052072c00310e1038e00191b2819713bc39b85e6818f140c0d840c183562722059c745034902be21a859b241d029e1c283af12f9028633c8bf4813b2a9404dc6771a2902660f986aa812f026c691809918c602741358d190fc2025a04ec4a11a32028c04d8d2319a2344c04e89fd106a1544679409d8136348c6688557258e33ca04dc09b155a19dc690409b894234646fd84a113b2346204cc09913fa15dc2b985611a46344c73b8cf2813302646918361106a1c2c67985591a25026604c8d190ad615c42af8cd11a2633cc0bd8e0903ce184a04cc475013227f49fe85770ae615846688d231a2633cc3a688b71da245ba04cc09901360d34691409b8abe046c6794099a026177469140978cf23282048c09104d209b472940919c2a099470c407b80ca36da03bc7190e420fac52940758c5e03ac33240739a7e036c694407181464a42033d3350245015e0338a150ce619d402b8a0c80cf0cf44b24061811a4d6202bcdfb13b500463a281e8801b039c026400b847a3fec4ca40038006002c00686791205003633980028017000c3398003001619ec49888a70022015c1e4802500d2159c00289108017004402b83c9004a002c432813f012e2522005c00910521f942d3800300e601dc030867b010e229c4938bb10b0e1b444884003801a002c03980750006252402b80110792009409f88650fca38ac46f8829127201dc0518087228224c2006c01100ae0f24012800b00e601d40018949027e21943f28e2b11be0bd441489390d9e03ac03b8337014624c46e5892702b640ec6d593851f620cac1c3400b8006004402b83c9004a002c4248867027e063449f86d900d20b84033801124060ccc47c856b1229002e001800b05c2003406380678022015c1e480250df203ac03b807100ea1b3c3069033043601ec38882f500ce21848178f7d04f21eaa03dc01101d601dc03a919328ba40ba033c70f0c1a02cc7c190330d9e004402b83c9004a1be4075807700ea0bd47368d690a5a19343dc81cb205d0036008805707920094001800b05c21bf400686010d4a1a9c0c688650fca20a4103805700e601dc03a893f2342236404389230b0e38b4486931d122d0036008805707920094001800b05c201dc03a86710cee19fc006893f1146019c432813e80cf01ec02b807300ee01d43f288291c5623641c480871246161c6e5890d0be624b2006c01100ae0f24492400b80ee01d48f0893f0cee19d44558dfb120d000e00880570792009403980750012000c43287e500160e641dc80610cea0dbc03388d080174e54170800310ca211c3f280090022015c1e4802500160184530800c8017002c00880570792009405181eb22d1003603b80750141002e9ca82e10006219442387e50012004402b83c9004a01dc03a8939014e181c1dc8a610ce1000e0088057079200940c686d900d20b8404b800b00060bd4657870d002214a46788eed1e39002e37e90d5023627941c08f1c800702bc8ae8b250196004402b83c9004a063436c82e100d20c64006825b1196000c872920d0cad000e130800b0006026c03980771f3e3e8c0f0820c801b004402b83c9004a063436c82e100d21b6c048809d0132026c039807701560ef434b864501823e8c006854b1f71032e0088057079200940c686d905c201a405781cb164a385c8c9950904f202ac8ae83310183439491c8656815f0044075915d1851025e008806b9fca01a202bc01100d6025c0758057015e49344614057802201ac02b82c70ce604fc4a48cef018102be008806b027e00ac04b8057127e33bc0654097802203ac02b801100fa038c70d807100ea025ca8b87af1ed5025e02b8e1b09c64c4c008875300fa02bc03b807501e212e404b902e81c7004403b807101d60cdc31684c11af23df2065c7010db20b82060d27b05c102be0358057002202bc09f80cb0a9a0302065c67b068a246442b88aa81834cac49f40af80d6015c00882c70a9a230c36e80eb0e020042052c6cf0b1101ae02b886500d6029400487e50182032c3f280ae8197034400840c18ea60044039807700e201d405380870b46056c8188d8718ba1ad46f08dd109ce52b48ad80c104f22c72063c67511f90296432800910521f9405280a7015f19cc03040a7a2e222d2052c01101a21c443a9807300ee248c2c394b7121901ae035801100fa524a035c86500d6004437e83528143181c338409f814603ea035c06b0d9e20a43f2807300ee027c4718753014604146e5858911ad027e004915f00e622b491d88ba80d71f943e9807300ea0024035915f06e222b2035c009002201dc03a88af117a4afc0ee862d0b3603ac19b920f098240ba030c25122be237a02bc05701460184476405791d6004402b88850ace01a488c88e480c319cc47840578aea004201bc7f924bd00c60438a88802300444a38011006e)))) (q (q (ReplayFast.packedGroup 6 0x38bc1348e6a827338941348e60826b388c1348e5c825b1ecc895412585963352007c2db0d9e1b3400782d10719003e007821903a6054a070c6cf0da22d82007c12501c21b3416582310eb63a74749800f025718dc0bc412581c21b34092899502563934165875b1da618e434f8ee8825703843668125132a0b2c3ad81278d3e393a092c12501d638bc1158e9c824b038409282db0596077411c8a53063200ac7268d7b0d3e2d2c7748e0b053202dc09883a2824b0b6c08d82d10d9a1b3c1c640fb809635d207acd571ade18e46bf40e1844e087c14f82d1044a0b7407a821d1ac63a74070848901ef142400b40f58da200840a98d0909ea005c9cc815c81c3387474e802b0dca206a054c5b70151031e339898e81531454a6940178186031c07b80f501c2005c18c80a8802f005c07080a5814a0c2a07bc01701ea038400480af001602fc43287d301ee19d46fd83371726406457240f78012002c1288b9f249e07748cc833681eb005c412867318d203d42b38c4881eb1774002855b041103067e68199073a1a7200bc76d255e29dc0048017061502a607f814880d701ac05240a7a81e13da04ac56b01e901ae0608d67010601ac0b080a9272101ae060806b014e02546b3808323260b44067c39728024e4204ac745072e025408d81c6818301ac07f8a910182159c12340c180d619ec33b9306814f01ac37e83830a5233c2041c0830d5a029c0608397178d030637486f5014a030482240a781061bd405280a68183028c04140a78dd201c2052c045004902261cb904481071bcc374866123fd014e33c808903e90116029807d00a6261402980a3014e0ecc07d8053066e07e41c880a501061d242158045019e358407b80c0819f06ac0fc93350d9e002438690ef05fe033c22040fb810603ec9169335179a143467840fb814e1cdc70d40a780a60cdc1c880830e921cec9b981af179902960298337014e040a041c6f300d1014e0528a870106014c07d9232814b014c99583db00d2008c0e440538216020c0528053075e1922029c1b30e922e0402985d928fd02960d98749014a049439f85d900a504961da84f2814b1d240d98391014a13ca08ed2f902fd029615186f6810b3ef478e88b701f9020e04185db00d1014e16f80528107020c0a381248107020c35689608107049c04280eb1dd61d2439e922d0d26168c1cc82c7023a029490881af01064e9407393b116621b74171870110ca1f4c95b8308824f021408e8749024e168486b86b30d5a05d439e922d24220b4c4db41279dd60b1c052800915fd02160528a871dd60024052921302ea168c1c880eb0e92289c22c837f2086541407381af010a062a092c5a30e9216543a385970d7614ac274873d096643d4908411d81b6040c1d7874903f60e1469e8457014a036c1638312819f0d6c687806d042d02963a480a4818744c480992c7024902ce004800a815f002c055c09f086a0b440f980af164a1f5c1854047802e002ca4780a3008e179c055825f0869011e09581f30016011c04f843505a22c943eb8023137d011e0f9862d072e002c00282d119ba12444df4017815e002e005843503e6094c27081608017002c00b86cf291e0bd4388835f0c1e0e248e182d103e60a14023811d0951005e008948f013e470c16891bb03e6183c1c4827d050a094c02383c526d9002e8dd800b0c1e523c2e48dd68017004404f800b07fe02cc06180171f2244bc18540c38022002c05980a31bd21c442ea860d01560e243638d6102ae436c09a8cd527d902ce005871b0e9613e41c489de80170e24363860d0d721b1466780110e22523c04f80a30d9e1a6470880b30e361d2c2c982d700160edc30a8cd501860a14312853923fd002e0128993001502ce306801107121b1c34c8e0e80230e243a2801123761ae4307938b019e02cc39e83bb05ae030c8dc40b387121b3c6aa80b3291e028c86e8cd505ae17c414281ff1bad033e3a280cf0d4504663408038822b1b7c09c405f810e017c6678f9509563bf49a6409f8242027a07cc70f0b4617541cb8dab01f1043e9aa80c8821b45cc67f8dfb153e19dc683410980fa03fc0124101a59e0424605810117da02648d84109a35e301c604812b14b1040605191b0815b4e2c3a280ad179a1a8c150873a81ff1d1489780a303d603fc06491fe81ff13e419240c9814603fc0f581092626166c08082dd01922d9a084d33501fe4e5405181eb0e8a166c9fd87031a1e040416e80c9132204640c441018bbe02b207fcbcf263e1d149fd927d01fe167c28f94a10b32147c2cf816b0a7503fe0808745263e028ca0d80c90d461a5407f87230e7a04243148611064e2d9a084c0a302021d1498f87232836032407f93fb266a1c34367918b2626421c08486cb0c4a1eec5344109a82a273c3d6410181fe1d1434f80cf819e1cec439873881ff1ba499a86f5004a1ae499c92a681f702ac1da86950a4d03d62b88012817f01a407a85030202042407d802b15aa03fc07a80a3017e49642b58c6e817f00ac05f410981f603d4051802b15aa03842bb811b141d040628480f481ff03ec07a80a3031a1b640158ad5141103ee07a80a3031a1b6403493d10a12378c08d91cf0a060ce47de40f580d200ac56a80f501f6001407f8333020215c455b867d1955040607a80ff01f6063436c802b15aa) (q (ReplayFast.packedGroup 6 0x1b44369884d130e27b2014c71f0e3217fa00dc01b0052000403680010d9a1b4436983830a86066c03d402d80da0002014ce9d002e00a423e8e928053005c0a9802780021b3c3688e3c80371b3c36686d10a12140c00b8e9d087e3a4407583d280030004025801b001e1c6428682ba80030004025871f0d6613fc0138a2d0b31009e007804b0a121c64351801b2462012c286864b00961ab438c850d004e2e84066804a804f006c0258509001e1c6406586a28003009c00d80b50001009e00787210052009c1404029803600042c7915d0096142408140018002009e025801b001e1c64351850d22ad000605886b10d5a02dc32986cd000235bc6ab812b1af50006390804b016202dc00d805309de11d4007871f0d9e1c6436886d3004e143428484ff23022f3414385e70a8608dc1258261050205a40168a7d005236c44f680f5000100b60078124804f012c05886b10d5a02dc3298053004e003c366850d179a00b473e8e87025638d2016c04b0a12006c9ab8543016202dc05c80d51c86390424d8e46804f00a401680271b7605a46ce40d5809613fc23a86cf0516098454340cd8a124d5c00d40b7801e1c6402586a3055a14348c0801a8163006c2a5804b0d5a143428480ad26ad012e02580cd016e140c058404b802e012c05b40cd8036005c05b847f0199012e244804a819b04bc36886cd143a47fc2a58dbd026e3a4a05bc0d5016e140c0978d4b026e358a05bc01700361b3c36686d1087e35ac23b83d31ade152c03440b1802e1b3c368843f208d006e36786ad0d9a1b4435980f70036005c058854f208e1fbc21f40b18036005c07b86cf0da202c4281843f027d02c600d801701ee04fc00d800f0d9e1c8436883fb06a24be408e807900eb04bc6d74053801e396200dc6b30d5a006c2a786d10a1213fc36786cd00a5016601585dc8037003c38c86a309161424286801b01ee052c02c8e831d863b8c75880b9051a0c6c3bb91a5058221741e48e07027606ea02cc0f700361434284800f0e321a8c02c848b09f21ab439e80751d4a39d46fc8eb501720c6c09d877703760bcc8d283c9050e0b0203ac0f700361434284800f0e321a8c02c80b7001e1c6435185090a1a006c07b86b50d9a1b4403a8e0b1d0e04eca8682a703760f7c735835707922cfc4348e4c80eb03dc016800f0e321a8c24584ff0a12143423a801b0d6a1b3436880751be204eca868b3f054e03b40dd83df1ca638d41ab817301622e3203ac02d032e02e4146831b01e61ddc269884300ea033409d81271c0601942a1934a819b1b3c36686d1054e0f842dd81830ccd02de245800f0d6a1b343688e791bfa04eca868b3f03760a9c1ef8e5d1c820f241ab886880b3122c23a800f016e1d9c73c813102964aac75294f30eed006e07b800f0e3239c400d8df500b2143428484ff019a122c74886a301b21ddc0a591a510ba3a32066c6d10d9e1ab436686b30a9e014e029812c80b3005c00d80f70e3e1b3c38c86cd0da217fc242847f00b23a4474980fb0289006e07b801b019a005c23f848900963a4a066c0cd1d321c7c35687210e321b34368850909fe06ec09981c500f6150c2a28e9329f63a4474e80ad0a6603ac92d8ed719d5006e007871900361a8a097c6cd0da247fc088c54300c903de09780d5801e357c39086cd0da21b4c09a854300ca352c06a8a3f1d36351c1428d5304da2a8c08880f6826b1b3436883830a122142097cd631aee1c7c38c86cd0da204ec09b8d4f0bfe352c2f680650026150c2a2853323fe3b2c6b74127826e04ec6d64091801e02446cb8d8d04c6364a03cc0170da2025440d404b89be1c7c3908719002e04fc95680790a86012c03289ec824b01946d940b1801e02e40588d9681eb36f431b8db081db003c36786cd0da21b4c73c8db30a6604bc4f0898700ad01e636786d1091635d200dc00f0e421c6431d400f8d3e01e40078227044a358a007c0ed024a003c23880ed0036049400b86cf0d9a03d472782d1132a197c55c40f5829203d403c80eb1af503d60768079024a003c366899508e203d2076c6b10d5a193c96c800f024a01e438f86cf0d9a1b44113821f1afe35ec6a980eb01da133421f830d1ad503b60758079001e04945968d730d9e1b344c082751ad6356c310866f1a7501e607681250e3e003c09384cd00f20b440ab41278d9e0b4454340ed824a005c076847f1da503b60928489002d006e0928017001e1b3c35886ad0da21b4c1308127003608b497c821f269e11bc076412784c2003c09a8127027253ec0ab8d6b024a005c2418d7a82af0494007813929f6005c09fc489090a3b1a09cc127024a005c09c8d7901db03b409f905d1add04fe23c84811ad504e66d38d9f0902351a093c227046204e435686b10ca61b340938e9c8273089c092800f0d621ab48d58470826b04d4130813f0272055a0a9c4831d2104e6092801702a604e42418eba82af04fc7698153853a04940078dff0042096209fc125002e04fc240847b02723b1a09fc13f1af605261188e9c827f049423e801682730a7409286d10af2096209ac079024a005c007871f0d9e1ac435686cd0da204d421f84cd027204fc2408149044e194c093c0eb024e26520a4cd5b04d2354a09ac079024a005c007871f026a052426684770271052609286cf0d9a1b4418680eb027f) (ReplayFast.packedGroup 6 0x2c8401b85b7240e3fdc93a887910fe077413787e50dd62af201bc0d10792003c14b85a30a4a16c42ca8037252103365bc80d11a520334893887b0fbe0024a1d8b2081ab03446948d0324aa21fc3ff80d5224a283206acd2901a2340c92a887f0ffe21e43f287d306822c841e683cf033203545eb8f37074e493c0628263001e2af41cb80d881ab34a40688d0324aa21fc3ff83cf03320e2c06a800f01b3340c28c8147225616b488d40d58e4e056c105912a81a341141e48727048602960299290806f2c840a3803717ae01ce0398053157901ce1309044806f309401b89b1242e09bc55e40639a5216b4039851f1c624c449f7806301ce2c8405287d104822f5c1c5815b1bee3bbc2738c1507fa0bec100864121b643dc74240a5a7de2c8490a80a51a064f34a2885cf17ae051c3df8f37184902968448e3101b61b84052838b072205ac121865c819b17ac2d885b922aa374c68140cb936201c201bc0371e6d03165eb87d30482168c073814709ee411205ec0091641006600c8016817314dc1a8400da49e09040ee800c816f1bf405ac10f024500060008772814b00041b540a180021e6a04ec0011761026e00090ac812f000431340918002135a047c0011d0101ee000909a80f300049c24077800251aa03ac001264501b60008f8680cb00040eb406180021a8202fc0090371015601686fd01490136011801701fa03a40d0402d805a0092025c001133500b622e802d058e005c2bb8085131a039c075904280830004762403d810e2f0201dc00103661d54030909b245e4aa2016c0df058e289400b80df05b60e3c2bb857100862bcc08f40198a0211f42448f08801f030c016800f012e01ac087801926aa027200cc00f005a025c0359355021e19ec01d400f803200b4012803d0cee00f40208055009a012c5e28dfb001d012e0268041005a02fc43287d300be493c0ee9199066e012a02fc04d0012010401e8b171bf64bba02ac041007a0d94339800f00a702340899232809b19cc01e4041800201049c28a468083006452e802d00563f3405f886d0ffe497c05d889f10c6422480d819100720a3c01e868301c500f6020803d005a02fc43687ff10c64224435883f10ca1f943e9802b06321b5c00c8c1917922aa47e6925f0072406c0c882b5056e136c004805304a2098c9274041800200f49c24027a49e0b94013403d807a345402085ad007a00649848009005230641cb8bc9135e0942014c00109fe0024388946b05ea017ca068155084e00a2020c0010082255c856803d005a02fc43287d3107a00ac0268d150012015417a825100be27a40c94055805a04142b38bb2809b00f496d4041807a0134004804080a70e748d0836f0d4e0bac17481510f4245e441b80e501e21a1c02a863c809b0e5c01680bf10ca1f4c92781dd23320064016804d0142305a026c0bf10ca1f943e9802b0dae0e74060871b0c8d010601e802d0056006458b8add13c62bea01ec07d005900ee5548673154900660168045012e002400c803b007a2c5c5e28041009700b40758d1515aa44dc778886501ce07743f2804d25c9010600c803d154a006404d803d805a19ec01e845d058e0d14004803f12b500f6063802d058e00ac01d8045012e00f40ee8ef10ce62f2201ec2cf111a173201dc02d01a2000401d826106ca006468a92f1001d00ee000801925e218ca00cc0a3005a011404b80eb12aa040c00c90a50616077449b8ef114850066016895500120062016c02d193e19d468f402d882e345c6fd885280530004046838b0e2216bc01486a100a100a60a68f5d0889009e43687ff10ca1f94a1b925f265e468200dc00115e100665108250801f19d453f8ba70166326a003c2e3073e1b7440c85ed0b8d00060298001003608bc0078007000201b403285430269003e3668029001e015c00386cf0da20064013802d007636bc3108509029d00ee00086d1007900b6000871f0e421c64368804a804f0004368803d1b7500663c48000801f00b4003c01b00021c7c3908719002e00640a0800713da11f42418dbd004e36ea003c01b00020104007872100760a1413e80bd000e1c7c38c812f22ae17fa020c22f000100ee000801b00320504020803b017a023c03a850300f101d628180748083000400d80190282001c38f87210315006603b80078052006c000800f0e421b3436886d3018a050c11790d100de3f1c00c8041050a001c06e809105520962003c00f0e420a1438f86cf0e321b344f68daf1b6636ec003862104da2af2014c0b50036000401481430e3e1c8438c80b7017214246ac801700f627b205cc0b500360004014822f0286003c35687210d9a1b44359838301c2153c142827d09da0aa428b40b780021b3c35686d10da61acc4c38fbd18c2460c00b40b580360004014822f02860314007872122ae09f42fb80e080531c7c390802901ce02d40c2811129d902d60168029002e01ee2af806480ef000438f87210da21b4c04940298036000409e802900021f0c00d800f0e3e1c8438c86d100ee00ac025c03d13d900a600d802900f602d43688001005a00f402540b58da202c604a801680f71b4400d8001001e1c7c39087190da601ec049842b0692009203dc02900021b3c35686d10d66123c2a7807b005617743d9407b9dc63b4c2a2806480971c7c36787210e32))) (q (ReplayFast.packedGroup 6 0x8200fc01500261bf400f81090615007e0038015000a0134543401b80aa00ac0244015800e005400f8068802b009484f4013804a0114009801b068a0024002803f08ba0052012c0b7000d0086018924f144d006e1d58013800e004c37e80668027004c0208a86802700cc003c00700fa0082003c0070026001400d89b3111201ac507802713420e7401780130049009e3888007000a006c0358a0f0042282c0c0809b13fd006e013856f0036004c0108037000a04041cb85a900762edc5978043017e1424016404390ca21b428287ff12b900ee2d4809d0041009e035800500b5006e00280071099005650789ff0302282a009c005000e213400a8020800f008403e8007002600142b585670aaa005c08d850919e9004e22e8024800f008403e8007004201ac0028ce3121600b40098c07004e1d4400d802f80561b5c010826112b226e45e5876909b60644025401b965e006c9384027800e02c2009c00700420a44058400780424de4284802101320014603800702361eca003c013000a008404c8b63006e01ac00280210132338c0038205073e1b5c23a86fd0faa07740138a811f9e00ba013c03700d60014010809919c6001c3ea81bf03ba08141cf86d704c21bf42f6819f10ea3fdc6f5802e8043008401b803b063210640ee83e2804303ac0278021023601a2010c0bf10ca1f4c01081dd004e00dc92780430dfa15bc08180d68043009c01d86ab0041009e035802725a22a62013c0bf007600dc37e80530cee0d4c080802700f22ee2029d39b008600ec03586fd152a0d4c0808103040e291408c8a92809f013c518867716c9013e035804f147a19dc5be404f808600dc01d841903ba3bc42b381030209010e051803b952215ac00b8509000a00ec2aa856f0ace33d408d89fe80770014021856716e200ec60e4043800a15bc2b3845d13fd009e43287d3004d00de0048005006e028c2818afe806f002401b845d08a900de004811f0aea010c2ad8567001200dc582404189fe0152018ca4b17a9001633c8053009e01040028031072e008c219803300b230045f98bfb15aa218c844805f0be62fdc2dc94d717f9017e3878bfd001e16f4a6b4033803a00ca029c03126aa0102027c04100624d540028f4107920094027805915aa21b43ff8863211200140208031004609843398901192e2eac80d943724be00e42e185c1009702ec025404f808200c438883890be601040188023000a19cc64b855b194d01062ee80090082013c0ee867304a200ac05f88650c3a14cc32a404f8ce6001493940418082005c04a804f017e219402080170ad604040358009006200141cb87e50fa600ac2d480770cf22bdc64880c11749010601880410a12001433c8376809f048401840058062014c002400d8b5622341c4871100c1001606385dd017e21943e980050fca0034018400580621774027800500d1013e27f80170ad619cc5dc404185a234d2018c031058e19cc33d8009068a00fc22e89628063010430c804f0fa6177405f80310cf6002447f8673144e2b1c0138a4e806318642ee884b006219ec123867309fe005c2ac8aa10a0e063a027c865017e1772025c28f01c5010630c837a80770c641e48024805f0f2418c8ce3005e0acc3eb403782360092010c56b002d007600e82cf111a008442b870f07b251b2010c391059e1c4c4a1925307d5007638988f70e260e4400e822d045e0f9c688814b094d0076040870f003a01fc1f68713059e0e441f5885f0501007638a839107b211b200ac09f03661d542d4803b059e2e0400a8023006e53f4027810b0a62111c28592a31d0a00740108e31040205a413f40379d5a0d740d98755133200ec0168070802b3ab41c882910b5206cc1ae87551332002401d8509005a10fc049830d142e01b2001c04b0b52000c61281b3006e2f5c00a8d3f00822de41d280bd0722141443c8f2f0096000c8ee8c248097000c61290450096015c694803717ae005469f856919c2008c6818cc100be2de2025c00308ba309201bc0730c7d000e05e800300ee0292001c01500060f2469f8bd704860b9401b8d03089a1b845f7872f056621e43e987e5249e46840ee823f04c645f455e4037802a012c69f8037273d012e5eb80150792090c0659044806b01d494840318dea359c22792fe802b4a4403a8d3b254a4b12001d0450006012c612870f072e02843a28d3f013600da001c0031a7e1d1404480a08007340c048800300622f5a001c6e1009630940048b2106ca0e7417280030e5e21e443f87e50ffe0db41e781990189000e0048b2105ca012c612839d0dc2168c2be893b0b62170c00187d30fca0c1c18291a106da034c01a81c1028e05442ca879d0a26005442c860b1a75000e2e185c1009630941ce85eb0dc20024590893b0ff621e41e783cd0e5a02ec147800301e204a48bc80cd276203bc0318ce0819b06642d8940300122c840258c25073a0d942d1857d028e52f4863874f154e0e5c0f740919a06012c6128009164234a406880d524aa16e45bc887905c639443e987e50332443c0738fef17ae03141b640638bd6018a018c59d013a00c2020cc251d7a30943aa83910b520244020837f03de0d1436190a11cad00de9488023014a2f5c01b80d113622c841a0814f141902960528102806f2de401b80cd17ad00de00480d11a52) (q (ReplayFast.packedGroup 5 0x21c01680270b56027401f8017005e06f4006802904a2077493a802a800b00b40008017005e0064010839d0009013633c8002805b009c05a8012804f00040138013002a13fc1854027804e003c00b802f000200642d1839701f201040438021135e263a013c04d004e00b4027804109fe46f2027c98f009e00040268027005a0c0405785690616045c02240518dbe405c8c38878809f000400c804d004e00b400b802f002a002412881030616081c010844900860e7417286010dbe02a2026c04d0146004a026c04d00420e243888097009101360008019002e00bc1ce8049000b26c44c74003800a000a025c005259501260028070808b001402b4043800a2652020c005252100fe00291f4807b0014647403b800a2d7201cc005160500de0028cb8806b00145ff4031800a32a2017c005185500b60028ce6805700145bd4027800a34ba012c00514cd008e0028cbc804300145ee401f800a2eb200ec00514a1006e0028a28803300146a24017800a005c3a9809f003a01ec9484017800a411400280010ea60c2c6cc92a6802b00149534013800a4112000c005002634bc000810f19ce020c8de850d015900060028001000619ec56292a52521004e0518005208a1c3404d40018002001408180110069001e00280ff2089001600f8015000e16b40028023072e023426680131e520a0c116822b0031004e00f8005002a004c00d919880270014015801f000e009c2138439004a00547ae825500ca02e43c340058042005402a8025017e21943e98009000a004c07382411449004e00a8005004a005c009802106ca021400381071c621dac59340218042007c38880130716025a010c025000a00c2009c0210cee0094002802d00262aba016c0150ae2005a009c01f011a0e5c0038023002a01540138439084e5054009802b26aa0b442f1888d00a21c3c1058159011d00860128005002a005c2b88d2680270054012800500aa004c08d8f1c8027004c0178025000a001c6808677005a4d5454e4013800e01a4011802103ba040c88c801500aa086400f802708721bc4283806f046e0acc012801500aa02fc43687ff002600140188abf24be2d4a019d403001d00be00a855f002d00b6012801f002a015405f88632112004c0028c11021a341468094d70d020d3c01c803c8057005402a86fb00d1009e01380071b9a148428f801f0b5a00ac90d801f000e05f4a81402b803e001c2d680151b9a1b0402a802b0116421c1088061046e08d41a48fc68057001c6e685ad003e148428f921a804f007c28180070b5a009c25685211b99009e0ee8021804a001400a8055017e21943e980090206) (ReplayFast.packedGroup 4 0x61800d000200540008003008207f402380331f22001a001c0190002002c001802d003d000e0008005000600b401140038002003c001831900820024013400f800200b401e40038002000c01680490061000e0078003005a00ec1a085690089003e0088041001e0e740168034801f15a4022851500a2010c819860d1f06086c0ee840f001e001c90b853509f2051c07380a6802300b401d4001802e000400d872b21dd00060158011002600046fd8005009500466fd80110049004e6fd801300220072000c01b00420004316804303ba0452007c005005a16bc01a80230012000c02080130b5e007c1ce800f0b5a00f428a85a9006201440148042805b19d400040138016004c059807880570024001402980ba0052007c5a3001d009e06180ae80430014103401b800a10ba001c0010cee19d4339801b007237ec00140118cee0002003c30b000b0044013913100020014008802701fe359c90780070dea033a003c2d10022009c7448006802300440108102802300447448016804f3a240008027004219dc0098015019213fc2b2402781560012010ce890146005a005c0090016005a00cc001013e001200bc0050001003600080b5000b19cc0014001800202d40134001800200640268037000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40565 : (runProg 6 (evenMask 217) (s40565,get4 s40565 0) p40565).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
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
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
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
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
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
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h69 h75 h78 h79 h84 h104 h108 h116 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s40565 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R Z7589 u28 28),(R u1 Z3 1)⟩,⟨Z910,Z4884,Z910,Z910⟩,⟨(R u65 Z1695 65),Z5607,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2507,Z6324,Z2507,Z2507⟩⟩,⟨⟨(R Z271 u14 14),Z3983,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R Z1126 u118 118),Z5261,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1828,Z5707,Z1828,Z1828⟩,⟨Z2836,Z6512,Z2836,Z2836⟩⟩,⟨⟨Z476,(R Z4537 u117 117),Z476,Z476⟩,⟨Z1288,(R Z5369 u117 117),Z1288,Z1288⟩,⟨(R u104 Z2069 104),(R Z5803 u117 117),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6823,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z699 78),Z4800,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1498,Z5509,Z1498,Z1498⟩,⟨(R (R Z2316 u46 46) u61 61),Z6028,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3376,(R Z7036 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3715,(R (R Z7650 u28 28) u116 116),(R u65 Z33 65)⟩,⟨(R u84 Z998 84),Z5200,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1738,Z5636,Z1738,Z1738⟩,⟨Z2576,Z6368,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z315 7),Z4227,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1163 71),(R Z5281 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1888,Z5731,Z1888,Z1888⟩,⟨(R u120 (R u104 Z2924 104) 120),(R Z6566 u28 28),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨(R (R u75 (R Z541 u67 67) 75) u79 79),Z4623,(R (R u75 (R Z541 u67 67) 75) u79 79),(R (R u75 (R Z541 u67 67) 75) u79 79)⟩,⟨(R (R Z1364 u11 11) u28 28),Z5406,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨(R u121 Z2117 121),(R Z5834 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3206 126),Z6863,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z779 u14 14),Z4820,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1563,Z5530,Z1563,Z1563⟩,⟨(R u126 Z2382 126),Z6076,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3447,(R Z7322 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3795,(R Z7716 u116 116),(R u65 Z65 65)⟩,⟨Z1025,Z5223,Z1025,Z1025⟩,⟨Z1760,Z5664,Z1760,Z1760⟩,⟨Z2652,Z6418,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z363 71),Z4331,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5303 u117 117),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u104 Z1951 104),Z5754,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z2959 121),Z6608,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z586,(R Z4695 u117 117),Z586,Z586⟩,⟨Z1423,(R Z5439 u117 117),Z1423,Z1423⟩,⟨(R Z2188 u108 108),(R Z5864 u117 117),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3263,Z6894,Z3263,Z3263⟩⟩,⟨⟨(R u1 Z817 1),Z4842,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1602 u79 79),Z5553,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨Z2418,Z6148,Z2418,Z2418⟩,⟨Z3521,Z7405,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3854,Z7776,(R Z166 u20 20)⟩,⟨Z1076,Z5241,Z1076,Z1076⟩,⟨Z1796,Z5682,Z1796,Z1796⟩,⟨(R (R Z2689 u20 20) u56 56),Z6466,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z4415,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1235,Z5346,Z1235,Z1235⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5777,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z3030 57),Z6672,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4779,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u84 Z1440 84),Z5466,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u44 Z2251 44),Z5988,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3324,Z6965,Z3324,Z3324⟩⟩,⟨⟨(R Z887 u20 20),Z4862,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1649,Z5586,Z1649,Z1649⟩,⟨(R Z2449 u79 79),Z6270,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3579,Z7495,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3635,(R (R Z7595 u28 28) u116 116),(R u1 Z7 1)⟩,⟨(R Z940 u20 20),Z4889,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1703 65),(R Z5613 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2521 57),Z6340,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u78 Z290 78),Z4025,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1132 7),Z5266,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u44 Z1838 44),Z5711,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R Z2849 u56 56),(R Z6528 u116 116),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z481,Z4555,Z481,Z481⟩,⟨(R (R Z1312 u28 28) u58 58),Z5376,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z5809,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z6841 u28 28),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z703 78),Z4804,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u126 Z1535 126),Z5514,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2321 u61 61),Z6040,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3385,(R Z7097 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,Z7667,(R u1 Z37 1)⟩,⟨(R u84 Z1004 84),Z5206,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1744,Z5646,Z1744,Z1744⟩,⟨(R (R Z2608 u116 116) u118 118),Z6378,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z322 71),Z4247,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R Z5288 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1897,Z5736,Z1897,Z1897⟩,⟨(R u57 Z2947 57),Z6574,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z546,Z4643,Z546,Z546⟩,⟨(R u75 Z1373 75),Z5421,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u121 Z2125 121),Z5841,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3231,Z6873,Z3231,Z3231⟩⟩,⟨⟨(R u78 Z795 78),Z4826,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨Z1579,Z5535,Z1579,Z1579⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6100,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3472,(R Z7341 u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3805,(R Z7738 u28 28),(R u65 Z69 65)⟩,⟨Z1041,Z5228,Z1041,Z1041⟩,⟨Z1764,(R Z5668 u117 117),Z1764,Z1764⟩,⟨Z2658,Z6428,Z2658,Z2658⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4367,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u120 Z1212 120),Z5312,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u104 Z1963 104),Z5760,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z2963 121),(R Z6624 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z611,(R Z4719 u117 117),Z611,Z611⟩,⟨(R u84 Z1428 84),Z5445,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u75 Z2230 75),Z5956,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u126 Z3294 126),Z6900,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u65 Z840 65),Z4847,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1606,(R Z5562 u117 117),Z1606,Z1606⟩,⟨Z2425,Z6168,Z2425,Z2425⟩,⟨Z3546,Z7438,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3861,Z7786,(R u84 Z184 84)⟩,⟨Z1082,Z5247,Z1082,Z1082⟩,⟨Z1808,(R Z5689 u117 117),Z1808,Z1808⟩,⟨(R u54 Z2722 54),Z6484,(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨Z443,Z4439,Z443,Z443⟩,⟨(R u57 Z1253 57),Z5354,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u71 Z2019 71),(R Z5785 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3045 121),(R Z6710 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4786,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1464,Z5474,Z1464,Z1464⟩,⟨(R u44 Z2255 44),Z5996,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3333,Z6979,Z3333,Z3333⟩⟩,⟨⟨Z895,Z4867,Z895,Z895⟩,⟨Z1655,Z5592,Z1655,Z1655⟩,⟨(R Z2453 u79 79),Z6292,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3595,(R (R Z7529 u28 28) u116 116),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,Z7606,(R u1 Z16 1)⟩,⟨(R u84 Z945 84),Z4896,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1717,Z5619,Z1717,Z1717⟩,⟨(R u121 Z2542 121),Z6348,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4043,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1141 7),Z5271,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z1857 104),Z5716,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u120 Z2858 120),(R Z6538 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4575 u117 117),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1337,Z5384,Z1337,Z1337⟩,⟨(R u104 Z2078 104),Z5821,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6848,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4812,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5520,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2339,Z6052,Z2339,Z2339⟩,⟨Z3412,(R Z7131 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3750,Z7677,(R u1 Z41 1)⟩,⟨(R u84 Z1013 84),Z5212,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1752,Z5653,Z1752,Z1752⟩,⟨Z2619,Z6400,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z335 7),Z4263,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1177,Z5293,Z1177,Z1177⟩,⟨(R Z1919 u69 69),Z5741,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2951 121),Z6590,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u44 Z564 44),(R Z4659 u117 117),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u75 Z1379 75),Z5425,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u44 Z2140 44),(R Z5849 u117 117),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3245,Z6886,Z3245,Z3245⟩⟩,⟨⟨(R u78 Z799 78),Z4831,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1584,Z5542,Z1584,Z1584⟩,⟨Z2401,Z6118,Z2401,Z2401⟩,⟨Z3498,(R (R Z7360 u28 28) u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3824,(R Z7753 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,Z5233,Z1049,Z1049⟩,⟨Z1777,Z5673,Z1777,Z1777⟩,⟨(R Z2662 u116 116),Z6448,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z387,Z4379,Z387,Z387⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5328,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u7 Z1990 7),Z5767,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6644,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4771,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1432,Z5452,Z1432,Z1432⟩,⟨(R u44 Z2243 44),Z5972,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6923,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u65 Z849 65),Z4851,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5568 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2429,Z6246,Z2429,Z2429⟩,⟨Z3563,Z7462,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3868,(R Z7817 u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u54 Z1092 54),Z5252,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R Z1816 u67 67),(R Z5694 u117 117),(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨(R Z2745 u61 61),(R Z6494 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z460,(R Z4455 u117 117),Z460,Z460⟩,⟨(R u121 Z1270 121),(R Z5359 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 Z2057 104),Z5794,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 Z3055 121),Z6742,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u78 Z687 78),Z4790,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5488,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u44 Z2259 44),Z6004,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3352,(R (R Z6999 u28 28) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u84 Z902 84),Z4871,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1659,Z5598,Z1659,Z1659⟩,⟨(R u104 Z2482 104),Z6306,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3610,(R Z7555 u116 116),Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,(R Z7630 u116 116),(R u65 Z22 65)⟩,⟨(R u84 Z952 84),Z4903,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1729,(R Z5628 u117 117),Z1729,Z1729⟩,⟨Z2560,Z6358,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z308 7),Z4197,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1148 7),Z5276,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1874,Z5723,Z1874,Z1874⟩,⟨(R Z2877 u117 117),(R Z6558 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u75 Z523 75),Z4603,(R u75 Z523 75),(R u75 Z523 75)⟩,⟨Z1341,Z5397,Z1341,Z1341⟩,⟨(R u57 Z2095 57),Z5827,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3200 126),(R Z6854 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z758,Z4816,Z758,Z758⟩,⟨Z1553,Z5525,Z1553,Z1553⟩,⟨Z2346,Z6060,Z2346,Z2346⟩,⟨Z3441,Z7162,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,Z7702,(R u1 Z45 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5217,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1756,(R Z5659 u117 117),Z1756,Z1756⟩,⟨Z2632,(R Z6410 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z340 7),Z4307,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1203 u20 20),Z5298,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5748 u117 117),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2955 121),Z6600,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u75 Z577 75),(R Z4679 u117 117),(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R u75 Z1387 75),Z5433,(R u75 Z1387 75),(R u75 Z1387 75)⟩,⟨(R Z2183 u108 108),Z5856,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3258,Z6890,Z3258,Z3258⟩⟩,⟨⟨Z804,Z4837,Z804,Z804⟩,⟨Z1592,(R Z5547 u117 117),Z1592,Z1592⟩,⟨Z2407,(R Z6132 u28 28),Z2407,Z2407⟩,⟨Z3505,Z7377,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3835,(R (R Z7768 u28 28) u116 116),(R Z162 u20 20)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5237,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1790,Z5678,Z1790,Z1790⟩,⟨Z2668,Z6458,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z421 65),Z4399,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1225 84),Z5342,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1996 7),Z5772,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),Z6652,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4775,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1436,Z5458,Z1436,Z1436⟩,⟨(R u44 Z2247 44),Z5980,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3318,Z6931,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z856 65),(R Z4855 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1638,(R Z5577 u117 117),Z1638,Z1638⟩,⟨Z2435,Z6260,Z2435,Z2435⟩,⟨Z3570,Z7476,Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z247,Z3882,(R Z7832 u116 116),Z247⟩,⟨Z1108,Z5257,Z1108,Z1108⟩,⟨Z1821,Z5700,Z1821,Z1821⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6502,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨Z469,Z4511,Z469,Z469⟩,⟨(R u121 Z1277 121),Z5364,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5798 u117 117),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u121 Z3059 121),Z6800,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4795 u117 117),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1487,Z5497,Z1487,Z1487⟩,⟨(R u44 Z2264 44),Z6020,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3359,(R Z7020 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u84 Z906 84),Z4876,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1680,Z5602,Z1680,Z1680⟩,⟨Z2490,Z6314,Z2490,Z2490⟩,⟨Z3614,(R Z7578 u28 28),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3627,(R Z7590 u28 28),(R u1 Z4 1)⟩,⟨Z915,(R Z4885 u117 117),Z915,Z915⟩,⟨(R u65 Z1698 65),Z5608,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2509 57),Z6326,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u78 Z287 78),Z3995,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1127 u118 118),Z5262,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u44 Z1832 44),Z5708,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2839,Z6522,Z2839,Z2839⟩⟩,⟨⟨(R u78 Z477 78),(R Z4539 u117 117),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1296,Z5371,Z1296,Z1296⟩,⟨(R u120 (R u104 Z2070 104) 120),Z5805,(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z6827 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z700 78),Z4801,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1499,Z5510,Z1499,Z1499⟩,⟨(R (R Z2318 u46 46) u61 61),Z6030,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3378,Z7062,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3725,Z7654,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z999 84),Z5201,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1740,(R Z5639 u117 117),Z1740,Z1740⟩,⟨(R Z2584 u58 58),Z6370,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z316 7),Z4231,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),Z5283,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1893,Z5732,Z1893,Z1893⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R Z6568 u28 28),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u75 (R Z543 u67 67) 75),Z4627,(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R (R Z1365 u11 11) u28 28),(R Z5413 u117 117),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R u121 Z2119 121),Z5837,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3209 126),(R Z6867 u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z780 u14 14),(R Z4822 u117 117),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1565,Z5531,Z1565,Z1565⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6080,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3469,Z7326,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R Z7721 u116 116),(R u65 Z66 65)⟩,⟨Z1032,Z5224,Z1032,Z1032⟩,⟨Z1761,Z5665,Z1761,Z1761⟩,⟨Z2655,Z6422,Z2655,Z2655⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4347,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5305,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u104 Z1954 104),Z5755,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z2960 121),Z6618,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z589,Z4703,Z589,Z589⟩,⟨Z1424,Z5441,Z1424,Z1424⟩,⟨Z2189,(R Z5865 u117 117),Z2189,Z2189⟩,⟨(R u126 Z3291 126),Z6895,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u1 Z823 1),Z4843,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1603 u79 79),Z5559,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2420,Z6160,Z2420,Z2420⟩,⟨Z3522,(R Z7413 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3858,(R Z7780 u116 116),(R u84 Z179 84)⟩,⟨Z1077,Z5242,Z1077,Z1077⟩,⟨Z1797,Z5686,Z1797,Z1797⟩,⟨(R Z2690 u20 20),Z6468,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u65 Z430 65),Z4419,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R Z5348 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5778,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z3031 57),(R Z6702 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4780 u117 117),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1443,Z5467,Z1443,Z1443⟩,⟨(R u44 Z2252 44),(R Z5990 u28 28),(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3325,(R Z6969 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u84 Z891 84),Z4863,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1651,Z5588,Z1651,Z1651⟩,⟨(R Z2450 u79 79),Z6272,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3589,Z7506,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,(R Z7596 u28 28),(R u1 Z13 1)⟩,⟨(R Z942 u20 20),(R Z4890 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1704 65),Z5615,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2524 57),(R Z6342 u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u78 Z291 78),Z4027,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u7 Z1135 7),Z5267,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z1845 104),Z5712,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R Z2850 u56 56),Z6532,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z482,Z4565,Z482,Z482⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5378 u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u104 Z2074 104),(R Z5812 u117 117),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z6842 u28 28),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z704 78),Z4806,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5516,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2332,Z6044,Z2332,Z2332⟩,⟨Z3386,Z7101,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3737,(R Z7671 u116 116),(R u1 Z38 1)⟩,⟨(R u84 Z1007 84),Z5208,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1746,(R Z5648 u117 117),Z1746,Z1746⟩,⟨(R Z2611 u118 118),Z6380,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z332 71),Z4251,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z5290,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1898,Z5737,Z1898,Z1898⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6576,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z557,Z4647,Z557,Z557⟩,⟨Z1374,Z5422,Z1374,Z1374⟩,⟨(R u121 Z2126 121),Z5842,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6881 u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z796 78),Z4828,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1580,(R Z5538 u117 117),Z1580,Z1580⟩,⟨(R u126 Z2391 126),Z6108,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3473,Z7347,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3818,(R Z7742 u28 28),(R u65 Z70 65)⟩,⟨Z1044,Z5229,Z1044,Z1044⟩,⟨Z1765,Z5670,Z1765,Z1765⟩,⟨Z2659,Z6440,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z368 71),Z4369,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5320,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u104 Z1965 104),Z5761,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 Z2964 121),Z6626,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z615,Z4731,Z615,Z615⟩,⟨(R u84 Z1429 84),Z5447,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u75 Z2233 75),Z5958,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z6919,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u65 Z843 65),Z4848,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1614,Z5564,Z1614,Z1614⟩,⟨Z2426,Z6236,Z2426,Z2426⟩,⟨Z3547,(R Z7442 u116 116),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3862,(R Z7801 u116 116),(R u84 Z186 84)⟩,⟨(R u54 Z1086 54),Z5248,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R Z1813 u67 67),Z5691,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u54 Z2723 54),(R Z6486 u116 116),(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨Z450,Z4443,Z450,Z450⟩,⟨(R u57 Z1254 57),Z5356,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u71 Z2021 71),Z5788,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3046 121),(R Z6712 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z684 78),Z4787,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5475,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u44 Z2256 44),Z5998,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3339,(R Z6980 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z897,Z4868,Z897,Z897⟩,⟨Z1656,Z5593,Z1656,Z1656⟩,⟨Z2454,Z6296,Z2454,Z2454⟩,⟨Z3596,Z7533,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,Z7612,(R u1 Z17 1)⟩,⟨(R u84 Z947 84),Z4897,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1723,(R Z5621 u117 117),Z1723,Z1723⟩,⟨(R u121 Z2547 121),Z6352,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4047,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1143 7),Z5272,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5718,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u120 Z2859 120),(R Z6542 u28 28),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z486,Z4583,Z486,Z486⟩,⟨Z1338,(R Z5386 u117 117),Z1338,Z1338⟩,⟨Z2083,Z5822,Z2083,Z2083⟩,⟨(R u126 Z3195 126),Z6849,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z719 7),Z4813,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1544 126),Z5521,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2342,Z6054,Z2342,Z2342⟩,⟨Z3413,Z7139,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3752,(R Z7691 u28 28),(R u1 Z42 1)⟩,⟨(R u84 Z1017 84),Z5213,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1753,Z5654,Z1753,Z1753⟩,⟨Z2620,Z6404,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z336 7),Z4271,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R Z5294 u117 117),Z1182,Z1182⟩,⟨(R (R Z1920 u69 69) u117 117),Z5742,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u121 Z2952 121),Z6592,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u75 Z573 75),Z4667,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R u75 Z1381 75),(R Z5427 u117 117),(R u75 Z1381 75),(R u75 Z1381 75)⟩,⟨(R u44 Z2151 44),Z5852,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3246,Z6887,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z800 78),Z4832,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1586,Z5543,Z1586,Z1586⟩,⟨Z2402,Z6126,Z2402,Z2402⟩,⟨Z3500,Z7363,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3825,(R Z7756 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,Z5234,Z1051,Z1051⟩,⟨Z1787,Z5674,Z1787,Z1787⟩,⟨(R Z2663 u116 116),Z6450,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z4383,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1222,Z5330,Z1222,Z1222⟩,⟨(R u7 Z1992 7),Z5768,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6646 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z623 u14 14),Z4772,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1433,Z5453,Z1433,Z1433⟩,⟨(R u44 Z2244 44),Z5974,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6925,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u65 Z851 65),Z4852,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1634,Z5570,Z1634,Z1634⟩,⟨Z2430,Z6248,Z2430,Z2430⟩,⟨Z3564,(R Z7466 u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3875,(R Z7821 u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z5253,Z1103,Z1103⟩,⟨(R Z1817 u67 67),Z5696,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6496 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R Z461 u14 14),Z4467,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u121 Z1271 121),Z5361,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u104 Z2058 104),Z5795,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z3056 121),Z6773,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u78 Z689 78),Z4792,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1475,(R Z5490 u117 117),Z1475,Z1475⟩,⟨(R u44 Z2260 44),Z6006,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3353,Z7003,Z3353,Z3353⟩⟩,⟨⟨(R u84 Z903 84),(R Z4872 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u1 Z1663 1),Z5599,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2484,Z6308,Z2484,Z2484⟩,⟨Z3611,Z7556,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,Z7631,(R u65 Z23 65)⟩,⟨Z961,Z5193,Z961,Z961⟩,⟨Z1734,Z5631,Z1734,Z1734⟩,⟨Z2564,Z6360,Z2564,Z2564⟩⟩,⟨⟨(R u7 Z309 7),Z4199,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1149 7),Z5278,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1876,Z5726,Z1876,Z1876⟩,⟨(R u120 (R u104 Z2912 104) 120),(R Z6560 u28 28),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨(R u75 Z529 75),(R Z4607 u117 117),(R u75 Z529 75),(R u75 Z529 75)⟩,⟨Z1352,(R Z5399 u117 117),Z1352,Z1352⟩,⟨(R u57 Z2100 57),(R Z5828 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3202 126),Z6856,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z775,Z4817,Z775,Z775⟩,⟨Z1554,Z5526,Z1554,Z1554⟩,⟨Z2347,Z6068,Z2347,Z2347⟩,⟨Z3443,Z7298,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3763,Z7706,(R u65 Z62 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5218 u117 117),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1757,Z5661,Z1757,Z1757⟩,⟨Z2635,(R Z6412 u28 28),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z342 7),Z4311,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5299 u117 117),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z1924,(R Z5749 u117 117),Z1924,Z1924⟩,⟨(R u121 Z2956 121),Z6602,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u75 Z578 75),Z4685,(R u75 Z578 75),(R u75 Z578 75)⟩,⟨Z1389,Z5435,Z1389,Z1389⟩,⟨(R Z2185 u108 108),(R Z5858 u117 117),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3259,(R Z6891 u28 28),Z3259,Z3259⟩⟩,⟨⟨(R Z809 u79 79),Z4838,(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1594,Z5549,Z1594,Z1594⟩,⟨Z2409,Z6138,Z2409,Z2409⟩,⟨Z3506,Z7380,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z163,Z3837,Z7769,Z163⟩,⟨(R (R Z1073 u69 69) u117 117),Z5238,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨Z1791,Z5679,Z1791,Z1791⟩,⟨Z2669,Z6460,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z422 65),Z4403,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5343,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u7 Z1997 7),Z5773,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),Z6662,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u78 Z635 78),Z4776,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u84 Z1437 84),(R Z5460 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u44 Z2248 44),Z5982,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3320,Z6940,Z3320,Z3320⟩⟩,⟨⟨Z859,Z4857,Z859,Z859⟩,⟨Z1640,Z5580,Z1640,Z1640⟩,⟨Z2439,Z6262,Z2439,Z2439⟩,⟨Z3572,(R Z7477 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z268 u14 14),Z3883,Z7841,(R Z268 u14 14)⟩,⟨Z1114,Z5258,Z1114,Z1114⟩,⟨Z1822,Z5701,Z1822,Z1822⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6504,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨Z470,Z4523,Z470,Z470⟩,⟨(R u121 Z1279 121),Z5365,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z5800,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u121 Z3060 121),(R Z6808 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4797,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1490,(R Z5504 u117 117),Z1490,Z1490⟩,⟨(R u44 Z2266 44),(R Z6022 u116 116),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3372,Z7024,Z3372,Z3372⟩⟩,⟨⟨Z907,Z4877,Z907,Z907⟩,⟨(R u65 Z1689 65),Z5603,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u104 Z2495 104),Z6316,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3615,Z7582,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3632,(R Z7591 u28 28),(R u1 Z5 1)⟩,⟨Z917,Z4887,Z917,Z917⟩,⟨(R u65 Z1700 65),Z5610,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2512 57),Z6328,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u78 Z288 78),Z3999,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R Z1128 u118 118),Z5263,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u44 Z1833 44),Z5709,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2842,Z6524,Z2842,Z2842⟩⟩,⟨⟨(R u78 Z478 78),Z4547,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5373,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u104 Z2071 104),Z5806,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R Z3119 u116 116),Z6833,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u78 Z701 78),Z4802,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u126 Z1530 126),Z5511,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6032,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3382,Z7076,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3727,Z7661,Z35⟩,⟨(R u84 Z1001 84),Z5202,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1741,Z5641,Z1741,Z1741⟩,⟨Z2596,Z6374,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z317 7),Z4235,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),Z5286,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1894,Z5733,Z1894,Z1894⟩,⟨(R u57 Z2939 57),Z6570,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R u75 (R Z544 u67 67) 75) u79 79),Z4631,(R (R u75 (R Z544 u67 67) 75) u79 79),(R (R u75 (R Z544 u67 67) 75) u79 79)⟩,⟨(R u75 Z1370 75),(R Z5414 u117 117),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u121 Z2121 121),Z5838,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6871,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R Z782 u14 14),Z4824,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1566,Z5532,Z1566,Z1566⟩,⟨(R u126 Z2386 126),Z6092,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3470,Z7329,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3800,Z7722,(R u65 Z67 65)⟩,⟨Z1034,Z5225,Z1034,Z1034⟩,⟨Z1762,Z5666,Z1762,Z1762⟩,⟨Z2656,Z6424,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z365 71),Z4351,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1209 84),(R Z5308 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1957,(R Z5757 u117 117),Z1957,Z1957⟩,⟨(R u121 Z2961 121),Z6620,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z598 u108 108),Z4707,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u84 Z1425 84),Z5443,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u44 Z2194 44),(R Z5871 u117 117),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6898,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u1 Z825 1),Z4844,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1604 u79 79),Z5560,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2423,(R Z6162 u116 116),Z2423,Z2423⟩,⟨Z3524,Z7417,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3859,Z7784,(R u84 Z181 84)⟩,⟨Z1079,(R Z5243 u117 117),Z1079,Z1079⟩,⟨Z1799,Z5687,Z1799,Z1799⟩,⟨(R (R Z2691 u20 20) u56 56),Z6470,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u65 Z431 65),Z4431,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),Z5352,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2016 71),(R Z5779 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3033 57),(R Z6704 u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4782,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1447,(R Z5469 u117 117),Z1447,Z1447⟩,⟨(R u44 Z2253 44),(R Z5992 u28 28),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3326,(R Z6972 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u84 Z892 84),(R Z4864 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1653,Z5589,Z1653,Z1653⟩,⟨(R Z2451 u79 79),Z6284,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3591,Z7516,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,Z7599,(R u1 Z14 1)⟩,⟨Z943,Z4892,Z943,Z943⟩,⟨Z1706,Z5616,Z1706,Z1706⟩,⟨(R u121 Z2535 121),(R Z6344 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u78 Z293 78),Z4031,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u7 Z1137 7),Z5268,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1848,(R Z5713 u117 117),Z1848,Z1848⟩,⟨(R u120 Z2856 120),(R Z6534 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u78 Z483 78),Z4567,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1328,Z5380,Z1328,Z1328⟩,⟨(R u120 (R u104 Z2075 104) 120),Z5816,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R (R Z6846 u28 28) u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4807,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 Z1539 126),(R Z5517 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2334,Z6046,Z2334,Z2334⟩,⟨Z3388,Z7112,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,Z7675,(R u1 Z39 1)⟩,⟨(R u84 Z1008 84),Z5210,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1749,(R Z5649 u117 117),Z1749,Z1749⟩,⟨(R (R Z2612 u116 116) u118 118),Z6392,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z4255,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨(R u71 Z1174 71),Z5291,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1899,Z5738,Z1899,Z1899⟩,⟨(R u121 Z2949 121),Z6578,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u44 Z559 44),Z4651,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u75 Z1375 75),Z5423,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u121 Z2128 121),Z5846,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6883 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z797 78),Z4829,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1581,Z5540,Z1581,Z1581⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6110,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3489,(R Z7353 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3821,(R Z7748 u28 28),(R u65 Z71 65)⟩,⟨Z1046,Z5230,Z1046,Z1046⟩,⟨Z1768,Z5671,Z1768,Z1768⟩,⟨(R Z2660 u116 116),(R Z6442 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4371,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u120 Z1217 120),(R Z5323 u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z1975 u118 118),Z5762,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6628,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z618,Z4768,Z618,Z618⟩,⟨Z1430,Z5448,Z1430,Z1430⟩,⟨(R u75 Z2235 75),Z5968,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u126 Z3302 126),Z6920,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z845 65),Z4849,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5565,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2427,Z6240,Z2427,Z2427⟩,⟨Z3548,(R Z7447 u28 28),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3864,(R Z7806 u116 116),(R u84 Z187 84)⟩,⟨Z1088,Z5249,Z1088,Z1088⟩,⟨(R Z1814 u67 67),Z5692,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u54 Z2729 54),(R Z6488 u116 116),(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z454,Z4447,Z454,Z454⟩,⟨(R u121 Z1265 121),Z5357,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2022 71),Z5790,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3047 121),Z6713,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u78 Z685 78),Z4788,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5477 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u44 Z2257 44),Z6000,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3341,Z6986,Z3341,Z3341⟩⟩,⟨⟨Z899,Z4869,Z899,Z899⟩,⟨Z1657,Z5596,Z1657,Z1657⟩,⟨(R u44 Z2461 44),Z6300,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3608,Z7540,Z3608,Z3608⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,Z7615,(R u1 Z18 1)⟩,⟨(R u84 Z948 84),(R Z4899 u117 117),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1724,Z5623,Z1724,Z1724⟩,⟨(R u121 Z2548 121),Z6354,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4191,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1145 7),(R Z5273 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1871,Z5719,Z1871,Z1871⟩,⟨(R u120 Z2860 120),(R Z6546 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z490,Z4587,Z490,Z490⟩,⟨Z1339,Z5388,Z1339,Z1339⟩,⟨(R u57 Z2089 57),(R Z5824 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3198 126),Z6850,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4814,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5522,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2344,Z6056,Z2344,Z2344⟩,⟨Z3415,Z7152,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3754,(R (R Z7695 u28 28) u116 116),(R u1 Z43 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5214,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1754,Z5657,Z1754,Z1754⟩,⟨Z2622,Z6406,Z2622,Z2622⟩⟩,⟨⟨(R u7 Z337 7),Z4291,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1184,Z5296,Z1184,Z1184⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5743 u117 117),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u121 Z2953 121),(R Z6594 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u75 Z574 75),Z4671,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R u75 Z1384 75),Z5429,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5853 u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3256,Z6888,Z3256,Z3256⟩⟩,⟨⟨Z801,Z4833,Z801,Z801⟩,⟨Z1588,Z5544,Z1588,Z1588⟩,⟨Z2403,Z6128,Z2403,Z2403⟩,⟨Z3501,Z7364,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,(R (R Z7757 u28 28) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1054,Z5235,Z1054,Z1054⟩,⟨Z1788,Z5675,Z1788,Z1788⟩,⟨(R Z2664 u116 116),Z6452,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z4387,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u120 Z1223 120),(R Z5336 u117 117),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u7 Z1993 7),Z5769,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,(R Z6648 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z625,Z4773,Z625,Z625⟩,⟨(R u84 Z1434 84),Z5454,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u44 Z2245 44),Z5976,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u126 Z3306 126),Z6926,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z853 65),Z4853,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1635,(R Z5573 u117 117),Z1635,Z1635⟩,⟨Z2432,Z6252,Z2432,Z2432⟩,⟨Z3566,Z7468,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3880,(R Z7830 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1105,(R Z5254 u117 117),Z1105,Z1105⟩,⟨Z1818,Z5697,Z1818,Z1818⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6498,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R Z462 u14 14),Z4473,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u121 Z1274 121),Z5362,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u120 (R u104 Z2059 104) 120),Z5796,(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u121 Z3057 121),Z6787,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4793,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1476,Z5492,Z1476,Z1476⟩,⟨(R u44 Z2261 44),Z6008,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3355,Z7010,Z3355,Z3355⟩⟩,⟨⟨(R u84 Z904 84),Z4874,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u1 Z1666 1),Z5600,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u104 Z2488 104),(R Z6310 u28 28),(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3612,(R Z7568 u28 28),Z3612,Z3612⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3668,Z7637,(R u65 Z31 65)⟩,⟨(R Z969 u67 67),Z5196,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1735,Z5632,Z1735,Z1735⟩,⟨(R u54 Z2572 54),(R Z6362 u28 28),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u7 Z310 7),Z4219,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1158 71),Z5279,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1879,(R Z5728 u117 117),Z1879,Z1879⟩,⟨(R u120 Z2913 120),(R (R Z6562 u28 28) u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u75 Z535 75),Z4615,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨Z1359,Z5401,Z1359,Z1359⟩,⟨(R u121 Z2112 121),Z5831,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3203 126),Z6857,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z777,Z4818,Z777,Z777⟩,⟨Z1557,Z5527,Z1557,Z1557⟩,⟨(R u126 Z2377 126),Z6070,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3445,Z7301,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3776,(R Z7710 u116 116),(R u65 Z63 65)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5221,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1758,Z5662,Z1758,Z1758⟩,⟨Z2637,Z6414,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z361 71),Z4315,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5301,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z1931,Z5752,Z1931,Z1931⟩,⟨(R u121 Z2957 121),Z6604,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u75 Z580 75),Z4687,(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1421,Z5436,Z1421,Z1421⟩,⟨(R Z2186 u108 108),(R Z5859 u117 117),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3260,Z6892,Z3260,Z3260⟩⟩,⟨⟨Z811,Z4839,Z811,Z811⟩,⟨Z1597,Z5550,Z1597,Z1597⟩,⟨Z2413,Z6142,Z2413,Z2413⟩,⟨Z3517,(R Z7386 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3839,Z7770,(R Z164 u20 20)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5239,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨Z1793,Z5680,Z1793,Z1793⟩,⟨Z2674,Z6462,Z2674,Z2674⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R Z4405 u117 117),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5344,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5774,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z3022 57),Z6664,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z644,Z4777,Z644,Z644⟩,⟨(R u84 Z1438 84),Z5462,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 Z2249 44),Z5984,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3321,Z6953,Z3321,Z3321⟩⟩,⟨⟨Z864,Z4859,Z864,Z864⟩,⟨Z1642,(R Z5582 u117 117),Z1642,Z1642⟩,⟨Z2441,Z6264,Z2441,Z2441⟩,⟨Z3574,Z7478,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z269 u14 14),Z3885,(R Z7852 u116 116),(R Z269 u14 14)⟩,⟨(R Z1124 u118 118),Z5259,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u44 Z1826 44),(R Z5703 u117 117),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6506,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u78 Z472 78),Z4531,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u121 Z1280 121),Z5366,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u104 Z2067 104),Z5801,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3071,Z6812,Z3071,Z3071⟩⟩,⟨⟨(R u78 Z695 78),Z4798,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1495,(R Z5505 u117 117),Z1495,Z1495⟩,⟨Z2295,(R Z6024 u116 116),Z2295,Z2295⟩,⟨Z3373,(R Z7025 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z908,Z4882,Z908,Z908⟩,⟨(R u65 Z1692 65),(R Z5604 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u104 Z2500 104),Z6318,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3616,Z7587,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,(R Z7594 u28 28),(R u1 Z6 1)⟩,⟨(R Z938 u20 20),Z4888,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1701 65),Z5611,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),Z6338,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z289,Z4007,Z289,Z289⟩,⟨Z1129,(R Z5264 u117 117),Z1129,Z1129⟩,⟨Z1834,Z5710,Z1834,Z1834⟩,⟨(R Z2848 u56 56),(R Z6526 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u78 Z479 78),Z4551,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5375,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5807 u117 117),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R Z3120 u108 108),(R Z6837 u116 116),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u78 Z702 78),Z4803,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u126 Z1533 126),Z5513,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6038,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3384,Z7089,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3729,(R Z7665 u116 116),(R u1 Z36 1)⟩,⟨(R u84 Z1002 84),(R Z5204 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1743,(R Z5643 u117 117),Z1743,Z1743⟩,⟨(R (R Z2607 u116 116) u118 118),Z6376,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4239 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z5287,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1895,(R Z5734 u117 117),Z1895,Z1895⟩,⟨(R u57 Z2946 57),Z6572,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R u75 (R Z545 u67 67) 75) u79 79),(R Z4635 u117 117),(R (R u75 (R Z545 u67 67) 75) u79 79),(R (R u75 (R Z545 u67 67) 75) u79 79)⟩,⟨Z1372,Z5419,Z1372,Z1372⟩,⟨(R u121 Z2123 121),(R Z5839 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3211,(R Z6872 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z783,Z4825,Z783,Z783⟩,⟨Z1574,Z5534,Z1574,Z1574⟩,⟨(R u126 Z2388 126),(R Z6094 u116 116),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3471,Z7337,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3803,(R Z7735 u28 28),(R u65 Z68 65)⟩,⟨Z1038,Z5227,Z1038,Z1038⟩,⟨Z1763,Z5667,Z1763,Z1763⟩,⟨Z2657,Z6426,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z366 71),Z4363,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1210,(R Z5309 u117 117),Z1210,Z1210⟩,⟨(R u104 Z1961 104),Z5759,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u121 Z2962 121),(R Z6622 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z599,(R Z4715 u117 117),Z599,Z599⟩,⟨Z1427,Z5444,Z1427,Z1427⟩,⟨(R u75 Z2228 75),Z5954,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u126 Z3293 126),(R Z6899 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u1 Z827 1),(R Z4845 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1605 u79 79),Z5561,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2424,(R Z6164 u116 116),Z2424,Z2424⟩,⟨Z3545,Z7428,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3860,(R Z7785 u116 116),(R u84 Z183 84)⟩,⟨(R u54 Z1080 54),Z5245,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1805,Z5688,Z1805,Z1805⟩,⟨(R (R Z2692 u20 20) u56 56),Z6472,(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z440,Z4435,Z440,Z440⟩,⟨(R u57 Z1248 57),Z5353,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2018 71),(R Z5784 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),Z6708,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4783,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1461,Z5471,Z1461,Z1461⟩,⟨(R u44 Z2254 44),Z5994,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3328,Z6976,Z3328,Z3328⟩⟩,⟨⟨(R u84 Z894 84),Z4866,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1654,Z5591,Z1654,Z1654⟩,⟨(R Z2452 u79 79),(R Z6288 u116 116),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3593,(R Z7525 u28 28),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,Z7602,(R u1 Z15 1)⟩,⟨(R u84 Z944 84),Z4893,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1712,Z5618,Z1712,Z1712⟩,⟨(R u121 Z2541 121),Z6346,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4035 u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1139 7),Z5270,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z1851 104),Z5715,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u120 Z2857 120),(R Z6536 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u78 Z484 78),Z4571,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1336,Z5383,Z1336,Z1336⟩,⟨(R u120 (R u104 Z2076 104) 120),Z5817,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6847 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4809 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 Z1541 126),Z5519,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2336,Z6048,Z2336,Z2336⟩,⟨Z3390,Z7122,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3741,(R Z7676 u116 116),(R u1 Z40 1)⟩,⟨(R u84 Z1010 84),Z5211,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1750,Z5652,Z1750,Z1750⟩,⟨Z2613,(R Z6394 u116 116),Z2613,Z2613⟩⟩,⟨⟨Z334,Z4259,Z334,Z334⟩,⟨(R u71 Z1175 71),Z5292,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1902,(R Z5739 u117 117),Z1902,Z1902⟩,⟨(R u121 Z2950 121),Z6580,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u44 Z561 44),Z4655,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u75 Z1377 75),Z5424,(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨Z2136,(R Z5848 u117 117),Z2136,Z2136⟩,⟨(R (R Z3234 u61 61) u64 64),Z6885,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z798 78),Z4830,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1583,Z5541,Z1583,Z1583⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6114,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3491,(R Z7356 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z87,Z3823,(R (R Z7752 u28 28) u116 116),Z87⟩,⟨Z1047,(R Z5231 u117 117),Z1047,Z1047⟩,⟨Z1771,Z5672,Z1771,Z1771⟩,⟨(R Z2661 u116 116),Z6446,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4375,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u84 Z1219 84),Z5327,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1977,(R Z5764 u117 117),Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6632,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z620 u14 14),Z4770,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u84 Z1431 84),(R Z5450 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2236 u108 108),Z5970,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u126 Z3303 126),(R Z6922 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z847 65),Z4850,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5566,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2428,Z6244,Z2428,Z2428⟩,⟨Z3550,Z7455,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3866,(R Z7815 u116 116),(R Z189 u67 67)⟩,⟨(R u54 Z1089 54),Z5251,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R Z1815 u67 67),Z5693,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2735,Z6492,Z2735,Z2735⟩⟩,⟨⟨Z456,Z4451,Z456,Z456⟩,⟨(R u121 Z1268 121),Z5358,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2023 71),Z5791,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),Z6725,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4789,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5487,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u44 Z2258 44),Z6002,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3351,(R Z6995 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u84 Z901 84),Z4870,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1658,Z5597,Z1658,Z1658⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6304,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3609,Z7546,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,Z7622,(R u65 Z21 65)⟩,⟨(R u84 Z950 84),(R Z4900 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1726,Z5626,Z1726,Z1726⟩,⟨(R Z2556 u117 117),Z6356,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 Z306 7),Z4195,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1146 7),Z5275,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1873,(R Z5721 u117 117),Z1873,Z1873⟩,⟨Z2869,(R Z6548 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u75 Z522 75),Z4599,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨Z1340,Z5391,Z1340,Z1340⟩,⟨(R u57 Z2091 57),Z5826,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3199 126),Z6853,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4815,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5523,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2345,Z6058,Z2345,Z2345⟩,⟨Z3420,Z7160,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,Z7699,(R u1 Z44 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5216,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1755,Z5658,Z1755,Z1755⟩,⟨Z2623,Z6408,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z339 7),Z4295,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1196,Z5297,Z1196,Z1196⟩,⟨(R (R Z1922 u69 69) u117 117),Z5745,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2954 121),(R Z6596 u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u75 Z575 75),Z4675,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R u75 Z1386 75),Z5431,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨Z2171,Z5855,Z2171,Z2171⟩,⟨Z3257,Z6889,Z3257,Z3257⟩⟩,⟨⟨Z803,Z4836,Z803,Z803⟩,⟨Z1590,Z5545,Z1590,Z1590⟩,⟨Z2404,(R Z6130 u28 28),Z2404,Z2404⟩,⟨Z3503,Z7369,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z141,Z3833,(R Z7758 u28 28),Z141⟩,⟨(R Z1070 u69 69),Z5236,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1789,(R Z5676 u117 117),Z1789,Z1789⟩,⟨Z2665,(R Z6456 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z418 65),Z4391,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 Z1224 120),Z5340,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u7 Z1995 7),(R Z5770 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),Z6650,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4774,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u84 Z1435 84),Z5457,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u44 Z2246 44),Z5978,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3317,Z6929,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z854 65),Z4854,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1637,Z5575,Z1637,Z1637⟩,⟨Z2433,(R Z6256 u28 28),Z2433,Z2433⟩,⟨Z3569,(R Z7472 u116 116),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3881,Z7831,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1107,Z5256,Z1107,Z1107⟩,⟨(R u44 Z1820 44),(R Z5698 u117 117),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6500,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u78 Z467 78),Z4495,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u121 Z1276 121),Z5363,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u104 Z2061 104),Z5797,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z3058 121),(R Z6791 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4794,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1484,(R Z5495 u117 117),Z1484,Z1484⟩,⟨(R u44 Z2262 44),Z6018,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3357,Z7016,Z3357,Z3357⟩⟩,⟨⟨(R u84 Z905 84),Z4875,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u1 Z1672 1),Z5601,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u104 Z2489 104),(R Z6312 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3613,Z7572,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3710,(R Z7646 u28 28),(R u65 Z32 65)⟩,⟨(R u84 Z997 84),Z5197,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1736,(R Z5634 u117 117),Z1736,Z1736⟩,⟨(R u54 Z2573 54),(R Z6364 u28 28),(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u7 Z314 7),Z4221,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1161 71),Z5280,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1885,Z5730,Z1885,Z1885⟩,⟨(R u120 (R u104 Z2914 104) 120),(R (R Z6564 u28 28) u116 116),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R (R u75 (R Z540 u67 67) 75) u79 79),Z4619,(R (R u75 (R Z540 u67 67) 75) u79 79),(R (R u75 (R Z540 u67 67) 75) u79 79)⟩,⟨(R Z1363 u28 28),(R Z5404 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2115 121),(R Z5833 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3205 126),(R Z6861 u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z778,Z4819,Z778,Z778⟩,⟨Z1560,(R Z5528 u117 117),Z1560,Z1560⟩,⟨(R u126 Z2380 126),Z6074,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3446,Z7314,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3789,Z7712,(R u65 Z64 65)⟩,⟨Z1023,Z5222,Z1023,Z1023⟩,⟨Z1759,Z5663,Z1759,Z1759⟩,⟨Z2651,Z6416,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z362 71),Z4319,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1206 u56 56),Z5302,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u54 Z1943 54),Z5753,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u121 Z2958 121),Z6606,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z583,Z4691,Z583,Z583⟩,⟨(R u84 Z1422 84),Z5438,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2187,Z5862,Z2187,Z2187⟩,⟨Z3261,Z6893,Z3261,Z3261⟩⟩,⟨⟨(R u1 Z814 1),Z4840,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1600 u79 79),Z5552,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2415,Z6146,Z2415,Z2415⟩,⟨Z3519,Z7396,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3841,(R Z7774 u116 116),(R Z165 u20 20)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5240,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1794,Z5681,Z1794,Z1794⟩,⟨Z2680,Z6464,Z2680,Z2680⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R Z4407 u117 117),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨(R u120 Z1228 120),Z5345,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5775 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z3029 57),(R Z6668 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4778,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1439,Z5464,Z1439,Z1439⟩,⟨(R u44 Z2250 44),Z5986,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3322,(R Z6961 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z882,Z4861,Z882,Z882⟩,⟨Z1644,(R Z5583 u117 117),Z1644,Z1644⟩,⟨Z2444,Z6268,Z2444,Z2444⟩,⟨Z3575,(R Z7491 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z270,Z3886,Z270,Z270⟩,⟨(R Z1125 u118 118),Z5260,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u44 Z1827 44),(R Z5704 u117 117),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2825,Z6508,Z2825,Z2825⟩⟩,⟨⟨(R u78 Z473 78),Z4535,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1282,Z5367,Z1282,Z1282⟩,⟨(R u120 (R u104 Z2068 104) 120),Z5802,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u44 Z3079 44),(R Z6816 u116 116),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R u78 Z696 78),Z4799,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1496,Z5508,Z1496,Z1496⟩,⟨Z2310,Z6026,Z2310,Z2310⟩,⟨Z3375,Z7026,Z3375,Z3375⟩⟩,⟨⟨Z909,Z4883,Z909,Z909⟩,⟨(R u65 Z1694 65),Z5606,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2503 u108 108),Z6320,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3619,(R Z7588 u28 28),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40565 ok40565)
