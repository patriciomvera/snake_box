import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s24007 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008916277894905880) (lf 57349) (lf 57349)) (node (lf 1433647) (lf 1117015865104990262) (lf 1433647) (lf 1433647)) (node (lf 12913288357382309134366) (lf 137998775926806) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3260721) (lf 107758045659174) (lf 3260721) (lf 3260721))) (node (node (lf 95118293049477) (lf 128653330300986) (lf 95118293049477) (lf 95118293049477)) (node (lf 2040001) (lf 1008916280579260480) (lf 2040001) (lf 2040001)) (node (lf 2040037) (lf 134703462531110) (lf 2040037) (lf 2040037)) (lf 3457393)) (node (node (lf 702645114753925252) (lf 8486367059599694495788) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 127008023060679) (lf 15034138710) (lf 127008023060679) (lf 127008023060679)) (node (lf 974947) (lf 666609712007053320) (lf 974947) (lf 974947)) (lf 12080701492)) (node (node (lf 12819095707) (lf 109963242962996) (lf 12819095707) (lf 12819095707)) (node (lf 1008921229322158224) (lf 8855473108646722584676) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17248821441) (lf 6272586616372495335436) (lf 17248821441) (lf 17248821441)) (lf 1053968763756265483))) (node (node (node (lf 1204357) (lf 8855401009271242670104) (lf 1204357) (lf 1204357)) (node (lf 11215908654132681342992) (lf 900825483422728250) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 17181712592) (lf 137999044345882) (lf 17181712592) (lf 17181712592)) (node (lf 3350935) (lf 936857579513495600) (lf 3350935) (lf 3350935))) (node (node (lf 1695889) (lf 1835164) (lf 1695889) (lf 1695889)) (node (lf 105565935550622) (lf 1035947773948379200) (lf 105565935550622) (lf 105565935550622)) (node (lf 9224444023324234498218) (lf 138000118513706) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3359103)) (node (node (lf 84023517546408279781031942) (lf 128654404042796) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 48933703852041) (lf 15705309290) (lf 48933703852041) (lf 48933703852041)) (node (lf 1859763) (lf 107756703186952) (lf 1859763) (lf 1859763)) (lf 15032860679)) (node (node (lf 6644097059) (lf 1035947773143072820) (lf 6644097059) (lf 6644097059)) (node (lf 5973368901) (lf 134699569741832) (lf 5973368901) (lf 5973368901)) (node (lf 3514795) (lf 81369766297620) (lf 3514795) (lf 3514795)) (lf 119857237655576))) (node (node (node (lf 4630585349) (lf 1053925884144992280) (lf 4630585349) (lf 4630585349)) (node (lf 12148170899) (lf 15301640250) (lf 12148170899) (lf 12148170899)) (node (lf 15772442787) (lf 134703328296992) (lf 15772442787) (lf 15772442787)) (node (lf 3244363) (lf 7674737355146901635140) (lf 3244363) (lf 3244363))) (node (node (lf 3288473609) (lf 126454307209318) (lf 3288473609) (lf 3288473609)) (node (lf 13624713411) (lf 1053947874377547840) (lf 13624713411) (lf 13624713411)) (node (lf 62129856897103) (lf 134703329296452) (lf 62129856897103) (lf 62129856897103)) (lf 83566776221707)) (node (node (lf 48930482233365) (lf 8634103141776224976940) (lf 48930482233365) (lf 48930482233365)) (node (lf 1053962173196812426) (lf 16107159664) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712130775) (lf 108864402407432) (lf 16712130775) (lf 16712130775)) (lf 109960223506504)) (node (node (lf 10846928735012479320070) (lf 100064014319670) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 122609976631495) (lf 134703328296968) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162391) (lf 8191246163922941165590) (lf 3162391) (lf 3162391)) (lf 8855247886883911794712))) (node (node (node (lf 1630343) (lf 98966516514868) (lf 1630343) (lf 1630343)) (node (lf 11437512780695877238806) (lf 15033417786) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 13208400238163494748198) (lf 138001997414436) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3457381)) (node (node (lf 10403094675) (lf 8633895976193365557292) (lf 10403094675) (lf 10403094675)) (node (lf 109964384813188) (lf 963880279876485192) (lf 109964384813188) (lf 109964384813188)) (node (lf 131407411994799) (lf 1130534361507938372) (lf 131407411994799) (lf 131407411994799)) (lf 1116976278524854283)) (node (node (lf 981870491076804746) (lf 819754096684089396) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 16040730831) (lf 126458467958886) (lf 16040730831) (lf 16040730831)) (node (lf 2056381) (lf 5534689831825006821388) (lf 2056381) (lf 2056381)) (lf 16644137080)) (node (node (lf 1053937981793255562) (lf 14631223350) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5973286937) (lf 137998104821772) (lf 5973286937) (lf 5973286937)) (node (lf 3309861) (lf 114355115524128) (lf 3309861) (lf 3309861)) (lf 1053925882802421784)))) (node (node (node (node (lf 548869) (lf 900803496814116888) (lf 548869) (lf 548869)) (node (lf 3154468903) (lf 8855464076158700388406) (lf 3154468903) (lf 3154468903)) (node (lf 123710025162959) (lf 138001461198870) (lf 123710025162959) (lf 123710025162959)) (node (lf 3473717) (lf 114355115524134) (lf 3473717) (lf 3473717))) (node (node (lf 139271) (lf 963875883843240000) (lf 139271) (lf 139271)) (node (lf 172627285393450) (lf 15033958464) (lf 172627285393450) (lf 172627285393450)) (node (lf 2040009) (lf 138002668584998) (lf 2040009) (lf 2040009)) (lf 3424627)) (node (node (lf 810733705035423876) (lf 864785694911365164) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 8486466157489772093574) (lf 131955757547606) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 679987) (lf 76971719622664) (lf 679987) (lf 679987)) (lf 900819990092513334)) (node (node (lf 14966841503) (lf 900818889976905780) (lf 14966841503) (lf 14966841503)) (node (lf 1080987069898621072) (lf 9150666049822886068324) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 3195139) (lf 76971719819276) (lf 3195139) (lf 3195139)) (lf 126452897923174))) (node (node (node (lf 1335431) (lf 123155503890456) (lf 1335431) (lf 1335431)) (node (lf 11216124835161333661712) (lf 1035933474257109050) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 6778806339) (lf 134702926348314) (lf 6778806339) (lf 6778806339)) (node (lf 3473729) (lf 122052099637296) (lf 3473729) (lf 3473729))) (node (node (lf 1302663) (lf 16107405424) (lf 1302663) (lf 1302663)) (node (lf 1581121) (lf 1117015865776078912) (lf 1581121) (lf 1581121)) (node (lf 16175177963) (lf 16443228208) (lf 16175177963) (lf 16175177963)) (lf 3473791)) (node (node (lf 7895918115861830975622) (lf 9150548925446248644652) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 13490512069) (lf 126459138850916) (lf 13490512069) (lf 13490512069)) (node (lf 2007269) (lf 12750979080) (lf 2007269) (lf 2007269)) (lf 131948912001031)) (node (node (lf 124256760709283) (lf 1026919679543509044) (lf 124256760709283) (lf 124256760709283)) (node (lf 729109) (lf 137999044263944) (lf 729109) (lf 729109)) (node (lf 3211529) (lf 6272586621870053474326) (lf 3211529) (lf 3211529)) (lf 7379472332187444281368))) (node (node (node (lf 2483200005) (lf 900814493943660588) (lf 2483200005) (lf 2483200005)) (node (lf 1482805) (lf 16643981370) (lf 1482805) (lf 1482805)) (node (lf 1603336999258325028) (lf 16442392608) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3244369) (lf 1071964470836396100) (lf 3244369) (lf 3244369))) (node (node (lf 5436219409) (lf 7084360466799689891884) (lf 5436219409) (lf 5436219409)) (node (lf 14161600707) (lf 14631370824) (lf 14161600707) (lf 14161600707)) (node (lf 61030076833871) (lf 134703731949642) (lf 61030076833871) (lf 61030076833871)) (lf 10201653272)) (node (node (lf 10330573011789929414664) (lf 9150620983040286703660) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 5436465223) (lf 8486529212276024311894) (lf 5436465223) (lf 5436465223)) (node (lf 16577650871) (lf 891820483057057800) (lf 16577650871) (lf 16577650871)) (lf 1835019)) (node (node (lf 88859811120685952352403462) (lf 1008911881861595190) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1108007568553951430) (lf 138002265882632) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3490073) (lf 765696604954247194) (lf 3490073) (lf 3490073)) (lf 7896026202248525037592))) (node (node (node (lf 9740205143287027277830) (lf 119858982518838) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1499317) (lf 125352782102586) (lf 1499317) (lf 1499317)) (node (lf 131407143526599) (lf 16442392612) (lf 131407143526599) (lf 131407143526599)) (lf 3424615)) (node (node (lf 12013723795) (lf 864785690750566444) (lf 12013723795) (lf 12013723795)) (node (lf 125357748953220) (lf 1026943873765376072) (lf 125357748953220) (lf 125357748953220)) (node (lf 1080995317913600174) (lf 1130525565549002822) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 136349911965816)) (node (node (lf 103364630364308) (lf 1035926877187293236) (lf 103364630364308) (lf 103364630364308)) (node (lf 14966972615) (lf 1117024663613931632) (lf 14966972615) (lf 14966972615)) (node (lf 2007277) (lf 666609713215078412) (lf 2007277) (lf 2007277)) (lf 1035945571099918422)) (node (node (lf 24741897609229) (lf 128655075131446) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610245066907) (lf 138001461116940) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260711) (lf 107764890763300) (lf 3260711) (lf 3260711)) (lf 7379562404179991855128)))) (node (node (node (node (lf 286731) (lf 126454038577176) (lf 286731) (lf 286731)) (node (lf 16040452267) (lf 8855473083357955145782) (lf 16040452267) (lf 16040452267)) (node (lf 1008928926708908190) (lf 1130512368188047382) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424567) (lf 882798991359115306) (lf 3424567) (lf 3424567))) (node (node (lf 385055) (lf 1116998271174115392) (lf 385055) (lf 385055)) (node (lf 12953559213) (lf 131954281152576) (lf 12953559213) (lf 12953559213)) (node (lf 1630363545429098570) (lf 134706147213350) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3424633)) (node (node (lf 30238650343447) (lf 8486403088396713525292) (lf 30238650343447) (lf 30238650343447)) (node (lf 48933166964805) (lf 15302606948) (lf 48933166964805) (lf 48933166964805)) (node (lf 2007251) (lf 81369766199304) (lf 2007251) (lf 2007251)) (lf 123157516566535)) (node (node (lf 1297054836638023696) (lf 125356405981236) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 5839151171) (lf 9150639029324633423974) (lf 5839151171) (lf 5839151171)) (node (lf 3260675) (lf 76971719917580) (lf 3260675) (lf 3260675)) (lf 1117024657037197323))) (node (node (node (lf 1597579) (lf 9150611964845915668504) (lf 1597579) (lf 1597579)) (node (lf 3557187603) (lf 105561572507706) (lf 3557187603) (lf 3557187603)) (node (lf 15504023779) (lf 1130534358689366042) (lf 15504023779) (lf 15504023779)) (node (lf 3211591) (lf 1071964476205285444) (lf 3211591) (lf 3211591))) (node (node (lf 1695903) (lf 15034171548) (lf 1695903) (lf 1695903)) (node (lf 12953575613) (lf 9150611986836148224064) (lf 12953575613) (lf 12953575613)) (node (lf 16175177901) (lf 138001997414448) (lf 16175177901) (lf 16175177901)) (lf 1105931)) (node (node (lf 1253401) (lf 1053962171115716652) (lf 1253401) (lf 1253401)) (node (lf 1663051) (lf 128658296356966) (lf 1663051) (lf 1663051)) (node (lf 8121147479) (lf 108856349081608) (lf 8121147479) (lf 8121147479)) (lf 13422878792)) (node (node (lf 55528894275589) (lf 1116991672091082804) (lf 55528894275589) (lf 55528894275589)) (node (lf 1761367) (lf 16844619784) (lf 1761367) (lf 1761367)) (node (lf 3195149) (lf 82469277974550) (lf 3195149) (lf 3195149)) (lf 8486276976612030644248))) (node (node (node (lf 13221666949) (lf 1035922482765021228) (lf 13221666949) (lf 13221666949)) (node (lf 12148170901) (lf 15034171450) (lf 12148170901) (lf 12148170901)) (node (lf 1099008066820260036) (lf 16844636196) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3359063) (lf 1071971067906162768) (lf 3359063) (lf 3359063))) (node (node (lf 1543675923) (lf 8486313016404165951532) (lf 1543675923) (lf 1543675923)) (node (lf 8338874188302428700867) (lf 128656283091016) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826438291535) (lf 16845881432) (lf 69826438291535) (lf 69826438291535)) (lf 1026904284635267079)) (node (node (lf 10268885140) (lf 9150666019036560490540) (lf 10268885140) (lf 10268885140)) (node (lf 6375989323) (lf 9150621006130030886998) (lf 6375989323) (lf 6375989323)) (node (lf 25233924214) (lf 936857579513495560) (lf 25233924214) (lf 25233924214)) (lf 15436144742)) (node (node (lf 90067113590792198824411146) (lf 8855301946572114755638) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1108007568553853078) (lf 16845045768) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3293467) (lf 5905891360) (lf 3293467) (lf 3293467)) (lf 8855256894083166552088))) (node (node (node (lf 614411) (lf 1080963976596946998) (lf 614411) (lf 614411)) (node (lf 1499289) (lf 126452293746746) (lf 1499289) (lf 1499289)) (node (lf 15504023753) (lf 138004682096676) (lf 15504023753) (lf 15504023753)) (lf 3457387)) (node (node (lf 1220629) (lf 1035922479140782124) (lf 1220629) (lf 1220629)) (node (lf 56630687899719) (lf 9150611991234194735176) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856716849) (lf 138002265997386) (lf 62129856716849) (lf 62129856716849)) (lf 900814488306286599)) (node (node (lf 1302559) (lf 7379562419573154644020) (lf 1302559) (lf 1302559)) (node (lf 62127843434569) (lf 1053968771675144294) (lf 62127843434569) (lf 62127843434569)) (node (lf 1720444884563640414) (lf 7231790286609372577804) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 136354475212807)) (node (node (lf 103915460059277) (lf 8412679167994082541622) (lf 103915460059277) (lf 103915460059277)) (node (lf 1126021967331868826) (lf 134700106809364) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3195179) (lf 936857579513495588) (lf 3195179) (lf 3195179)) (lf 1008911879848329240)))) (node (node (node (node (lf 548899) (lf 10201579544) (lf 548899) (lf 548899)) (node (lf 35737416605713) (lf 1053942376819408950) (lf 35737416605713) (lf 35737416605713)) (node (lf 140752589668560) (lf 137998776336406) (lf 140752589668560) (lf 140752589668560)) (node (lf 3391803) (lf 12751405104) (lf 3391803) (lf 3391803))) (node (node (lf 1187979) (lf 1035937875927810120) (lf 1187979) (lf 1187979)) (node (lf 12684992669) (lf 8486466149786613104704) (lf 12684992669) (lf 12684992669)) (node (lf 131407411962059) (lf 1130511270018580522) (lf 131407411962059) (lf 131407411962059)) (lf 3539321)) (node (node (lf 47832447049751) (lf 117659287601196) (lf 47832447049751) (lf 47832447049751)) (node (lf 48933166964745) (lf 16644784248) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023603) (lf 882787994900283400) (lf 2023603) (lf 2023603)) (lf 1080963973643681799)) (node (node (lf 2617548835) (lf 136351522422836) (lf 2617548835) (lf 2617548835)) (node (lf 14698569923) (lf 9150666053121420951658) (lf 14698569923) (lf 14698569923)) (node (lf 3326211) (lf 675621310113693716) (lf 3326211) (lf 3326211)) (lf 810733705034629144))) (node (node (node (lf 7158066364012550996100) (lf 9150620972045170425880) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3959840803) (lf 109959619084346) (lf 3959840803) (lf 3959840803)) (node (lf 15772475619) (lf 16442064928) (lf 15772475619) (lf 15772475619)) (node (lf 3342663) (lf 1071965575716913222) (lf 3342663) (lf 3342663))) (node (node (lf 1140957193) (lf 126458870857830) (lf 1140957193) (lf 1140957193)) (node (lf 5033730115) (lf 9150620994035402981440) (lf 5033730115) (lf 5033730115)) (node (lf 62129856929895) (lf 16845045808) (lf 62129856929895) (lf 62129856929895)) (lf 136348502523915)) (node (node (lf 18143619768329) (lf 1053965469650599980) (lf 18143619768329) (lf 18143619768329)) (node (lf 129207314768067) (lf 131957099724906) (lf 129207314768067) (lf 129207314768067)) (node (lf 8523800631) (lf 107756703318024) (lf 8523800631) (lf 8523800631)) (lf 1035937874518523976)) (node (node (lf 10773348927598900822020) (lf 123157516599350) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 52232641470487) (lf 16442064904) (lf 52232641470487) (lf 52232641470487)) (node (lf 3244303) (lf 7305793441184017317910) (lf 3244303) (lf 3244303)) (lf 810731499703140376))) (node (node (node (lf 188423) (lf 900818891990171700) (lf 188423) (lf 188423)) (node (lf 30239992635415) (lf 14630764602) (lf 30239992635415) (lf 30239992635415)) (node (lf 65428391780391) (lf 16845881380) (lf 65428391780391) (lf 65428391780391)) (lf 3514795)) (node (node (lf 5570224147) (lf 7379517379178834346028) (lf 5570224147) (lf 5570224147)) (node (lf 6778560579) (lf 1008923977697640520) (lf 6778560579) (lf 6778560579)) (node (lf 132507192090855) (lf 1103492972534120516) (lf 132507192090855) (lf 132507192090855)) (lf 1053925882802143243)) (node (node (lf 120407194837147) (lf 100067638165556) (lf 120407194837147) (lf 120407194837147)) (node (lf 7449862223) (lf 128657894621290) (lf 7449862223) (lf 7449862223)) (node (lf 2056427) (lf 114355115524104) (lf 2056427) (lf 2056427)) (lf 16107044875)) (node (node (lf 129204227498147) (lf 8486403093894271664182) (lf 129204227498147) (lf 129204227498147)) (node (lf 5973401625) (lf 1103463281961631756) (lf 5973401625) (lf 5973401625)) (node (lf 3277089) (lf 12751405088) (lf 3277089) (lf 3277089)) (lf 963853888912834584))) (node (node (node (lf 1663115) (lf 1278010) (lf 1663115) (lf 1663115)) (node (lf 12953493657) (lf 131949851967546) (lf 12953493657) (lf 12953493657)) (node (lf 1974503) (lf 16443228198) (lf 1974503) (lf 1974503)) (lf 3342703)) (node (node (lf 99516339626131) (lf 94566456180780) (lf 99516339626131) (lf 99516339626131)) (node (lf 98531217785703672605851654) (lf 8855491107652069310536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194321) (lf 1130534362313244752) (lf 16175194321) (lf 16175194321)) (lf 123156845395979)) (node (node (lf 2080595991) (lf 1008911881727377460) (lf 2080595991) (lf 2080595991)) (node (lf 132506252353737) (lf 1117021365481701482) (lf 132506252353737) (lf 132506252353737)) (node (lf 17249018097) (lf 666609716570521612) (lf 17249018097) (lf 17249018097)) (lf 1035953267681312868)) (node (node (lf 129753983303820) (lf 123159933534262) (lf 129753983303820) (lf 129753983303820)) (node (lf 1826911) (lf 138001461182484) (lf 1826911) (lf 1826911)) (node (lf 3457325) (lf 107764890763302) (lf 3457325) (lf 3457325)) (lf 8855301930079440338968))))) (node (node (node (node (node (lf 90117) (lf 8633977029991542095896) (lf 90117) (lf 90117)) (node (lf 3288719403) (lf 123157517156406) (lf 3288719403) (lf 3288719403)) (node (lf 123710025195735) (lf 1130496975025029142) (lf 123710025195735) (lf 123710025195735)) (node (lf 3375413) (lf 936857579513495590) (lf 3375413) (lf 3375413))) (node (node (lf 702640716170477700) (lf 131951865233466) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 2039961) (lf 900825487046672448) (lf 2039961) (lf 2039961)) (node (lf 1876169) (lf 138001997414438) (lf 1876169) (lf 1876169)) (lf 3482023)) (node (node (lf 810733705035423890) (lf 8633941012189639344172) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 127008023044291) (lf 125358687682646) (lf 127008023044291) (lf 127008023044291)) (node (lf 974899) (lf 76967961526280) (lf 974899) (lf 974899)) (lf 12080021515)) (node (node (lf 14966579355) (lf 7896107282434980642868) (lf 14966579355) (lf 14966579355)) (node (lf 1080978823360086160) (lf 8855491123045232099428) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1157561459784024256) (lf 7453178237092054122508) (lf 1157561459784024256) (lf 1157561459784024256)) (lf 1080990361923141639))) (node (node (node (lf 1335429) (lf 9150548914451132366872) (lf 1335429) (lf 1335429)) (node (lf 11216124835161333678124) (lf 12885426234) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1859683) (lf 137999044362266) (lf 1859683) (lf 1859683)) (node (lf 3375425) (lf 108857557303344) (lf 3375425) (lf 3375425))) (node (node (lf 1302667) (lf 15302099044) (lf 1302667) (lf 1302667)) (node (lf 105565935485086) (lf 1053962172457893952) (lf 105565935485086) (lf 105565935485086)) (node (lf 9224444023324234301610) (lf 1130525563669954602) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3383707)) (node (node (lf 118209782161559) (lf 131952938975276) (lf 118209782161559) (lf 118209782161559)) (node (lf 12101460473106039095364) (lf 16107962480) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1728691) (lf 108856349032456) (lf 1728691) (lf 1728691)) (lf 15032860683)) (node (node (lf 3422904355) (lf 1053962171652587572) (lf 3422904355) (lf 3422904355)) (node (lf 680005) (lf 137998104625160) (lf 680005) (lf 680005)) (node (lf 3547567) (lf 7453250299084138692628) (lf 3547567) (lf 3547567)) (lf 1116978479696379928))) (node (node (node (lf 1409392645) (lf 9150666008041444212760) (lf 1409392645) (lf 1409392645)) (node (lf 12282388643) (lf 15435874362) (lf 12282388643) (lf 12282388643)) (node (lf 1876069) (lf 138001997414432) (lf 1876069) (lf 1876069)) (node (lf 3260747) (lf 891820484265033796) (lf 3260747) (lf 3260747))) (node (node (lf 5435957257) (lf 1080992563899269226) (lf 5435957257) (lf 5435957257)) (node (lf 14161584323) (lf 9150666030031676768320) (lf 14161584323) (lf 14161584323)) (node (lf 69826572574799) (lf 138001864179780) (lf 69826572574799) (lf 69826572574799)) (lf 864774695634010123)) (node (node (lf 48929945329673) (lf 8855464070661142249516) (lf 48929945329673) (lf 48929945329673)) (node (lf 8634058124478159274122) (lf 16644030584) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130743) (lf 114361960628232) (lf 16712130743) (lf 16712130743)) (lf 14362001419)) (node (node (lf 10847144907794593103878) (lf 7379562420672666271798) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 122609976533143) (lf 134703462531080) (lf 122609976533143) (lf 122609976533143)) (node (lf 3227927) (lf 936831191771381782) (lf 3227927) (lf 3227927)) (lf 810731504266543128))) (node (node (node (lf 9739988966106397196292) (lf 864791194482769974) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12819292311) (lf 1035953265466703930) (lf 12819292311) (lf 12819292311)) (node (lf 15504007367) (lf 134703730999332) (lf 15504007367) (lf 15504007367)) (lf 3506533)) (node (node (lf 12013707411) (lf 8855256905078282829868) (lf 12013707411) (lf 12013707411)) (node (lf 1026930679425286276) (lf 1053962172994764872) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080995317913796814) (lf 1130514570432561222) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 83571944439832)) (node (node (lf 981871590588432522) (lf 900818886352912436) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 13893198023) (lf 1080992568060018794) (lf 13893198023) (lf 13893198023)) (node (lf 2105589) (lf 5682263784414951669772) (lf 2105589) (lf 2105589)) (lf 1106046)) (node (node (lf 1417261) (lf 15033876534) (lf 1417261) (lf 1417261)) (node (lf 8120901657) (lf 137998104838156) (lf 8120901657) (lf 8120901657)) (node (lf 3162407) (lf 93464394285092) (lf 3162407) (lf 3162407)) (lf 1080947480969297944)))) (node (node (node (node (lf 286727) (lf 117657945423896) (lf 286727) (lf 286727)) (node (lf 7449468971) (lf 9150611981338590085174) (lf 7449468971) (lf 7449468971)) (node (lf 123710025162911) (lf 1103489670912180246) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522869) (lf 122052099637286) (lf 3522869) (lf 3522869))) (node (node (lf 253969) (lf 119859653607488) (lf 253969) (lf 253969)) (node (lf 172627285393434) (lf 125357211287616) (lf 172627285393434) (lf 172627285393434)) (node (lf 1117024664420122824) (lf 16442392614) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3252619)) (node (node (lf 1237015) (lf 109962706092076) (lf 1237015) (lf 1237015)) (node (lf 8486466157489704943750) (lf 136353804124246) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1666396739890462770) (lf 675621309442588680) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 12214255623)) (node (node (lf 35736342749209) (lf 117659824472116) (lf 35736342749209) (lf 35736342749209)) (node (lf 1728595) (lf 1080989263351119972) (lf 1728595) (lf 1728595)) (node (lf 3219847) (lf 7453250294686092181516) (lf 3219847) (lf 3219847)) (lf 1080992560946429963))) (node (node (node (lf 1597575) (lf 8486529178191163850776) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 1053947873035026490) (lf 1466419) (lf 1466419)) (node (lf 6778806307) (lf 138001461231642) (lf 6778806307) (lf 6778806307)) (node (lf 3522881) (lf 891820491110137924) (lf 3522881) (lf 3522881))) (node (node (lf 1433735) (lf 16644276344) (lf 1433735) (lf 1433735)) (node (lf 21475369008) (lf 123158188245056) (lf 21475369008) (lf 21475369008)) (node (lf 15906726117) (lf 16845881392) (lf 15906726117) (lf 15906726117)) (lf 3539327)) (node (node (lf 7896026202252887867526) (lf 963864886713696300) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 14027399367) (lf 131956697071716) (lf 14027399367) (lf 14027399367)) (node (lf 2007221) (lf 108856349065224) (lf 2007221) (lf 2007221)) (lf 131948912001035)) (node (node (lf 55528357404707) (lf 8855473082258443518004) (lf 55528357404707) (lf 55528357404707)) (node (lf 5973254165) (lf 16441933832) (lf 5973254165) (lf 5973254165)) (node (lf 3227913) (lf 891795194289324054) (lf 3227913) (lf 3227913)) (lf 7895981166252251250712))) (node (node (node (lf 4630814725) (lf 11544002604) (lf 4630814725) (lf 4630814725)) (node (lf 29140480991253) (lf 1032250) (lf 29140480991253) (lf 29140480991253)) (node (lf 195719848296484) (lf 16845045792) (lf 195719848296484) (lf 195719848296484)) (node (lf 3342673) (lf 936857580050448454) (lf 3342673) (lf 3342673))) (node (node (lf 14026940557) (lf 7379508371979579588652) (lf 14026940557) (lf 14026940557)) (node (lf 15235342531) (lf 15034024008) (lf 15235342531) (lf 15235342531)) (node (lf 61030076833839) (lf 138002266832970) (lf 61030076833839) (lf 61030076833839)) (lf 963853892201398296)) (node (node (lf 10330573015638421454856) (lf 1035922480751755308) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 6376005711) (lf 8855464093750886432854) (lf 6376005711) (lf 6376005711)) (node (lf 1117028512710705334) (lf 936856480001851400) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 15301640199)) (node (node (lf 1400875) (lf 8412580088802280210486) (lf 1400875) (lf 1400875)) (node (lf 999917328870719638) (lf 134704133701640) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195163) (lf 104463940124698) (lf 3195163) (lf 3195163)) (lf 1008906382290108440))) (node (node (node (lf 106507) (lf 123157517402166) (lf 106507) (lf 106507)) (node (lf 12282405017) (lf 1053968763756265530) (lf 12282405017) (lf 12282405017)) (node (lf 135805726941383) (lf 134705073340452) (lf 135805726941383) (lf 135805726941383)) (lf 3457383)) (node (node (lf 14161207443) (lf 900814488306401324) (lf 14161207443) (lf 14161207443)) (node (lf 1630279) (lf 1053965471529648200) (lf 1630279) (lf 1630279)) (node (lf 1080995317645164718) (lf 1130534361642156102) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 10470014987)) (node (node (lf 103364630364300) (lf 1080962874132086836) (lf 103364630364300) (lf 103364630364300)) (node (lf 16040714439) (lf 131956026097776) (lf 16040714439) (lf 16040714439)) (node (lf 2007229) (lf 6272559594774731063308) (lf 2007229) (lf 2007229)) (lf 128657491050503)) (node (node (lf 26941055082509) (lf 131953610063926) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610245001371) (lf 1103489670241091596) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 12751405092) (lf 3309863) (lf 3309863)) (lf 105563317338136)))) (node (node (node (node (lf 548875) (lf 128653061865496) (lf 548875) (lf 548875)) (node (lf 16040583343) (lf 9150620988537844842550) (lf 16040583343) (lf 16040583343)) (node (lf 1008928926440472734) (lf 1130514567211335702) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3473719) (lf 909820589123387434) (lf 3473719) (lf 3473719))) (node (node (lf 647199) (lf 105563586281536) (lf 647199) (lf 647199)) (node (lf 12953559197) (lf 136352327729216) (lf 12953559197) (lf 12953559197)) (node (lf 1630363545429098538) (lf 138004682096678) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3449251)) (node (node (lf 47830836387863) (lf 8855337969871575646252) (lf 47830836387863) (lf 47830836387863)) (node (lf 40136939708425) (lf 15436824678) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056439) (lf 82465519747080) (lf 2056439) (lf 2056439)) (lf 1026920777309929479)) (node (node (lf 1297071879269629968) (lf 126455917625396) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 14698602707) (lf 9150666050922397696102) (lf 14698602707) (lf 14698602707)) (node (lf 3285391) (lf 882809989965053964) (lf 3285391) (lf 3285391)) (lf 131950456062064))) (node (node (node (lf 1335443) (lf 1026904286380720152) (lf 1335443) (lf 1335443)) (node (lf 3959873587) (lf 13422362682) (lf 3959873587) (lf 3959873587)) (node (lf 15772459235) (lf 16844619808) (lf 15772459235) (lf 15772459235)) (node (lf 3227975) (lf 936857586895552582) (lf 3227975) (lf 3227975))) (node (node (lf 1695919) (lf 125358956576868) (lf 1695919) (lf 1695919)) (node (lf 140750441922748) (lf 1026926276613275712) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676909) (lf 138002265882672) (lf 15906676909) (lf 15906676909)) (lf 117656804573195)) (node (node (lf 18143619768341) (lf 1080983768879988780) (lf 18143619768341) (lf 18143619768341)) (node (lf 1486230763019452426) (lf 131956831289446) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 8121147447) (lf 5905891336) (lf 8121147447) (lf 8121147447)) (lf 963880280480464968)) (node (node (lf 10773132750418740527108) (lf 900819985864540214) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 52232775721031) (lf 16441982984) (lf 52232775721031) (lf 52232775721031)) (node (lf 3244301) (lf 82469278056470) (lf 3244301) (lf 3244301)) (lf 8633850929201975492632))) (node (node (node (lf 107762072780933) (lf 1080958479038808108) (lf 107762072780933) (lf 107762072780933)) (node (lf 12685058197) (lf 125358956118074) (lf 12685058197) (lf 12685058197)) (node (lf 1892455) (lf 138000118136868) (lf 1892455) (lf 1892455)) (lf 3211615)) (node (node (lf 1812111379) (lf 8855247897879028072492) (lf 1812111379) (lf 1812111379)) (node (lf 1613893) (lf 131954818023496) (lf 1613893) (lf 1613893)) (node (lf 69826438291503) (lf 138003609010270) (lf 69826438291503) (lf 69826438291503)) (lf 1026904284635267083)) (node (node (lf 1269787) (lf 1080958477025542188) (lf 1269787) (lf 1269787)) (node (lf 7449731147) (lf 1035945570495938646) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161176) (lf 108857557303304) (lf 206716307161176) (lf 206716307161176)) (lf 15435874315)) (node (node (lf 90068884478223274941366282) (lf 9150449851752004452406) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9076798001593970114710) (lf 134705073340424) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178785) (lf 909820588183601184) (lf 3178785) (lf 3178785)) (lf 9150404799263056248856))) (node (node (node (lf 1155211) (lf 100066028142646) (lf 1155211) (lf 1155211)) (node (lf 2039991) (lf 1080992560946430010) (lf 2039991) (lf 2039991)) (node (lf 1892581) (lf 138000118136870) (lf 1892581) (lf 1892581)) (lf 3244399)) (node (node (lf 3556941843) (lf 1053936877918699564) (lf 3556941843) (lf 3556941843)) (node (lf 56630687883331) (lf 8634112164368642523208) (lf 56630687883331) (lf 56630687883331)) (node (lf 202317723713616) (lf 1130525565817438282) (lf 202317723713616) (lf 202317723713616)) (lf 119858310512647)) (node (node (lf 2214846491) (lf 105565196386356) (lf 2214846491) (lf 2214846491)) (node (lf 1513254010252492816) (lf 1080990369439416422) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 210015244697710) (lf 7305577262904345001996) (lf 210015244697710) (lf 210015244697710)) (lf 136354475335800)) (node (node (lf 130303739125901) (lf 8486466144289054965814) (lf 130303739125901) (lf 130303739125901)) (node (lf 1126021967331803290) (lf 134700106825748) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3244331) (lf 108857557303332) (lf 3244331) (lf 3244331)) (lf 8412580072309605793816)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412679151501408124952) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62126769446957) (lf 9150666024534118629430) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101313232) (lf 1130525562327777302) (lf 15101313232) (lf 15101313232)) (node (lf 3440955) (lf 130854635290672) (lf 3440955) (lf 3440955))) (node (node (lf 1187975) (lf 1117002669220626504) (lf 1187975) (lf 1187975)) (node (lf 864795044384964764) (lf 8855401031261475225664) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 131407411962027) (lf 1130512369530224682) (lf 131407411962027) (lf 131407411962027)) (lf 3187075)) (node (node (lf 84022336846697872777953286) (lf 15033794604) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 48933703852101) (lf 1785982) (lf 48933703852101) (lf 48933703852101)) (node (lf 2056419) (lf 891795194289242120) (lf 2056419) (lf 2056419)) (lf 1080963973643681803)) (node (node (lf 2885984291) (lf 12080627764) (lf 2885984291) (lf 2885984291)) (node (lf 14698569875) (lf 1080992561886003306) (lf 14698569875) (lf 14698569875)) (node (lf 3416479) (lf 855766402504769556) (lf 3416479) (lf 3416479)) (lf 85772107989016))) (node (node (node (lf 872488965) (lf 1035911485635477528) (lf 872488965) (lf 872488965)) (node (lf 3959840787) (lf 14362001466) (lf 3959840787) (lf 3959840787)) (node (lf 15504007363) (lf 16844718112) (lf 15504007363) (lf 15504007363)) (node (lf 3408201) (lf 111063425810506) (lf 3408201) (lf 3408201))) (node (node (lf 2214731789) (lf 131956428996720) (lf 2214731789) (lf 2214731789)) (node (lf 5033746499) (lf 1035933475868033088) (lf 5033746499) (lf 5033746499)) (node (lf 69826572574827) (lf 138003608223792) (lf 69826572574827) (lf 69826572574827)) (lf 9060728843)) (node (node (lf 48930482233367) (lf 1080987067414872108) (lf 48930482233367) (lf 48930482233367)) (node (lf 981897982089117834) (lf 136355146301546) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986798679) (lf 108856349163528) (lf 7986798679) (lf 7986798679)) (lf 1053952273028038728)) (node (node (lf 10773348927599370608644) (lf 1026920777309962294) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 52232641372183) (lf 16844718088) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260687) (lf 882787996242837526) (lf 3260687) (lf 3260687)) (lf 7379508360984463310872))) (node (node (node (lf 319495) (lf 12080873524) (lf 319495) (lf 319495)) (node (lf 65424633159703) (lf 125359358771258) (lf 65424633159703) (lf 65424633159703)) (node (lf 61029808136231) (lf 134703328296996) (lf 61029808136231) (lf 61029808136231)) (lf 3375461)) (node (node (lf 3422773267) (lf 100067101294636) (lf 3422773267) (lf 3422773267)) (node (lf 6778593349) (lf 8634040106774604464200) (lf 6778593349) (lf 6778593349)) (node (lf 132507192090831) (lf 1103496271069052996) (lf 132507192090831) (lf 132507192090831)) (lf 1080947480969019403)) (node (node (lf 120407060603027) (lf 981884786404933684) (lf 120407060603027) (lf 120407060603027)) (node (lf 14027448523) (lf 1053967671760863332) (lf 14027448523) (lf 14027448523)) (node (lf 2056411) (lf 999913472794427400) (lf 2056411) (lf 2056411)) (lf 16643981319)) (node (node (lf 783720904639398026) (lf 8855337975369133785142) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 66526426882121) (lf 1130484879725854732) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178789) (lf 891820483057057824) (lf 3178789) (lf 3178789)) (lf 123155503333400))) (node (node (node (lf 1155085) (lf 14631010362) (lf 1155085) (lf 1155085)) (node (lf 1482905) (lf 136347898544186) (lf 1482905) (lf 1482905)) (node (lf 2040039) (lf 16845881382) (lf 2040039) (lf 2040039)) (lf 3375473)) (node (node (lf 86321931657349) (lf 7379562415175108132908) (lf 86321931657349) (lf 86321931657349)) (node (lf 98531217821732469624815622) (lf 9150639012831959007304) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177937) (lf 134705073340504) (lf 16175177937) (lf 16175177937)) (lf 1035922481355735084)) (node (node (lf 6375596059) (lf 8412580087702768582708) (lf 6375596059) (lf 6375596059)) (node (lf 123709085524113) (lf 128657893867626) (lf 123709085524113) (lf 123709085524113)) (node (lf 17249018081) (lf 8191020978444014092300) (lf 17249018081) (lf 17249018081)) (lf 1080989262411497479)) (node (node (lf 1062952877763674252) (lf 1080983769551077430) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 69825364418639) (lf 1130488178931875862) (lf 69825364418639) (lf 69825364418639)) (node (lf 3178801) (lf 12751405094) (lf 3178801) (lf 3178801)) (lf 9150449835259330035736))))) (node (node (node (node (node (lf 155653) (lf 8855337958876459368472) (lf 155653) (lf 155653)) (node (lf 3288719399) (lf 8486529194683838267446) (lf 3288719399) (lf 3288719399)) (node (lf 123710025195727) (lf 137998776008726) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391797) (lf 108857557303334) (lf 3391797) (lf 3391797))) (node (node (lf 774698310208405636) (lf 10470015034) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1116998272919437464) (lf 117660629778496) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 2040049) (lf 134703730999334) (lf 2040049) (lf 2040049)) (lf 3359091)) (node (node (lf 810731505810817156) (lf 8855301941074556616748) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 7896134315035445444742) (lf 126458199326806) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 811091) (lf 882782497342062600) (lf 811091) (lf 811091)) (lf 1026919677798285319)) (node (node (lf 12819095703) (lf 981894682009731124) (lf 12819095703) (lf 12819095703)) (node (lf 1080987069898670224) (lf 9150639028225121796196) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3162371) (lf 76971719786508) (lf 3162371) (lf 3162371)) (lf 1080990363466727526))) (node (node (node (lf 1597573) (lf 963853891597418520) (lf 1597573) (lf 1597573)) (node (lf 11216124826914795126800) (lf 123158187737146) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6913040483) (lf 1130496975293464602) (lf 6913040483) (lf 6913040483)) (node (lf 3408193) (lf 999907975236206640) (lf 3408193) (lf 3408193))) (node (node (lf 1433739) (lf 15436316774) (lf 1433739) (lf 1433739)) (node (lf 864796144030826654) (lf 1080983770222166080) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224435015574619766954) (lf 1103512761998884906) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3408255)) (node (node (lf 118209782145171) (lf 136350985551916) (lf 118209782145171) (lf 118209782145171)) (node (lf 12101460473106039095304) (lf 16644833400) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 9224480056518695862450) (lf 114354578259976) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 125351036928007)) (node (node (lf 12013887651) (lf 1117012566435889204) (lf 12013887651) (lf 12013887651)) (node (lf 679957) (lf 134700240912392) (lf 679957) (lf 679957)) (node (lf 3383707) (lf 882809990501924884) (lf 3383707) (lf 3383707)) (lf 85772108546072))) (node (node (node (lf 2483134469) (lf 1080947481909264408) (lf 2483134469) (lf 2483134469)) (node (lf 12282388627) (lf 15704342586) (lf 12282388627) (lf 12282388627)) (node (lf 195719848542276) (lf 138002265882656) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342667) (lf 936856480538820676) (lf 3342667) (lf 3342667))) (node (node (lf 3288604689) (lf 128653330464874) (lf 3288604689) (lf 3288604689)) (node (lf 15235326147) (lf 1080969472141819968) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574767) (lf 134703463514182) (lf 69826572574767) (lf 69826572574767)) (lf 900803497418096664)) (node (node (lf 48930482233353) (lf 9150611975841031946284) (lf 48930482233353) (lf 48930482233353)) (node (lf 1695823) (lf 1117012568717590614) (lf 1695823) (lf 1695823)) (node (lf 16577781975) (lf 12751405064) (lf 16577781975) (lf 16577781975)) (lf 1785995)) (node (node (lf 10847144912192639614982) (lf 105565330604086) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 135804653068439) (lf 138001997414408) (lf 135804653068439) (lf 135804653068439)) (node (lf 3277079) (lf 7305676349792728727578) (lf 3277079) (lf 3277079)) (lf 7379517368183718068248))) (node (node (node (lf 79791760533807327459983364) (lf 900819991501799478) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 135802505322647) (lf 1053967664244621370) (lf 135802505322647) (lf 135802505322647)) (node (lf 16040911047) (lf 138002265882660) (lf 16040911047) (lf 16040911047)) (lf 3539301)) (node (node (lf 14161191059) (lf 9150404810258172526636) (lf 14161191059) (lf 14161191059)) (node (lf 1026930679425286276) (lf 1117012567778066504) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080995317913796782) (lf 1130517868967493702) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 10469457931)) (node (node (lf 86322065875085) (lf 12080070708) (lf 86322065875085) (lf 86322065875085)) (node (lf 14966972619) (lf 1117021365079048298) (lf 14966972619) (lf 14966972619)) (node (lf 2105581) (lf 666609712812425228) (lf 2105581) (lf 2105581)) (lf 123159664713814)) (node (node (lf 26941055131685) (lf 125356540198966) (lf 26941055131685) (lf 26941055131685)) (node (lf 66526426767385) (lf 1130496974353940492) (lf 66526426767385) (lf 66526426767385)) (node (lf 3211559) (lf 12751077412) (lf 3211559) (lf 3211559)) (lf 1116976278525132824)))) (node (node (node (node (lf 548871) (lf 15033630744) (lf 548871) (lf 548871)) (node (lf 7449468967) (lf 1026920779055136822) (lf 7449468967) (lf 7449468967)) (node (lf 122610245099727) (lf 1130511268676403222) (lf 122610245099727) (lf 122610245099727)) (node (lf 3359031) (lf 93464394334250) (lf 3359031) (lf 3359031))) (node (node (lf 647185) (lf 1026926278626541632) (lf 647185) (lf 647185)) (node (lf 172627285327898) (lf 126456722931776) (lf 172627285327898) (lf 172627285327898)) (node (lf 1925227) (lf 134705073340454) (lf 1925227) (lf 1925227)) (lf 3375481)) (node (node (lf 30238247673875) (lf 7896107278036934131756) (lf 30238247673875) (lf 30238247673875)) (node (lf 1646665) (lf 14362329174) (lf 1646665) (lf 1646665)) (node (lf 2023669) (lf 81366008102920) (lf 2023669) (lf 2023669)) (lf 12214919222)) (node (node (lf 35736342700049) (lf 14631206964) (lf 35736342700049) (lf 35736342700049)) (node (lf 712787) (lf 1117018060370149476) (lf 712787) (lf 712787)) (node (lf 3227907) (lf 765688908372852748) (lf 3227907) (lf 3227907)) (lf 1117024657037197319))) (node (node (node (lf 1204363) (lf 8634103130781108699160) (lf 1204363) (lf 1204363)) (node (lf 3691421747) (lf 1080969471201902650) (lf 3691421747) (lf 3691421747)) (node (lf 7181492323) (lf 1130512368456482842) (lf 7181492323) (lf 7181492323)) (node (lf 3547567) (lf 936856487383924804) (lf 3547567) (lf 3547567))) (node (node (lf 1695879) (lf 1278078) (lf 1695879) (lf 1695879)) (node (lf 21475368992) (lf 8634103152771341254720) (lf 21475368992) (lf 21475368992)) (node (lf 15906726061) (lf 134703328297008) (lf 15906726061) (lf 15906726061)) (lf 83571943604235)) (node (node (lf 7896026205551489900678) (lf 123159933452332) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 14027399365) (lf 136354743648356) (lf 14027399365) (lf 14027399365)) (node (lf 8523817079) (lf 5905874952) (lf 8523817079) (lf 8523817079)) (lf 8456192011)) (node (node (lf 55528894275619) (lf 1053941277307781172) (lf 55528894275619) (lf 55528894275619)) (node (lf 565269) (lf 16844587016) (lf 565269) (lf 565269)) (node (lf 3260681) (lf 82469277925398) (lf 3260681) (lf 3260681)) (lf 981879286967664664))) (node (node (node (lf 10000375941) (lf 963864888726962220) (lf 10000375941) (lf 10000375941)) (node (lf 169328347856932) (lf 1080981565829988410) (lf 169328347856932) (lf 169328347856932)) (node (lf 15369789637) (lf 138003608223776) (lf 15369789637) (lf 15369789637)) (node (lf 3391829) (lf 999907975236354118) (lf 3391829) (lf 3391829))) (node (node (lf 13959831692) (lf 98967589650476) (lf 13959831692) (lf 13959831692)) (node (lf 14161633475) (lf 125357748158536) (lf 14161633475) (lf 14161633475)) (node (lf 69826438324303) (lf 138002669486160) (lf 69826438324303) (lf 69826438324303)) (lf 119856969080856)) (node (node (lf 10330573015638421438472) (lf 9150638997438796218412) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 7449747535) (lf 1026938371241181270) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 107758045659144) (lf 2039929) (lf 2039929)) (lf 15301927012)) (node (node (lf 58827831877675) (lf 8486367065097252634678) (lf 58827831877675) (lf 58827831877675)) (node (lf 1108007568553951382) (lf 138002668584968) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244315) (lf 108856349065248) (lf 3244315) (lf 3244315)) (lf 8412535036313332006936))) (node (node (node (lf 221195) (lf 1026920781068402742) (lf 221195) (lf 221195)) (node (lf 1581239) (lf 1080990361923141690) (lf 1581239) (lf 1581239)) (node (lf 1108016365720846534) (lf 138003608223780) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3391851)) (node (node (lf 14161240211) (lf 11543199788) (lf 14161240211) (lf 14161240211)) (node (lf 47834058006599) (lf 1117015866312949832) (lf 47834058006599) (lf 47834058006599)) (node (lf 1076488969238724782) (lf 1130517869235929162) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 819749693805658119)) (node (node (lf 846763051944411276) (lf 1116991671687921716) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 16040845519) (lf 136354072608888) (lf 16040845519) (lf 16040845519)) (node (lf 1941693) (lf 666609713886167052) (lf 1941693) (lf 1941693)) (lf 125359359058020)) (node (node (lf 1351106279510458380) (lf 136351656640566) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 120410684874907) (lf 1130512367516958732) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326247) (lf 130854635290660) (lf 3326247) (lf 3326247)) (lf 7896071238244798824472)))) (node (node (node (node (lf 286739) (lf 131951596797976) (lf 286739) (lf 286739)) (node (lf 35737416622125) (lf 1035927978309894198) (lf 35737416622125) (lf 35737416622125)) (node (lf 1004422578034032798) (lf 1130517865746268182) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3522871) (lf 107764890763312) (lf 3522871) (lf 3522871))) (node (node (lf 647215) (lf 13423050824) (lf 647215) (lf 647215)) (node (lf 12685058221) (lf 12885934144) (lf 12685058221) (lf 12685058221)) (node (lf 1630361895557480490) (lf 138000118186026) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3473785)) (node (node (lf 47832447000599) (lf 9150485875051465343020) (lf 47832447000599) (lf 47832447000599)) (node (lf 48933703852103) (lf 15705260138) (lf 48933703852103) (lf 48933703852103)) (node (lf 2023651) (lf 82466593488904) (lf 2023651) (lf 2023651)) (lf 1026920777309929483)) (node (node (lf 10625612834976808763408) (lf 128654940913716) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 14430134467) (lf 1080990362862747750) (lf 14430134467) (lf 14430134467)) (node (lf 3293443) (lf 909831587729326092) (lf 3293443) (lf 3293443)) (lf 136348502573176))) (node (node (node (lf 1597587) (lf 8634112137980363456536) (lf 1597587) (lf 1597587)) (node (lf 3691405347) (lf 123158724673594) (lf 3691405347) (lf 3691405347)) (node (lf 15369789635) (lf 16844636192) (lf 15369789635) (lf 15369789635)) (node (lf 3260743) (lf 108864402554950) (lf 3260743) (lf 3260743))) (node (node (lf 7600842271574581133446) (lf 136354072854648) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1597507) (lf 8634112159970596012096) (lf 1597507) (lf 1597507)) (node (lf 1080994218402152620) (lf 138002668585008) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 15033491467)) (node (node (lf 13745439023113) (lf 1117012565899018284) (lf 13745439023113) (lf 13745439023113)) (node (lf 12175328513094792527882) (lf 136354877866086) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8523800679) (lf 909820588183601160) (lf 8523800679) (lf 8523800679)) (lf 123158725189704)) (node (node (lf 10773348927599370608674) (lf 12214288438) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 52232775720983) (lf 16844636168) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162383) (lf 891817189890899990) (lf 3162383) (lf 3162383)) (lf 9150359763266782461976))) (node (node (node (lf 1105927) (lf 1116987276057837612) (lf 1105927) (lf 1105927)) (node (lf 1098981675319574676) (lf 128657491050554) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 61029808365639) (lf 16844718116) (lf 61029808365639) (lf 61029808365639)) (lf 3277151)) (node (node (lf 5570207763) (lf 810742499382820908) (lf 5570207763) (lf 5570207763)) (node (lf 4899512387) (lf 136352864600136) (lf 4899512387) (lf 4899512387)) (node (lf 110620845065368920025317422) (lf 138004682752110) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1035911486239457304)) (node (node (lf 1270031589404983306) (lf 1116987274044571692) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 6375989319) (lf 9150639020528540401750) (lf 6375989319) (lf 6375989319)) (node (lf 25233924184) (lf 999907975236206600) (lf 25233924184) (lf 25233924184)) (lf 16107044871)) (node (node (lf 90068884532267569981440010) (lf 864791192469504054) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5973401673) (lf 134706147213320) (lf 5973401673) (lf 5973401673)) (node (lf 3211553) (lf 108856349163552) (lf 3211553) (lf 3211553)) (lf 819738703521300504))) (node (node (node (lf 1269899) (lf 105563585773626) (lf 1269899) (lf 1269899)) (node (lf 16711606425) (lf 128651317035066) (lf 16711606425) (lf 16711606425)) (node (lf 16712081639) (lf 16442064934) (lf 16712081639) (lf 16712081639)) (lf 3285391)) (node (node (lf 3556974613) (lf 1080958476085575724) (lf 3556974613) (lf 3556974613)) (node (lf 56630687948871) (lf 8855473093253559795784) (lf 56630687948871) (lf 56630687948871)) (node (lf 202317723713584) (lf 1130534361910591562) (lf 202317723713584) (lf 202317723713584)) (lf 119858311290924)) (node (node (lf 2214846487) (lf 7896071253637961613364) (lf 2214846487) (lf 2214846487)) (node (lf 12396716465226540187664) (lf 126458870612070) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 210015244697694) (lf 7453151215494289850380) (lf 210015244697694) (lf 210015244697694)) (lf 136354475212811)) (node (node (lf 103365704237196) (lf 8855401025763917086774) (lf 103365704237196) (lf 103365704237196)) (node (lf 1126020317460381850) (lf 134700106907668) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260715) (lf 114355115524132) (lf 3260715) (lf 3260715)) (lf 8486367048604578218008)))) (node (node (node (node (lf 1106053) (lf 8486466127796380549144) (lf 1106053) (lf 1106053)) (node (lf 62125695672337) (lf 1080963974583681078) (lf 62125695672337) (lf 62125695672337)) (node (lf 17181712606) (lf 1130534358420930582) (lf 17181712606) (lf 17181712606)) (node (lf 3473723) (lf 891820483057057840) (lf 3473723) (lf 3473723))) (node (node (lf 1302673) (lf 109961632792648) (lf 1302673) (lf 1302673)) (node (lf 864796144030826654) (lf 9150548936441364922432) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131407411765419) (lf 1130514568553513002) (lf 131407411765419) (lf 131407411765419)) (lf 3219847)) (node (node (lf 84023517438318590189256710) (lf 125355869110316) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 44535120437257) (lf 15302656100) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056403) (lf 936831191234035720) (lf 2056403) (lf 2056403)) (lf 109960223064122)) (node (node (lf 3422855203) (lf 8412679166894570913844) (lf 3422855203) (lf 3422855203)) (node (lf 981902380672499858) (lf 1117021358905032810) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 3449251) (lf 675621313871790100) (lf 3449251) (lf 3449251)) (lf 864776900563173400))) (node (node (node (lf 1409359877) (lf 8855491081263790243864) (lf 1409359877) (lf 1409359877)) (node (lf 12282405043) (lf 1785914) (lf 12282405043) (lf 12282405043)) (node (lf 15504007331) (lf 16443228192) (lf 15504007331) (lf 15504007331)) (node (lf 3457353) (lf 114361960693840) (lf 3457353) (lf 3457353))) (node (node (lf 3288473613) (lf 136354475507832) (lf 3288473613) (lf 3288473613)) (node (lf 5570650179) (lf 8855491103254022799424) (lf 5570650179) (lf 5570650179)) (node (lf 62129856929871) (lf 134706147213360) (lf 62129856929871) (lf 62129856929871)) (lf 85772108619800)) (node (node (lf 48929945346057) (lf 123156846067756) (lf 48929945346057) (lf 48929945346057)) (node (lf 1053955576127045770) (lf 15704506474) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986798647) (lf 5905973256) (lf 7986798647) (lf 7986798647)) (lf 1080973870792310856)) (node (node (lf 56628540137507) (lf 1080963973643714614) (lf 56628540137507) (lf 56628540137507)) (node (lf 103367511432038939215151126) (lf 16443228168) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293455) (lf 7674737329858134196246) (lf 3293455) (lf 3293455)) (lf 98966247473176))) (node (node (node (lf 581639) (lf 123157383184436) (lf 581639) (lf 581639)) (node (lf 1396180759362289702) (lf 131956428636218) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 13208400242012121219142) (lf 138001863180324) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3391845)) (node (node (lf 5570256915) (lf 8412535047308448284716) (lf 5570256915) (lf 5570256915)) (node (lf 6778560517) (lf 8855401035659521736776) (lf 6778560517) (lf 6778560517)) (node (lf 132507192090799) (lf 134703328460868) (lf 132507192090799) (lf 132507192090799)) (lf 1116976278524854279)) (node (node (lf 711654513434574986) (lf 8412535051706494795828) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 14027448519) (lf 1053968771272491110) (lf 14027448519) (lf 14027448519)) (node (lf 2105595) (lf 122052099637256) (lf 2105595) (lf 2105595)) (lf 16644104312)) (node (node (lf 1053937981860438154) (lf 900819989488533558) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 66526426882073) (lf 1130488178260787212) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195173) (lf 107758045659168) (lf 3195173) (lf 3195173)) (lf 1026904284635545624))) (node (node (node (lf 9887652990688889487364) (lf 15033663546) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 2039989) (lf 109964048269376) (lf 2039989) (lf 2039989)) (node (lf 1892553) (lf 134703328296998) (lf 1892553) (lf 1892553)) (lf 3408241)) (node (node (lf 99516339658901) (lf 105564659515436) (lf 99516339658901) (lf 99516339658901)) (node (lf 98531217821735768226848774) (lf 1053952272424058952) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17248952529) (lf 134706147213400) (lf 17248952529) (lf 17248952529)) (lf 1053936877918584843)) (node (node (lf 6375596055) (lf 8855301945472603127860) (lf 6375596055) (lf 6375596055)) (node (lf 132506252353681) (lf 131956428750960) (lf 132506252353681) (lf 132506252353681)) (node (lf 17248952545) (lf 8781316788803793485836) (lf 17248952545) (lf 17248952545)) (lf 1080989262411497483)) (node (node (lf 1062952877763674252) (lf 119858982273078) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 69825364418591) (lf 137998775877654) (lf 69825364418591) (lf 69825364418591)) (node (lf 3211569) (lf 130854635290662) (lf 3211569) (lf 3211569)) (lf 109961363914776))))) (node (node (node (node (node (lf 286725) (lf 9150485864056349065240) (lf 286725) (lf 286725)) (node (lf 7449485359) (lf 8634103147273783115830) (lf 7449485359) (lf 7449485359)) (node (lf 123710025195679) (lf 134702926315542) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424565) (lf 999907975236206630) (lf 3424565) (lf 3424565))) (node (node (lf 774704907479523466) (lf 12886179904) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 32439015923739) (lf 14631305280) (lf 32439015923739) (lf 32439015923739)) (node (lf 1974473) (lf 138002265882662) (lf 1974473) (lf 1974473)) (lf 3391859)) (node (node (lf 810733704834072708) (lf 9150449846254446313516) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8486430125394151096454) (lf 128657222615126) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 811059) (lf 891789696731021320) (lf 811059) (lf 811059)) (lf 98964502642699)) (node (node (lf 14966579351) (lf 1008916279773954100) (lf 14966579351) (lf 14966579351)) (node (lf 8855446076609906933904) (lf 1053967665586847844) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3187075) (lf 104463000174604) (lf 3187075) (lf 3187075)) (lf 1117019160485757030))) (node (node (node (lf 1204359) (lf 1117015863091724312) (lf 1204359) (lf 1204359)) (node (lf 11216124835161333678096) (lf 1026926274868150330) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7181475939) (lf 137999044444186) (lf 7181475939) (lf 7181475939)) (node (lf 3440961) (lf 114355115524144) (lf 3440961) (lf 3440961))) (node (node (lf 1695883) (lf 15704752234) (lf 1695883) (lf 1695883)) (node (lf 105015575691422) (lf 1117012567241195584) (lf 105015575691422) (lf 105015575691422)) (node (lf 9224444022773874507946) (lf 1130534359763107882) (lf 9224444022773874507946) (lf 9224444022773874507946)) (lf 3441023)) (node (node (lf 6715326495144419672198) (lf 11543756844) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 114912455614661) (lf 1835134) (lf 114912455614661) (lf 114912455614661)) (node (lf 2040053) (lf 5905842184) (lf 2040053) (lf 2040053)) (lf 126452897726522)) (node (node (lf 15235113123) (lf 8855464075059188760628) (lf 15235113123) (lf 15235113123)) (node (lf 729157) (lf 137998775795720) (lf 729157) (lf 729157)) (node (lf 3178761) (lf 104463537471508) (lf 3178761) (lf 3178761)) (lf 774702702684110872))) (node (node (node (lf 4630618117) (lf 1116976278928293912) (lf 4630618117) (lf 4630618117)) (node (lf 819754100241744018) (lf 16107044922) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 195719848542244) (lf 138002668584992) (lf 195719848542244) (lf 195719848542244)) (node (lf 3178833) (lf 999906875724726340) (lf 3178833) (lf 3178833))) (node (node (lf 5436088337) (lf 1117024659453182064) (lf 5436088337) (lf 5436088337)) (node (lf 13624729795) (lf 1116998269160849472) (lf 13624729795) (lf 13624729795)) (node (lf 69826438324327) (lf 138001998397510) (lf 69826438324327) (lf 69826438324327)) (lf 10200743943)) (node (node (lf 10330573015638421454868) (lf 1026915281496997932) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 5436465227) (lf 1026943874704900182) (lf 5436465227) (lf 5436465227)) (node (lf 16577781943) (lf 130854635290632) (lf 16577781943) (lf 16577781943)) (lf 1835015)) (node (node (lf 10847144912193109417990) (lf 7896071254737473241142) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 135804116066455) (lf 134703730999304) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293463) (lf 7453250302382673575962) (lf 3293463) (lf 3293463)) (lf 100065759117336))) (node (node (node (lf 9740205138888510980100) (lf 12215091254) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1107989974220161174) (lf 1080989262411497530) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16577781959) (lf 138002668584996) (lf 16577781959) (lf 16577781959)) (lf 3359079)) (node (node (lf 10403111059) (lf 819749698637578284) (lf 10403111059) (lf 10403111059)) (node (lf 125357547602052) (lf 119860190232648) (lf 125357547602052) (lf 125357547602052)) (node (lf 8855513644349823500462) (lf 134703462678598) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 131951865233419)) (node (node (lf 86321998758028) (lf 119858847498292) (lf 86321998758028) (lf 86321998758028)) (node (lf 16040714443) (lf 128657491214442) (lf 16040714443) (lf 16040714443)) (node (lf 2105533) (lf 666609713080860684) (lf 2105533) (lf 2105533)) (lf 123159664312331)) (node (node (lf 26941055131661) (lf 126456051843126) (lf 26941055131661) (lf 26941055131661)) (node (lf 122610245066955) (lf 137998104920076) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227943) (lf 5905973284) (lf 3227943) (lf 3227943)) (lf 83571339903000)))) (node (node (node (node (lf 155659) (lf 125354526933016) (lf 155659) (lf 155659)) (node (lf 12819226795) (lf 8634112154473037873206) (lf 12819226795) (lf 12819226795)) (node (lf 122610245099679) (lf 1103490770423824406) (lf 122610245099679) (lf 122610245099679)) (node (lf 3408183) (lf 104465013866538) (lf 3408183) (lf 3408183))) (node (node (lf 253963) (lf 1053947876390813760) (lf 253963) (lf 253963)) (node (lf 1414162721943142426) (lf 128655746220096) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 61030076604459) (lf 138003608223782) (lf 61030076604459) (lf 61030076604459)) (lf 3408249)) (node (node (lf 47830433718291) (lf 1008916279237083180) (lf 47830433718291) (lf 47830433718291)) (node (lf 44535120453701) (lf 1835226) (lf 44535120453701) (lf 44535120453701)) (node (lf 2007267) (lf 104463536914440) (lf 2007267) (lf 2007267)) (lf 12214255627)) (node (node (lf 10625612834976808763408) (lf 15033860148) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 679955) (lf 8855491124144743727206) (lf 679955) (lf 679955)) (node (lf 3252619) (lf 104463000272908) (lf 3252619) (lf 3252619)) (lf 1117024658043895920))) (node (node (node (lf 1335435) (lf 8855464059666025971736) (lf 1335435) (lf 1335435)) (node (lf 3959857203) (lf 1116998268757737530) (lf 3959857203) (lf 3959857203)) (node (lf 6913024067) (lf 1130514567479771162) (lf 6913024067) (lf 6913024067)) (node (lf 3162439) (lf 107764890927172) (lf 3162439) (lf 3162439))) (node (node (lf 1433759) (lf 1026938373254447190) (lf 1433759) (lf 1433759)) (node (lf 175926222913568) (lf 8855464081656258527296) (lf 175926222913568) (lf 175926222913568)) (node (lf 16175177957) (lf 134703462531120) (lf 16175177957) (lf 16175177957)) (lf 109960223064075)) (node (node (lf 7896026205551422750854) (lf 1035947772606201900) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 114362699792580) (lf 15301853284) (lf 114362699792580) (lf 114362699792580)) (node (lf 8121147495) (lf 107756703236104) (lf 8121147495) (lf 8121147495)) (lf 12886007872)) (node (node (lf 55528894341157) (lf 1080962875072053300) (lf 55528894341157) (lf 55528894341157)) (node (lf 1531272257321074708) (lf 16441966600) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 3293449) (lf 82469277958166) (lf 3293449) (lf 3293449)) (lf 8412490000317058220056))) (node (node (node (lf 13221601413) (lf 119858311430188) (lf 13221601413) (lf 13221601413)) (node (lf 169328347856916) (lf 117656200593466) (lf 169328347856916) (lf 169328347856916)) (node (lf 15906676933) (lf 138004682096672) (lf 15906676933) (lf 15906676933)) (node (lf 3490133) (lf 999913472794493008) (lf 3490133) (lf 3490133))) (node (node (lf 1204243) (lf 981883686356418604) (lf 1204243) (lf 1204243)) (node (lf 15235375299) (lf 126457259802696) (lf 15235375299) (lf 15235375299)) (node (lf 69826438324271) (lf 16443228248) (lf 69826438324271) (lf 69826438324271)) (lf 123155503964184)) (node (node (lf 10268893333) (lf 1053936879261270060) (lf 10268893333) (lf 10268893333)) (node (lf 5302214727) (lf 8634112172065223917654) (lf 5302214727) (lf 5302214727)) (node (lf 206716307161176) (lf 1071964470836232200) (lf 206716307161176) (lf 206716307161176)) (lf 15301640203)) (node (node (lf 58827831894059) (lf 8633941017687197483062) (lf 58827831894059) (lf 58827831894059)) (node (lf 1108003719927611542) (lf 16442392584) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3277083) (lf 108856349081632) (lf 3277083) (lf 3277083)) (lf 8633895965198249279512))) (node (node (node (lf 352267) (lf 1053942378832674870) (lf 352267) (lf 352267)) (node (lf 16711688375) (lf 1117019159478976570) (lf 16711688375) (lf 16711688375)) (node (lf 16175128805) (lf 134706147213348) (lf 16175128805) (lf 16175128805)) (lf 3441003)) (node (node (lf 7748434236364146507923) (lf 119858310627372) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 56630151028807) (lf 123158725115976) (lf 56630151028807) (lf 56630151028807)) (node (lf 1974385) (lf 134703731114058) (lf 1974385) (lf 1974385)) (lf 94561892663303)) (node (node (lf 103364630315148) (lf 98964502691892) (lf 103364630315148) (lf 103364630315148)) (node (lf 1712209) (lf 1053967672163516516) (lf 1712209) (lf 1712209)) (node (lf 1153058959936815292) (lf 855765302456254476) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 126458870685798)) (node (node (lf 1351104630041640972) (lf 12214845494) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1126021967331868874) (lf 134699570364428) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162411) (lf 107758045659172) (lf 3162411) (lf 3162411)) (lf 981890282084106264)))) (node (node (node (node (lf 548883) (lf 136349643374616) (lf 548883) (lf 548883)) (node (lf 62126769446959) (lf 8855491097756464660534) (lf 62126769446959) (lf 62126769446959)) (node (lf 141302345490641) (lf 134700241453078) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359035) (lf 108864402407472) (lf 3359035) (lf 3359035))) (node (node (lf 81605370723245044590002182) (lf 123158725361736) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12685058205) (lf 8412679173491640680512) (lf 12685058205) (lf 12685058205)) (node (lf 131407546245347) (lf 138001461362730) (lf 131407546245347) (lf 131407546245347)) (lf 3506553)) (node (node (lf 47832446984211) (lf 900814491930394668) (lf 47832446984211) (lf 47832446984211)) (node (lf 44535120453641) (lf 16107913328) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023635) (lf 104463671148552) (lf 2023635) (lf 2023635)) (lf 1035927976698888199)) (node (node (lf 1335331) (lf 131953475846196) (lf 1335331) (lf 1335331)) (node (lf 14430134419) (lf 1117019159881777254) (lf 14430134419) (lf 14430134419)) (node (lf 3318163) (lf 104463000600588) (lf 3318163) (lf 3318163)) (lf 774704908015599640))) (node (node (node (lf 1597603) (lf 8855473066865280729112) (lf 1597603) (lf 1597603)) (node (lf 3691405331) (lf 1117002666804314170) (lf 3691405331) (lf 3691405331)) (node (lf 15369789603) (lf 138000118136864) (lf 15369789603) (lf 15369789603)) (node (lf 3293511) (lf 999907981678854214) (lf 3293511) (lf 3293511))) (node (node (lf 1187857) (lf 14631010430) (lf 1187857) (lf 1187857)) (node (lf 4765294659) (lf 8855473088855513284672) (lf 4765294659) (lf 4765294659)) (node (lf 1957999) (lf 16442392624) (lf 1957999) (lf 1957999)) (lf 131950455947275)) (node (node (lf 48929945346069) (lf 119858311184428) (lf 48929945346069) (lf 48929945346069)) (node (lf 129207314800843) (lf 15436071014) (lf 129207314800843) (lf 129207314800843)) (node (lf 8523800663) (lf 12751077384) (lf 8523800663) (lf 8523800663)) (lf 1026930675263766600)) (node (node (lf 10773348923200854310916) (lf 119858981716022) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48934106488855) (lf 138000118136840) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211535) (lf 104463671689238) (lf 3211535) (lf 3211535)) (lf 774702707247513624))) (node (node (node (lf 73735) (lf 94568470003756) (lf 73735) (lf 73735)) (node (lf 1499191) (lf 131956025983034) (lf 1499191) (lf 1499191)) (node (lf 61029808365607) (lf 16443228196) (lf 61029808365607) (lf 61029808365607)) (lf 3318163)) (node (node (lf 1812127763) (lf 819749694074175532) (lf 1812127763) (lf 1812127763)) (node (lf 55530236715075) (lf 13422805064) (lf 55530236715075) (lf 55530236715075)) (node (lf 110621361574202983892762670) (lf 1103490773510832196) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 1053925882802143239)) (node (node (lf 10404224882845061103626) (lf 7379517383576880857140) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 7449731143) (lf 1080981566769725526) (lf 7449731143) (lf 7449731143)) (node (lf 2040055) (lf 111056580591624) (lf 2040055) (lf 2040055)) (lf 16107233392)) (node (node (lf 129204361732267) (lf 109963377180726) (lf 129204361732267) (lf 129204361732267)) (node (lf 8120901719) (lf 138004682096648) (lf 8120901719) (lf 8120901719)) (node (lf 3244321) (lf 5905973280) (lf 3244321) (lf 3244321)) (lf 10201022488))) (node (node (node (lf 1400971) (lf 109961632350266) (lf 1400971) (lf 1400971)) (node (lf 1581237) (lf 1117024657037197370) (lf 1581237) (lf 1581237)) (node (lf 16175128777) (lf 16844718118) (lf 16175128777) (lf 16175128777)) (lf 3309935)) (node (node (lf 3556941829) (lf 1116987273641410604) (lf 3556941829) (lf 3556941829)) (node (lf 98530627489893313900199942) (lf 1035937873914544200) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 202317723467824) (lf 134704133767248) (lf 202317723467824) (lf 202317723467824)) (lf 123156845395975)) (node (node (lf 6375612447) (lf 981890283963154484) (lf 6375612447) (lf 6375612447)) (node (lf 123709085573321) (lf 1080992568462671978) (lf 123709085573321) (lf 123709085573321)) (node (lf 210015244632158) (lf 7674512144379207122956) (lf 210015244632158) (lf 210015244632158)) (lf 1035953265466703879)) (node (node (lf 129754989961386) (lf 963870384271835190) (lf 129754989961386) (lf 129754989961386)) (node (lf 9224371956382669815962) (lf 134702926299156) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309867) (lf 12751077414) (lf 3309867) (lf 3309867)) (lf 8633941001194523066392)))) (node (node (node (node (lf 1138821) (lf 8634040080386325397528) (lf 1138821) (lf 1138821)) (node (lf 62126769446929) (lf 1116992771602710582) (lf 62126769446929) (lf 62126769446929)) (node (lf 140752589668560) (lf 137999044313114) (lf 140752589668560) (lf 140752589668560)) (node (lf 3522875) (lf 107758045659184) (lf 3522875) (lf 3522875))) (node (node (lf 1433745) (lf 1786012) (lf 1433745) (lf 1433745)) (node (lf 105565935550638) (lf 1026940574693621824) (lf 105565935550638) (lf 105565935550638)) (node (lf 9224444023324234498250) (lf 1130517867088445482) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3416479)) (node (node (lf 84023517546404981246148614) (lf 126455380754476) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 48933166948361) (lf 15436873830) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859795) (lf 82469277843464) (lf 1859795) (lf 1859795)) (lf 475147)) (node (node (lf 2886000675) (lf 1026940573888315444) (lf 2886000675) (lf 2886000675)) (node (lf 729171) (lf 1117024657439916144) (lf 729171) (lf 729171)) (node (lf 3482023) (lf 891794094777696276) (lf 3482023) (lf 3482023)) (lf 10470227992))) (node (node (node (lf 2483101701) (lf 9150638986443679940632) (lf 2483101701) (lf 2483101701)) (node (lf 12148170915) (lf 1835066) (lf 12148170915) (lf 12148170915)) (node (lf 15772442819) (lf 16845881376) (lf 15772442819) (lf 15772442819)) (node (lf 3195211) (lf 130854635290712) (lf 3195211) (lf 3195211))) (node (node (lf 2214731785) (lf 125354795581540) (lf 2214731785) (lf 2214731785)) (node (lf 13356277955) (lf 9150639008433912496192) (lf 13356277955) (lf 13356277955)) (node (lf 69826572574823) (lf 138004682096688) (lf 69826572574823) (lf 69826572574823)) (lf 774702701744422923)) (node (node (lf 18143619751945) (lf 8486529189186280128556) (lf 18143619751945) (lf 18143619751945)) (node (lf 1053962173398212746) (lf 136355548954736) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7986667575) (lf 107764890763272) (lf 7986667575) (lf 7986667575)) (lf 1117002667811340360)) (node (node (lf 56628540203047) (lf 1116992771199549494) (lf 56628540203047) (lf 56628540203047)) (node (lf 103367511405016791359471638) (lf 16845881352) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326223) (lf 891795195497594902) (lf 3326223) (lf 3326223)) (lf 8486313005409049673752))) (node (node (node (lf 1237127) (lf 1116991674104348724) (lf 1237127) (lf 1237127)) (node (lf 1396180759362289686) (lf 136354475212858) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 13208400242012121219110) (lf 134703462531108) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424613)) (node (node (lf 10134659219) (lf 8486322023603420708908) (lf 10134659219) (lf 10134659219)) (node (lf 125357748953282) (lf 9150548940839411433544) (lf 125357748953282) (lf 125357748953282)) (node (lf 131407411994831) (lf 1103512763743715396) (lf 131407411994831) (lf 131407411994831)) (lf 1116976279532273688)) (node (node (lf 981871590655615114) (lf 9150404814656219037748) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14966989007) (lf 1080990369036763238) (lf 14966989007) (lf 14966989007)) (node (lf 2056429) (lf 130849266401288) (lf 2056429) (lf 2056429)) (lf 16643981323)) (node (node (lf 1053936882281627786) (lf 117659958689846) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8120901705) (lf 137998104789004) (lf 8120901705) (lf 8120901705)) (node (lf 3227941) (lf 108857557303328) (lf 3227941) (lf 3227941)) (lf 1035911484024504344))) (node (node (node (lf 95118293082253) (lf 125354795368506) (lf 95118293082253) (lf 95118293082253)) (node (lf 1581209) (lf 7896107289032050409536) (lf 1581209) (lf 1581209)) (node (lf 1974501) (lf 138001863180326) (lf 1974501) (lf 1974501)) (lf 3441009)) (node (node (lf 99516339626117) (lf 981890283426283564) (lf 99516339626117) (lf 99516339626117)) (node (lf 98531217821735768159698950) (lf 1080973870188331080) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153054011731837136) (lf 1130534363252768862) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 94566456066055)) (node (node (lf 10671579287) (lf 864790092957876276) (lf 10671579287) (lf 10671579287)) (node (lf 1080987069898670280) (lf 136354475262072) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17248952513) (lf 675616915825278988) (lf 17248952513) (lf 17248952513)) (lf 1053968765702455398)) (node (node (lf 129754989961356) (lf 1080987068085960758) (lf 129754989961356) (lf 129754989961356)) (node (lf 1576312102153994270) (lf 137998775910422) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3244337) (lf 891820483057057830) (lf 3244337) (lf 3244337)) (lf 7896107267041817853976))))))
set_option maxRecDepth 524288 in
private def p24007 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcfa77fc35b1dfd3c6606280c117593ba61a9835719c5165e2f185eb0b0e165c2d386371dd13c1678980731e12144c28d846d01322eec1038c7319362edc1ab80c11e0a032c78c80b31dfe327415d82f90c5e18dc2c385970b4e17ac033800703853c660c28efd184a3b9c02f82a7016a095c1af81c71946179c0bd8f178b1e3c562dc80969e0b157c2ae84ff1e093c4e0c2820f04c60a9a782c55b1e0a327a774cee900cd3c4634586329e1f17ac32b86369e1715645c78a6d039a0892784c05b00ba320a782c4f116bd3c0e0cb81e097cf067c0e14bbb97762f9a65cc3b319713bfe0398efb8ab6156419f4bbb97763be605f8c3a9d9307345364be781323bfc63b820d17ce05c40c28181184e01b477c4be797ce01cc63b80991e0a3c2c64a8ecf015602cc7648efb1e053b260cf8eff041a016c2ad85591d92070c229845b19623a347848cb3012e123c2db858b0c7e2d9c19a84bf056a2d8c24383069e1b156c7834ec99dfe083402d85e70b1e16e476480969e17083c7674f058ab201b40378c27192a397c107803303c13c0e77f820d1df13c0602d855903823b2c0cb8c95041e078277dc0731d912f9e04c8eff18ee083402d8bd717ce3b4c0358c951df63c047828f03012e0a9c0528ec9987605cc0ba8c271d923012784c55b1dfa309c0bd8cbb1e0f0f0c20a4f05833e01ac106805b0ab615642db85b90b16163c2f885e70386116c6588e8d1966123c0e981e918a93c067808be69df731dc5eb8ed3192a067c5f380991dfe083402d82570382179c2c785b91df63c0e03581711e053bee63b8bd71da632540cf820d00b6095c0e085e70b1e16e45f3806b1dfe3bec781c0971e0302ec61d4eff8ab615641a9835719663a346584efb9df63bf4613817318753bf603a8ec89df730140ba8c3a9df330ec62a8bbb197e301277bce8d19d13bd6031800502353bce34e85fc9de301e41ad80b49ddf1a2c2e14eed8b863bae34585b89dd3002417c4ee780da01bc6124ed1819203045e64ec380e60212760cc2502f2300a75fc69b0b8133fe02c8eb8997f016401f80bf0272324e0318c71812e3b0c2d34c5d8cea173a193cc5d17620c4c6304193864e0b8a04cced1197e31c464981991d8201cc0c981e30ac2157c2ac81f7041e07840198ce1186201b404c8ee5018a313a04cc20f0ab23b0403981e1005202641a28ebf016a062467f4ee5840a016c04b8ec70b720aa42c7829f0bce095c0e04ee39d960aa412b829e810701cc04146f58dea178a770c2211d16070276fc69b0bc53b3e153826d05453b065eb819299f31a742e54bd78ac2157c0ff4099832615842af81ff0326027404f82a3197e0aa4050809903c6156c2ac80cb067e33e46278bd719ea3b3c02b8071192608147604ca78d3618ba321c155012e172c2c9c69d0b6d00360aa85cb0b9e162c2c985b70c86025c006833282bf01d40af4193997e3b4c653819303ca31c275cc0970b6a174e2c385d3032133860c08e5e926b0314767805b031e174c2eb85d90b0e163c2c985b50bc616ac3008097038601a4031822708a60bbc1b8804119d633e47378ce0909f046c03187ad8b821bd634d85a68327064c14f82630ab624dc37a8193053e3b447698ca7183a3ae413982710a6e24d43d685731cba396237ac55b0dea02740c0884e83270aa47698ca70ab623bc2ac8931039e3b440c94edd8d461a12769c55900ee3b4a75ccedd019e035c75c4193832632fa76ec059053e0a8c12b82010242324c2e3819f03823b6e2cb85ea9db30d6c20f4ed78d4a19b634f866c9dab17ac04b85970b793b262ad8ec89da7083c0ee4ed1989e3b3e0b8855b02e605d46188c1d1d9b01d47644ecb833e0702764c0e702c5064e0c98c4e9d8f0884762c0970bf63b0e34d85b49d83156c2ac80c9044217ec2c385b5012e0d1c1a48ebc8327031411086010b2617640c9484f8ac2156c427816b02d201340424ebf8ab615641aa83511d7b33ac7468cf49d770274340c09f054d167e2cf86809d5314b475485729d7330c472fc55b0c2b01d40b142a18a5a397a14fc2a1015e0a7a2d1c5a30c293ade7528ea99d521a8275ac52f0a9d3ace29685749d373a6c30b4eb1845e3abe2a98ead849e3aae34786058d3e18122cec6910b3a189c1554ea98b4a1a342a94ea78a5a154a311c5a50c453a9629c85749d470ab412f8ea18c461836351860c8c0f181c156859d0c4d3a7e35086a30c053a76116824e8d13045412f45c98d12142a2d0c5a10b913a6e351868c9d331674308825e8ca31a8c3284e978d26181a74ac21f031a0aba749c57109e60e2635086a30cf50dfe1bf80a107113a4629c825c9d1f008401a82e081df0f0c1e080ee8a2f0b1c28b4e8d80f20d8c16383429d17178c34d85fa9d130a442b74e878cea1712742c06106c63a0e1838e8188c6119c2924e7f814e02b401c43cb8a8a0f2c0308363060d39f60308363060939ee1b680b49cf3145428f83cc9cef0d7c1c34e7586e639ce317869b0c8d145e03c836306750f461e88517079539c620b856e9cdb01e41608e6c9cdf0d740308327057e0c1a736c35b067539ae149856e9cd315442238e678d1e399634f865c9cc70ddc1bd80b49cc314b423684b71cbf15442b98e5d8d1a396e35186a09cb314c41ee85529caf14cc2a94e55843613da729c2330511) (ReplayFast.packedGroup 6 0x2c41a1458b873e08742ad855908b2162c6098c0300f22d3a2c5c459073e08745dd80990ab6156428d85130b1601e4746846d106a31cc5a7c20f03c200dc1a1826d141f02c415348358ab2156c746807900b2081c5d4826d169e02cc1078343193630dc01a82b506ae116c062817519c2283c41a811505fe18cc7738f16969f15642ad8e8d00f2147428982a7016206241a183d3006e0784571cc9b1946116c1dd8b4e8b17156464e8c8700ee083c0ee81e103c600cc0cb8c4519c209b40628175185e0a9c03681891dca0d64679445980de0e7c10e80991776081c2ad855908b2321c6008c351d1a0a1c1ab8c8288b32eec78c806f073e087404c82070ab615642c581e517fe31946198e8d02ea31841ab8458873f2eec78c809916ce123c571839f06a601c45dd820708b205d42c581e51865162e0cf805b03a617bc2f885870b1617ec2f28ee304412ea613f89ad84e20a7a22cc19f00b6081c2ac8ee5012e07942da85b90b0e163c2fd85e717ce3b2c22c825704b20a7c154828104ee089c25f89ad173a09345c7ceab0aa12d9e571809906a601c45dd820716ce3b4c61b8bb702ea32fc6294b678ac2157c0fb8bd700e6078c571839f01320d4c0388bbb0ab2083c0f08033032e33845b38f191dc92d9e0ba8179183d2b8e1cf809906a601c410e8bbb0ab22b8c6018077041e07740f081e30066065c5fe8ce1018a2fec0b98ee495c701c410385610abe15640e5848f033e2e9c5ff81f70182079476481d3129e12fc3b5c5f11de6089232ec03d00c50e7e1cf8c348b4b3ab42a8439f81322eec10e8c0106a601c4103828782ea2ed465f8c50843b3c4c10e4223990e116c671421d843a02642af855d0ab615645c782870446321c03c839f0972131c2d28f1b09fd16c634e85b08b4b156c5b544559d8a08921cfcbbb01320e7c2ac855b1776157c2ae845512622d8c5eb8eff09fd11560f28c50873f156427884bf19123bfc5eb8be303ce253a111c099030a3bf410e8287171e3b9c5dd855b0ab2088c7468bdd03ca3192111c09908b6067c02d8bbb040e338c1cf845503a617bc2f885870b1617ec2f28ecb04ae0a7c1548223044213c405e8ce51dfe2fb222ac0990ab612e426384551dfe2f5c49b44558abe15742ad84ff16d50e7e04c845b1776157c2ae81e717da3bfc27f8ce509e2326426381cd14f10a1e5c781851dfa3b9c5dd8099091e0a1c611839f03ca3082042c07301090e7e0c28efd033e016c10381d30bde17c42c3858b0bf617947658257053e0aa411080c117510a1e04c8b8f030a08745dd82871dfa3b9c247839f191e2f7c6418455091e15842af855b0ab216940f28c6c873f0d4c22982070abe15742ad855902f62d9c25f8b6309fe11fc2438b5b15c60e7c6418e6f05b631fa1cfc55b0ab21dac15d83350c7e162c2db8097018a30d2143c099171e123c0c28efd1dce08745dd8457050e0e7c0f285a58ab615645b384bf16c6121423f8b6516b6111c759859b9cb6196a1cfc19f00b6123c103855b0ab2074c2f785f10b0e162c2fd85e51d96095c14f82a9044612fc5b343258a163b7432d4287843a026422d845708b22e3c2478353030a3bf47738bbb0ac2157c2ae855b0ab205ec5b38a55097e0a1c5b184ff090a11fc243836f16ca2d6c5718eeb018231b40f284470cb619742d2859b0d0a18ec285839f06493bae0cf8ee503ca39a25c7c1851dfa3b9c10e80991776081c2ad855918e6309402d845b19363a345ef8f0d193a328c1a9817b012e16d42db85b90b0e162c2c785fb0b96179c77581c104ae0a7c1548227097e12e45b3421d830a3bf404c8bbb040e156c2ac8b8f1d1a2f7c10e8f1318e6328c6128c9d06b206145ef8ca302f601c402d8f05012e3c360608bb69e0b01c402d85b70b72162c2c785cb0bce070c775c01502a93b26037805b033e2f9c0e985e50d3a17c210ec09917762e3c0c2821d17ba123c0e585610abe156c2ac8c6d83ee24c25eec06f030a2f7c2ac855b1d1a3bf46178c8719e605ec0cf83591e0908760378bdf0ab2156c7468efd040e07945ee821d18da30bc6438cf302f6016c5f383591da9327e77585e698db156c2ac848f0ed60d4c636806f193e163c2f38be718a1327e2dc809702f605dc60f4085819602125eecbdd091e327a676c05b17cd327e2ad8559193211e45ae4c998ab615645b14bdd80de2f7c2ac855b1d1a3bf41038c2f190e33cc02d8be706b205ec2f3858f0b72025c0648bdd19d92f7e1b48f0c97bb15642ad8e8d1dfa30bc103835d1e1a33cc1ac817b17be025a5c7c0991776157c2ae851b0a2611b464c8bdd193e07947648b8f09fe3bfc78f848f18c93c7e2ad855916b93b262ad85591e3e07345ae4b8f8ab23b245c74c9f99323c8464f4f2389762d82790c5610abe3c260e581f6993f144c28d846d193d3c167728bdf818a31125eecc991e12144c28d846d030a3bf404c8bbb040e2f5c7828bdd03ce327a5eec06f17c62f745ef8be7018a05cc76a4f058ab615641a28ee9194301e419f4c9f8ab624ba64ccf0901322eec1038f1318e6326c5db8357018232645f28ca11e3932667908f13176e326c0398f05062e0c4c64f8c990196013c0424f219e262edc64d8bd71e0a328618c8ca09e3f156453884bb14d53c7601d859700ce070c2d380190b0e18bc17c4f1b86b6)) (q (ReplayFast.packedGroup 6 0x2ff405f80970b6e1a742e5863f0d3f0cd400b81548c03063c0c381891811170e05780a30ab2065c0cf81e1180513062e181c6831f13040c78c3e8b873a2c11344c1831e170c2608601016202bc05180570ab230ec060869f189e13b4274845309de089c2ff868b0bce070c5f38c368d3f12dc0d045c3831e058434f85c3183d1a7e0c48c3e8b87063c62682a90982170c5f480d700da05c402b869f199a030c1a586428d3f188c06b810b00ae1d9c0e185eb0cae1a7a3b3c0b1015e02a428985590a3a114c2768cd508b6331c19583cd06111a7e03681710ba20552343c69f0d0e142a2e1c4c1031e0a7c12b85c30c03081461d45c3821605c402b8ba7188e171433a85e918c9130661a818f8b8606243b3818f016202bc2ac81a109da13a4647810b0a26157428e8ba908ca11dc644841f19060f4c1dd831715b1063e09c80bf00ae30640c785d70bb21a2c33a85ab0bce16ec3008063027231540038003017e05c405880af00ae15641028227012e070c27784c109d224d20c7c139017e05c40c74c19827202fc0b88c191887015c63f45c38ece04e40b085c31856035c6214ce5850e17fa2e1c5610aba0acc2e147678552170c3b34cd18b561a2c2eb81908c4702bc0518559032e067c3114c9f863e33422e9c5d30b81170e0b08257053e30ac06b8139017e05c405880a900ae06442eb868b0b56170c64f811d061a0ec466883b7063e331c66182bf0609327e09c80bf1933015c0344c7f807e018a613c139017e08144274be588a613b23b3c76700ae04e40b88be5188e170434d85a7027202fc0b88057109e018c102803f18a92f9609c80bf02c205c44278205184d1d9e0b0813902e2015c611806d01ae311c2e1868b0b9a05520b0c18102c231ea2c5c55b0a2615742ac851d00de01ac0388be5193a162c7468eff07760f4c20f876698db080c6554c678162028c77d4c65815e028c2ac8ecb038230de7818c36909f015c63286570bd6070400a8007109d319602b85af0b8e3bd25ffcc9f038d05860b0818117fd2ed62ad855906a20d546098e8d182105860c08057176a30fc05f813900c6169c34d85b50b8205845f4c205195505860c08c3f027202fc0c18cd302e2015c2ad855902c22fe4068811d0776331c7468ccb00e20d4404b4161830230fc05f818319a605c405880a300ae05845f4806b012e0d4477d8cca8b27006c04b85930b1117de32b85f698c3037c32e46398c4218e2629c5b7012d312e5d682ae98330c9c0c74ba7974e30622d9c2870b65311e06b811a83a301bc0e84c458d4a186634f86189887015c05f8175031e046c619ceef0bad17d633a85f4975b1a443134ba7975a2ff40a28ba6975b04f409d8bac98333064625813917a1308619583828d231a4c3484c158b7a025a606cc2b17ff2edc604464d8d3e19325f6c133049d2f8e117824e8c47078464b46178556188c30b4be19d5609325efc1e518b12f7627784e497af08bc1264bcd83020a9a5e4c19703bd2eee2968550976f05fc77e416180ea156c0b04bb580ea156c01d803d17d22fe40b0c0e102ca05825d8c23305152ea62ac821306c22e8e27c84e88d431a8c3508eb296cf185c351868d0aa12d3e23284ec95c70d8405a48358406081463947818342084c2ac8ecf016219ce276847909d1197602f818504c6049a0e4c05b0b7617a404b84d1039117be0e980970b2617c22c7c69b0bdd162e2ad8559193a3a3464d458780ee083c2ac81dd03c2078c0cb8ee488b3327c765439f8d16179a193c5d7050f1a2c2d5422380b6197210ec139031d048602c80971dda04820d0c1a1073e321c04c8bbb043a088c639806f0ab2156c7468c8306ae300410382871869096e3518616844701e42ad8559041e078401b834301623b3a0d0c05b08b20e7c10e80991776081c2ad855903423a346098c6517920664060803f04460c9c11284b90386178c2c385a704b50c9e02d85ff0b1e16ac12dc06302723112111c1e303ca3b4c64e41a180b60e7c10e80991776081c2af855d0a36144c236858b044631946308bb1106a0d5c22d832709fe319c278831715ea165c24184890386071c5c08b930342096c73443279762318402d855b1dfe39b45f083271e39088e04c8bbb073e016c10381990ce62f241118ee919c603040e18597063233c2339c099177608741cf858b175211642af855d0f02116c25c84c7178a2b8c33984fe95c72b8c4224781977620d40cc85130a3611b402d8099040e070c2f185870b4e1e045e2803f00c62b8e09c8c42906b030405e8ed11dfe2e8a3c0c09906ae178c2c385fb00f2156c2ac87811e3602645dd82070abe157427f8bcd09e2089478581e31da62eda3c0c5e30b0e169c01f859700c60c5c09c8c470ce701e42ad85591e35162e02d82070ab6304c5ff8ba718220664060835708b6070c2cb8317062630547368c0c88b32eec1cf858b043a116404c8559106a19cc64e8c8700ee083c0ee81e10546078c0cb8c4502e206240c080c519e630bc1ac806d1dc919ce02c829f04ae0264103855b0ab2146c28980791d1a11b457180b3041e0d0c6398c9b006a0d5c22d8ce1156a1e040e38ec10bce163c2dc8673012e087c26a4ae38ab2156c74680790a3a144c15180b103120d0c1e9803703c22b8c63948358ab615646098c0300f2083c0f082a3006e) (q (ReplayFast.packedGroup 6 0x63e0b08ba3192d05860348ccc812332ac0d08cab00d22ea465a40698ab615640348345012a0d241a68347176a063c04880999d1a332a048c349068e058460d8ce280d302640d0845919560dbc2ae855f013213fc03480a30ab608a40488179056a3192048c099080232ac1b7855d0abe13fc034806d00ae15646098c7b044e13c4048807708a6115456c81e31791089e2ad85591826331c64b84f11d1a089a22cccab06de15742af809909fe01a4114836918ca15642ad806901320dbc2ae855f09fe32ac1148e8d080202cc053806d00ae304c66584f116c6115424781e303ba325a114c51b0a2633ac2368090813301a404c822908b2063c41a8205169e320a22cc0a304260a9c12b806d00ae0db41b58c8319d208140bd8587012e116464d422999620dac5a7818f0b56325204cc0690146156c04c822902f2319466382b59e0e3022114c0691956026403680570ab2331c63d8b4f040a325c0cf8be909c613bc5ef845481330dac663406986de156c28d85130aba157c2ac82eb00d213fc114809908da02442f18c7708b63c8c5ae422986de15742af806909fe0bac28d851308da304c655809189e2178a034c091062e156c2ac84b700d2084c27484ed08ee11d457382a115c901a604880a30ab601a4632841507620ad2034c091062e01b405180570ab208a463680970b6a16e434d868b0b4e18cc2f38c7b186a3b2c033806908a6095c004813109da0bdc05583b1022a04b46044229995608a41028c7a8453024403680570ab2025c64b8bfb04222f9462742279996123c5b14091862e0bac1b7851b0a2615742af809109fe11b41138c130bc613c41148caa8bc7156c2ac8b6b16c6131c5af422980ae31dc62c845b0b2d089e2008c1f0131024605983170146015c2ac836d044e02440bd8c65191e32ec15182a70552095c11485e3194508a605980a70ab207840ee819703c63b82113c36d016601b405180570d3e0a9c12b8227191e32ec102809708b231ca113c227039608a441a85ab841231da114c227014602cc34f82a704ae0d9c0368057012e16e434585e704523044643422980da015c04b85b90d1618cc2da869b0c8e0c5c2ac8c4717f9089e05980a30d3e0a8c1548367014e0c5c03680570ab2089c0ee81e318e631541028c8718a200fc03385a70b561a6c345862f0bfe2ff4114845317b9315602b8cb318aa0aec01f80670b4e1a6c3178cb905ed31ce2ac80b3014e0c5c05182a30552089c0ee81e300ae025c2dc868b0bce3b1c62cc0a301660a9c12b80a71e0231da113c0570ab232546398205012e30d411385b48d3f0c5c036805718f632ac62c82050d3d31fe666835d198d319e1e7841498cb05ec6694c4f8b721a2c3198bfd19952ffe5ff8096989b08247654c4788a6139427783748b87156c1a285591942170a318c63118771a7431f41618ab615641a5834702c130d602b80970b6a1a6c2d38067000e2b6260ec21301463b3a260c0971dda04720c7c0a300ae156410982a3054e13a427682a904ae13bc2298465031e130464145eb812e16d42dc869b0d16169c3198c1d05ed0ad618b834900ae30d410082130422325c63d819f0bd60bdc15a82bb186e332a2f5c5590c5e18dc34d86570c8e17ac1ba81c309de114c2714c358692156427484ed09de114c61a4c378ab615641a1c079068530d617e8e7306e9307e103820d18ed2fa602b8be8983b0024033433f80f20cfa60dc0790ab6156419fc365067d2d3e2ac8211169d306612b82a69827026466a4c1180ae3b2a5fec34700ae0aec5fe4c0580ae2ff618b82f88bc73b2c2f18597044f1a6c22985fb044e1392014c55900ee078401485610abe156403b81dd17fa02d2113c4ef044d30066508cca97fb032c0ff4bfb80ee156410881e1006e156c1b3834297d3114c56c4ba386c215641088ba28d3f025c01f869e8b7f16fc04b4bb58ab6156475e4935812e1a7e2da869b0b4e019a311c05702720472300c48f0669170e7748ceb069e33d22dec5b5012d028e2de8185014631ea0c7c4651961028e2e180b1015e156405184ed08a616f40c28601031e05c402b8c0d187e188c669806d017e2b642e5c55b0ab20d441aa8ccb1d1a331a2e1c5bd030a2fa42de818518f5028e2de81850146100666a820d18f5028e2de818519aa16f40c286010146334a0b0cef719e5028e2e185bd030a172c0b08c7b0146061431140a386b205c402b806d012e16ec33a86550b6a1a6c2fd818515b2116c229835902e202c405780a9014615646638c97195607840ee803703c60c2c11283b1097e10020b0c5bd030a058461545cb8b7a06140b08c2b06b2170c0b8805700da025c2db869d0c7e172c2de81850162028c2ad8559067e1a7a3b3c45b17cd1a7e036835902e2332c247869e8b8716f40c280bf187d16f6300818f02c205c405780a300ae15645fd8c01183601b42e18bb50ece300c0f08037126a307410685bd016202a4289851d08a6116c60883cd061524d60c7816117f6180460d80b10ab202bc6008bb50b8601b40b8805709da114c49a8ad9040a301256cced503851d9e0c7860118362ed460085c302c22fec0368171016202bc02b855904121d9c60e84ed08a616f60e185eb0cae16f404b8935818230123b3c18f180208243008c1b176a05845fd806d02e2015c6338c13091e) (ReplayFast.packedGroup 6 0x323e6088e56991335e409e8d60990f0cec25345b380c20f4203ec5b300f9320e03b820f016931fe06880d71ac516262c485a88983016426041c3840608840e181d098f7080c0cd81e503a531de0bf80e7025d31ce1b4830898b30d8c62c4c6d8302083c14e4c67884a111a084c39307e1040e08480210205319625d857298c312a42b74c59858e0c1a2bcc4450bea19ba174c5790add0b7e16f802505d1315602782c105c131462f1824c989f160420c4c4d8afa15ba623c57d06f2108261fc22d04bd30ce30d8e9717c530ae1fc83f0984f10cc24f4c1f8a92048c1e64c1d8d1e154a60dc57f0add10de21b8435007130465d682ac83db086c0f64c0d8a1e1282604c22f051d3016038806f09293006348866e892b109c24a4bcd841e2f32008c05b0c6e3c4476d8f15002202625ffc07106a616f25fec0cb17f3013c041409185f202440334be98872127a5f3c09100c92f965ef8e23063e38725efc3130632387a206c40d17bb0e4c1f74bd182fe039c0ae45d580fa17540c84bc98726100c1f746a389561a8a5e2c15d02be03b41f7466b83ca066c335446b8b4e019a234c04f1d85089e2208226859711a4235852485930b2c1648524977f16e42ca4bb58332310c37a81c097530ca41834ba380be061405a4b6b809a3b0a5afc187024d19e6104819f00de016c78a839f0cf11dae0c4876a8c8b066c0e98645036d2d7627584e9169f10e42524ae5856e0bda571c4db01690c2e0c2805f061517562d885d495b30b14172483586da1a0a3b5c2131cf51d9e1b483c306111a8e21984a48d3f08bc144469d86ba0c1234dc24d0d27181431282aa89fb3a1c2c844fb89fa13ec2b7441587ea1052345c09f013a0a8a342c3b5032230cc08e4683842613aa33cc1c10cef095c14e4675850e019a339c36b057e0c1a338c52b0a4e0a120fcc4ad03ed07d60fc856d03e919ae101876b03a519a610982a28ccf0aa414e4661850e018a32fc2bf05c9196606583828caf17c415642c5858a0b0c292465582f616f2327c2130549192e30686028c8b177c2f9463f9e1e0be231ec17b19fd0036038800c8c67016c56c462f80b62ffa0e4c20d039118b60308e828b2f01742cb462b82ea32fa1e5c3cb0799188e1638e8486eb0d2c1ba458b87f2162a310c1750c45187e0ba8c268c230d24602460b84123b22033c05700cd018e02b806280cb015c03241c180b607020e9c06f03a50556036815485f7017417d42f980ba0be203ec06b00f90bde02e82f685ff017417f42fd80ba0bf20e2c05b0389071e02d81c6823b016408e411f80b2047a08dc05902350cce0388332866b01c419a45c98d261722300c6930cd117e634986108beb1a4c32f458d8d1616322efc68b0bbd16f634d85bc8b0b1a6c2c245f18c5a18aa2f3c62d0c3d178e316860a8bc3196432745dd8d0619c22ecc6830cd5173e341863c8b971a0c330450b8d46142a2e2c6a30ccd170e31086788b83188432545bb8cae19da2dcc6570bc116de33a86548b6b19d42ec45898d3a16222ccc69d0bb9142e342850a8037166400d45958b2a006a2c8c591003516362c6801a8b13162400d45858b0a006a2d5c05b18990cee03c833a84ab14ac12a433d80f20cf2250c5590941078603b81e083b701dc0ed41dd80ee07721f8c55b07e112962ac84a487e7156c1f943f58ab60fd21f7c55b07dd0c1e0308306824f017c093412d80be04b2097c05f025d021e03980868257017c095412980be04a2228c52908a1128e2ac84a2894f1564253449f8ab2127a0aec07502b90fde2ad83f686130184184430580c20c122c3c14f18c111661638e7c880300a45e8434180522f12185c21315c508a60a28190844f10fc01c42238d0617e20efc0c10445075614881f683873bcc2f8415780da055a0cbc0610615055e0ab81d5031f17d42e741638c421912022c06b017a07ac022807c82c300a45df40a3842213b204cc05b0385025e2dd809680d3156c289851d18cd00a601481a1183a00a601480a30ab61564615807502c600d40348341199501a663d8029181a01a40ba8c3e80d332ac0148c0d1856156c03a80a302c603845fc813500d2088c2d3869b0b8216d41028071019e015c04b811d068a0d441d8841519a5024665385a6805300a4034c0c11df100a603481a1005201a42ac8345042619ca034c16100d200a40498095068a028c02b855b0132172c63d8cd3198e105461f83c3076230245d380d70c4617042e2869b0cea169c2f4806317ce01042298090813300a41a2855b0ab20d3c60040698052156c2ac818f18260d4c04c85c2805300a40d08c1d005301a4114806d00ae156c2ac82270802025c2db85b90d3a1a2c31f85e708b200a46668cc718f6304c7468ccb17ce180422982b9012339bc661402988b201a4114806d00ae089c20080970b6a1a6c2d38091014633346638c7f18f6325c014809f032e39bc6618041193e019a0cbc0770ab2114c56c832b032e077c0f184550abb13bc1c14459845201b402b82270802025c2dc868b0bce116463d87671825116628982270a360bac23684010452024403680570ab6156463d8c97182601dc22d8b5d15b22d840cb84bb03be078c22a42b5865a0e0a113c227045305cc61f4227831e0584636806d00ae025c63d85b90d16179c1b080570ab22f9c22984f909c5)))) (q (q (ReplayFast.packedGroup 6 0x38aa35cc06117ca1ade23f8ed08cef026c18680ad0705113e0e58e52882f0184227846f0cee105c712467780c238841908e2288df0c5c18c8e29082e389a227c57d061a02b404d844f062e0c6423785fd0706393a2fec581015602a402f84171bc2370c30f8257054a38f2237ce0b082e3822227c061089e381c20b8e02889f113c2fe80611be604f4190857b0b0202ac054806108de0a9433b80bd04e21b7a33bc2710dc5113e10285fd018215ec2c080ab0152018422786b71bbe04f419086768d6f081430f862b0d721aec5dd8e5d1d4917f6030805f1b7e370419084171b79113e10280c1089e17f42c080ab0152018435b8ddf027a19de5da867708dd1ade030805f1b5517f610280c10b0202ac054806100be11bc15282570c3e2ed40a28dbe88df38cc20b8e36889f15ec2be834d06e21e4c150878e801f0bbc030805f001e11bc6a98d1b084216042bd8d230276113c03080ab0152350413882a488df11bc6ac83491a5a1084699819900be347c05580a900aa16042be857b1a4e34f40ba80c7040a3514152825703820e7c78a86b90d761adc2788ea888df017c18a8d1d084216042bd8d250276113c05580a904e20a946a1444f8dc61b7c05ec6a1177501ee227856e801f0bbc007846e802f0b846a4400f9a12026c18680ad0706105c0348061001e005c6ad8e851a0e0c44682400f9a12026c18680ad07060184015801d001e34c41888f031a5d003e684809b061a02b41c18f1d001d011e2cc85fc802f026c789400f80c213e400780171a92116c6a7401780c20c440238d3a801f018427c800f1a720c4469d400f80f601ac030805f00aa081405e80471a9234646908d4f076e04ec0ba83570982003c00b82fe808f01ec05e806100be0c440238d1b1a4604ec0ba85d503d634aa684c09b061a02b41c184ef082e01a4030805f00aa00ac6a98bcf1a3e34cc69381751d0a342403580bb1e42353415b84f91a7a39446af820506ae314c2df8c3b0b861354246833d0666355a790c09b061a3c4e0568383005600747814e858136007466180851abb12c42b74d5b80c22f3c5e18311178101a605680a900c2017c0344d558a661dce5c78e9c8edb00ac00e852905c911be18680ad013601846ae8d55062a356c20e857d07050bbe79182ef0ee60c34056809b07be3c4c6998f1d1a9a0c3c16d8d590eda0e1c742846f1ca21dba789c2ef0ee60f7c791830d005600741708313062e0c34056809b1c8a38047898f21070d3c8e1778773061a02b404d80611e3a0f7c6a98e43063a0b6c725876d08fe0e1a77fc68f0c0a3a72701c0611c0a3bfc7014df19be60c846f846cd88061b32790c45b08f21dba78fc4fb07053c761868f1b8056007417046358a161a32007c6351e223a1c78a800f02393c6628f8515079d06e60cc8205007e02fc09c861f00c609642d385a9049e3b7c2cc81b91ce6026278bc05f1b8604e46f04f139c8a3a14724429d853a38d2787cd6502ea358277cc30d1df1367609c8d9c9b3f018402f8dab026a367a786c52d0ae13bae0cc8eea9e1700ac00e84af05c53c1e15d83329e0b02a401386149e0711fc1724f01815602a415882a49dfb18141264e73884a1112726ce730aa9113e22782e28e6b181c5f140918032001c0484411896615ba177cefd05de1cd420880611aba0c5c726473589121cd277ec06100be122420883d11df91a6e116869a9dff018418a83211a613bf639a83d50ec90bbe14182ee9df731446334e5180c2357c22d8d529beb3394112464f81520184725845b1c7a193c72842ef815a026c030805f091211ec24283871df635646e18e091c9637d46f08e2702721cd410286ad0daa0bbc3154efb8d9e0f8439a4e938a6a12fc7494411815a02a4030805f082610442a08393079d3be6056809b07013bde7528ef585563bce2f886aa9ddb18141274e85815a026c7424eeb840a18ca2cbc59701313a8e0bc8ea29dd30adc18882f69dcf0664772c20d0131025617c8095013119d61b986750c913b8e73f83069dc30dac1834edd8872129a76ac2c106750fa61f486149da701640be8c14859f0d9c24c82cf06793b46015801d188e0b8a767c05f02a13b2e3478e6508893b26213842d16513b1e2a485249d1316047444ec585b63b06213844496d715b40b58b6b02d13af62a483c88af3109c2bc8490969f12e421684908cff01e403b8b4e8beb17d433f4eaf884e111c628cc510cc93ab60398077096607f274cc07900ea0fca742c4f9070d3a0e72d85729cfb06bc5eb4e7b896e15ca739c68f0c0a2f8a70ec3e301ea3aba6f2c5cb0c1105b6039807502d9363e0f481e51b1d361e347860517ad340e6c381e71bc91a2629f868899ff177430e4ce984be33a42a84cf5884e111a675c53319d533ce74c86a699e333a412f4ceb84be154c674c5a30d31338e03c807507260fd266ac29302d5332e29982331995334e2b6816a999b01cc03a816a9997093c301860d04bd06960d281a70a49331e03782031829330e0428299010532fe1a782bb05fe18c419a458580b606642c24ba9857e2ea265dc3530576116c17f42fd88b60bf265cc109068532d603883510b7902f605e80c51a0532ce0cc81b2996314d42b946a18d421a32225c44b1957399c2a845b380be16ca64fc4270891326e6008492992f13d464ac59f0d29) (q (ReplayFast.packedGroup 6 0x363e76c8ca09b0b08b43438c1c9abf0bc41ed85530d2a176422e4d5d884a14bc7344d5b845a14f42854d57885a131c57c4d4f87263af269dc1af17c32f8472b4d3987be395a698c54506020f22697c52f0aa134ae0d78d25845a09325a3c3d7168d348e21684c7092134861ac84549a3b0d6c1b384fe9a370d6c19e4d19858e0d8c19e46578cae1aaa5f0c22d17c134265f1824f045a26ea683c54508d9341614881fe9a07003c39f473b801e1cea676c0b1024d0d0e019803503c202cc1a14c2f815e02c46174cd1806a00940824cc78a4e15ec2b74c4b9896154a661c5390ae532ce2a283c8838f10b429781c698e32eec74d869e98632f8c7558bba985f078401b83428c9f14bc3278b4e985b2fec3b6c76d0d4d2bae1ef8aea8a2b147c28a83c8984f12fc7544c2584be308e08583d0981f19b4604c67d09e52fee29a84bf0ae12bd625d84c715e92dce25d84c716e50e5e1cb852485d3149c1744bdf8afa107a350c6a10aa52be6178845c87d30fa457c4af79cb601ea579c4bb1d511e4e77f8e568edf177435485728edb1a445dd47658c32394a36fcbb10d9f31142b946cd842213a233ac0c30ce91b2629c8eb68bab02ec2ea468582ee1a1233bc5350ced1af66c78d02845302fc114463b8a6218ea1bac03f19650bf61ab82fc818f031c1ba458b8216162a199c347066519860658cc28a2701b42ac855b00e230bc7468c2d00de30946118bfb1862146c28986608d7712ac61340ed830603b235bc2951d591ac622d80908d5b01b40378c088cc3116c236875283df06bc0f7465d8d221542327cc010aa519263d680648b2f0adc17d40878196021a273c3670422127427340918122165a31dc3d7071a0efa31ac53b0a6214dc5cb45fd87d22bdc25c8afc87d312fc25d8af280fb00ec03e40ed81da0fa221ec43d007117de15f869c89cb15fc27f433385720cca05cc4651dc101f605c807d00c50fb607683ed0c29138e1318bcc88df039c32e439d853215f46ae434189c602cc27242ed897e15cc35385f90c020974283845e856316642f242a38c920dca0efc52f084a3b2c2a841c78c6a154200bc45b1dc9003e007801700be071c18c83131e3a36ea0e3c05f061a347c1888f1b1a3102ae0ba80c5098101a60e885f7198d00a61ce8524801f003c0788ecf0156005c0348317063200a4704800f026a193c7278421002e0c5c18c85fd08dd00a6055800f00d204d400b80f100be0544327866100521b343654029801e01a409a801701e2017c0a886ad06260c6402a82ed005238046ee8bdf017e05d41584029802e0bb4178800f00d204d4078805f02a21ab41868319062618ec014805506820a8c6c28dd10172375c0ef82050b4e3b7c2de8119038d0a8e01e82a28cc30c3400b831906263c6c723464f87f20eec2d986ca81570c34056809b0702003c0348135002e0c5c1898319061a39143678e0900560074172827f04e211cc327876e80d3005c3308311062a01a478e8d4a80d3003c3308017026e0edc078830d00c2017c0a886cb07a201a4367840301561db41a08f0501e2059c35e40ab86220c3405680ab1a5e0f7c36f86b10daa116c3b28d4e8d6302b404d84750705198600780f100be19840a886c88cc3003c0998d2686831adc056809b003a0e041c18cc318990b562dc81b6855f05f41dd811c8153086c157401780c202a46ea800f0152005c030805f1b5603440788d9f1b9e077c2d3803d061a3c6c6ed82d51b9a1ac42c240a9802e018402f80a90cc205d46de83211b7d0ac60ef820518e10a8e0ba80bf0d7502a605580a900c2017c33081751b6a0d0415882a2868319840ba805f00c205dc6e08c0f002e003c09f834101e20c3477c8e7102a21e4c0b786bc8cc3005c007813f017e00f466886610bad334600b800f027e2f9605f8190802f01840078d53061a00ac00e80610756005a3c9c565015a026c74283828ecb13e427546bb8272334403146b583320702359c1cd1ca519de25f845c80f712fc658400f801e0fe42d9805f0cee1ad435d83550eca34f46ac8d1f1a66032410283bb0d663b4c6968edb0332070412b8d4500f61e4c20c47658d760fe42d983b30ec91aee03083f90b66017c6a98be51a351ad61fc85b300c2017c35d86b5064236f45f2c3b50ecb106c3b246b580c2380c1fc805f1c96388c6df834b040a37c420d8ddf0d6a18aa35dc3f90b66017c18c83171c12370c7138f170d751e4e05580a90b020a9235dc35500aa05f41dd86b30d73030410285bd0982169c00280628cef3be400783f90cee105e2be841c85df159c20e41b98b02107203dc3f90b66017c68f83bb0ec9003e00782ef082e1084177800f037201ec18c831300be3c846ee8dbb1c022f7c30f82571e0238ba27dc19f0c6501ee1868313063218ec20b84fb00f518ee3b68cdc89f700a418680ad01363c7a03dc31906260c5c014830d0056007467b807b1c8906e6177800f082e06e4210429d841233b20dcc00f00be018427d8dbf1bbe04e405f81b91c860104031805f00c236fc6ef8175027202fc70280ab015216b42da81950552388c30f8257053906e602f806109f636fc0078ddf1c0a0dbc16983231be618ec73286050372388a35bc0ad01363c2c1c144fb801e0c7c17786770d721adc014806100be376c6dc8dff19ae187c27d82571e02) (ReplayFast.packedGroup 6 0x6640e24b8f8a662e3c6924f958a0e09327c9c0cb06b60e0a192c3250889336e18f832119b53e460cc8f8f840a02627c6c34906e5335e18c82df19ad356e2128d5a95ef109457b440b881610727c5c18908393e2629482de9f0f14cc79e465f8a52197a7c2c2df1781217e07a885e9f070f8c40d42678a8e099a7c0c4ad1eff10e42504c9b885a12e464d4f7d9e12394a7bdc1af08793de60608c429e1b3c3401c4f7787260b32480c909120201ec4824f758182080c0cd803f03ca088402381b299cb33946214de38ab615ba5a8cec507be36ea41cc4391bc5136626c8be887b32d441ec88388d630d5c3584f7386ba0c2264ac6171ca518fe0cf83570c7d13de64a84f69a2b34540a281391b65345668a813b1a793dc606b811c9edf035c0aa4f6d834a076a672cce504413dae15d834f05f13da604e80b10705375e1ad8dd69b0301bc0368d808387066c0f281c29ecf00dc01a824705893d9614c84ad198d3d762bd84209e63039c7984f2b86c60b1c0cb463380220be4009c013003218ca757c4ab1eb9098602c805b04c10cce27983331d5d3bb625881d487233bbc2c683911e55037e06f812a9b8303d4776443d9b82140421e4dc19b8215426fac0c11bea019a7b1c5230a320f32494cecb1251194e1ff815519f2194a68ec4bf054117d627985f50889136e68e84db093d2bde2228af70cb53d8619c83ee9ebf12dc272459b80f6166c6334e4f8bba393a774c2910afe0aca607cc0f0921192e29c864a99e714e46798ea4926b015c49a42f786aa3ba20eec34f05760bda0d3c1dd03b6069c24f46cd893a1b32041c0cb06b6020c012833a9ebb10cc2504f539ea618927adc0c100cd3d6674f8be29eaf06fc22f4f5586ae066431f4f538c323d46117828a9e9f054c5d84c95992a1542099c13305593d36117850a88d700fc2c2846a8b1316240334f4b84660972727cf091c9d3d1e0998f469bc712a46f14f498af61072751c1731d4518f6036863c8c7f116c31f80169e8f05d47954f45863a010403245e98bd216b4031800701313d0e0288e8f02013d0614a856e9e7f01441704f3d98221542575cadb08062baa79dc07f03fd3ce6027805102cd13a605780b109d101d603a807907e93c3656f8f0c9e6f0a4c0b74f3587f21072206c3ef07ea10340c180b49e6701440824e0b872a0b425a9c5491c1518d631a8b529e5b0f5c1ef8a7e9c1b100c0844de783ca0aaa6f1c4d9094136360f2869e872f15141cb41eb8ace05ba0f4c0791e59079e0f38e0d1b2207a46f341e783ce07940f58d8c83cf36240f38de28f031e040b04ee582b63b92763c3931d8d3cc60bf81289e5f05fc07381269e5b0b0401c4dad87be28d26d0c3f9017936766d68da11b3a3442795c0d1023936b609a8d1f027e36b209ac133026a349a794c57f03ee0acc793c20f03c133860198ce102c10b36166833a8c0f181c12644ed842613b2792c369060d3c4e78989549e4714e461f4f219bf638646a28dd90c3e36da700c39b02b63c8470083f49e430fbc1f8833d02b639fa78fc0d70155192e692864b187d3c760ac83f099e314b46788ea69dff3bfc6d34f1b8a8e2b7c2924f17946207345604f13973a073453d4f0d8a920e5a785c4a509ba076a782c0f900713c0e11f824100712b7e1218ade9e030fbc30a4adf848a00e235cc05b0d711fee56f87fa94b329645bf4c1f8246307c1e88395060d29661ef8aee93fb27f47298a589dff36dc09a8d449dfb05641fa40e58bf21a9a071c0e301ca149277ccd8717753bd62568ef3853207da772c39b07e12d4e2978b529db312b42ac8e8895bf0f5c1f187ec953b0f5c1f1881e900f201c1f083d915bd1fee54e83d90ff53b5e2968ed09da712ec1504ed1874e32aa767c3df07c61ea2401c3df07c6200a765c3d707c61eaa75ec3df07ae243256dc3df07ae2b6a411cc7702a1201e40383d5104524a649483d90f692d7e1e78b5f07913ade296853314390a9604f809d05493abe21384909d5b28542a74e838976325c7534af989722be2604ce651811375610d8dd4993f3bcc2b94bdf87f22f7a281c2db15a90f4e19f83d2887b140c223443b8a8a149421d843c8d4314b43504c5198a2327a034c20300d136162998d849ccf153c7338cf48cf73a0c33d4e03812e16dc1ff4b7d84363bd25b9cb731c062df2755c22d01ea093a714c1af1c513a160a981689ce300cc7134e519d4a3a7c692476f8ede393e21384929c8f08b40d78eae9c6f086c72a8e219c420aaa714c22d1df512d625a856e9c4f05a40b58e25809a0412710c59f0c51382e1ca85249c1312ec6614e07843613d2701c4b916e9203607a880c8ae312ec29c85708edb1db47864e0186ca0cf26e8c4bb1ba137fe25b83f91e1937c6011803705c1378610d859c95db2bb4413480187be0f8c4004c9b99361542576c3e115d90bb629c82ec9bbf08b4299825c8d8b003c3624a158a5a14cc2978a149bbb003c3984ced885a12e42494ca18a6614c44e343d39d1a328467683d29bb7086c1554dd785820cf26eacef50ae5374610d8c971775373e25f84f29b9b079427a4dc3835e14b45dd8dc19cd21a3c2838efc8a07140c6284dbd824e0f4a6ddce670a9d36e602882e29b6b0ab47798ea49b57396c7524d9f898e348c76b8cb089cb12c4272459d8b3a1542655ccab1d81))) (q (ReplayFast.packedGroup 6 0x30d449a845300820aba063c03501de0d341ab8d77018e35ca077cc871a02022c02d80e71ac601b43428f15001202cc01a80ef1ae60bf47d640ef8786065c1828453061a30d2045c0090166027c0738d6301d603a43428035004e00b4045817b1af635bc3b58d7d1a0235a40778d73024b0bf435840ef97b62f641e18e81032d00266b282651ae6055c6be803500120d641a68d7b1aee031e1e1869c8013039c6b1817301de055c6be802d004e02e400480b5016e35a402d806d0d0a00cc60a85bb018e13ec74684d681df09946b981251aea00240738d6300da03a4342803508a63cac18380ef061a2ea41958d791af635c46bb82c71a01031e0738d6302e601b4342802d004e02e400480b5016e35a402d85bf0b8209946b981251aea055c6be80e9006a0b2c22984bf1e560c1c077830d065635ec0638d76859735a40738d6300da1a1401680270172002405a80b705c635ba132c1571afa00b401380b9001202d405b8d6901ce358c342845b06ae0f1a092c0b91ade099409282a684cb09946b981571afa0d4c198802d004e02e400480b5016e35bc6b480e71ac603ac3428035032e114c18584151af509960ab8d7d1ad2116c1fb4157805a009c05c8009016a35bc6b480e701d603a401a8bdb17b20cf424c8d750596055c167852509360a9c6b58257024a16ac2f28c3b04c9055e05c81571add0b2e5ec8bdb017203a40758d6f067a12646ba845305960fdc6b944998932055c292433d801235bc07580e9006a2f6c5ec84ed08a60b2c6b983f7067a35d21fbc02d004e02e400480b5016e35a40738d630d0a0d3c1e3cc7f09c618ca185c06d02f60b8e60c862e84cb123421c833515d60aec6b9415784ca0a9a004cd69076a00246b5819f068a35bc02d80e71ac601b4075810b0d0a033c05c830b1ae60da41b1836b1af60fdc6ba8d7d02f62ffc2478c150b7e0f1c2d381570cf23b6c0b185ab05c609dc24089a319962d92185c30b1aee35a41da80091ad60d1402d80e71ac601b434280cf17ce35f41b68d7b02f6190a5f3c19f068a039c6b18685002e116c2f684fb0c7205ec78d8d7b05760d946ba430b876a00246b58345014235bc6b480e71ac61a14016835d06160d7c6b98d7d1af6116c0bd84fa876b34040608d6c801335bc1da826300110ed61a28d6900b6039c6b1806d0d0a305478a85bf1db63c440b183b51afa32e41b1835b1ae635dc22d8be71e370d147d982f89973039c6b1806d0d0a0d146b4805b0b7e058c1da803303c20f1e6ba834500da1a1402d85bf02c63c54143848d0d760b8e1a2803500420cd415c8d7105c60c347e043b5868a00cc1b583671ae635d415d8cb8859f2f6c5ec82cf1af60d541a88d731aea2bac1da83c6859f02e45ed8bd91e3635cc1a48d77059e0d3c6ba42cf89d60df41678525078a104a78dc3c315d5127624e81e09d1b12340f08d6a99733efc19a4c7f82e63592342cd690c8f08146b643b586ce126465c437382ee3592163c05700c20d2c32480b917b62f6478a85bd050e191c7a283730262322403c82c706c6145c70183b1032e0ed4096846300420e6c78d43b580ae192405c8f151c060a1c1da8f451ac204c409443738c9235d41a38372830b02fc0a28064817302e46bb86491aca35bc0c281810312358463f8d7b1d1a1a146bc4e8d827635e2745c5c106e519260618d00855f2ea46b84171861e2b9205ccd011ad2016c0b88d6f030a06040c48e8b1aca35846b18c7f1af602fc03682af0c9235cc05c8e8d1d0e18841d885f71ada35c4102804119253a366b78e8b1aca02fc2d68c431acd02e61ac83511afa02e46ba46499ade06046b1806d031235ec0c28d611d1635a40b8835507761ae46b642af861a0cb41958d711ae6010432482ae81730b1c05c47ad8f5a3262745c185191106960d281e09cef32246804c87818234025bcc3b51af12bae1b5819694b30614097447589e20324100820f1ad235ac6b3829d1d163ec21c3cd7d0166027c1a6835706b20d4c6bb8d731af635d418183011af211d421c8839190e100c1c3447586023a342018e7708ea29642668aeb16f11bd637a806699cb04c409c81271ac1199e10181e50cce33927e0cd651a0235e40a28c989f7f12340f04fbd802a02627ddc349068e0d346b98d751afa11947954fb984c635ba34ec32b0d393ebe102834900ba03241b683671af635d40388d6502ee3c547888fb31f5e07727dbc3b71af13ed606180669f670c546bc4fb183ca08927d7c3b31af113ee03784fa9f5b116c1ab8f11073e0be45f3c019002d18fe064820d062e1ac2271cd0105fb0c646bc40099aca05c40b981771ac635ec6b78d6918ee0f0c2718d6b1ae63cbc6808d7906320ec409880091afa084c15340098c7e0bf40048be69f57116c15b835705fd39166198f5086530ca405c4d59853201fc0b74aed95da353418b8e4495db0c3c1898d58900320045764fa989623e627d3ce571419366609e8143028a366210ec0bf04390f1e1e385249f4b03143354107809a041a32fc04f0cbd3e8e10d8c949d37395c74d8e5283fb01cc03b85650ace07f233fc4ad0cfd3b7603c80771db92d765ae84a29f43096c7a84f9f806e00d412342e989620ba26ddcdbb1d813e762ad8a549f3701dc03c86a29f330a540fb4c9f993e0ab27a9cf5305593e5e2b18420838b) (q (ReplayFast.packedGroup 6 0x646b980b700c6002419580051ae239bc2fb8453076217a47438620803f000c12b8d69012600446b08017016e3404644884e803300446b083570027004c6be40039ad200446808c890022358468080190552000c2d685b51aca05d410e4003802e02dc68080630062000c00f403180223c3a00fcd6d0022358400b80b70142340402b85bd1e2a324c35c85a7073e001c1d88c9901320c341788453061235ca004cd010082005c05b8d01001202e408e80628033005c3458d6e802335e46b68d69040a340400b80b7003e0c846bb80191aca00c42da81450021007e6808d6d1ad202342eb8019803e00646b983c31af635e46808017016e35940a28177032a0aa46b78263054900666b68d69040a007c1d8808b0b4e329c76f84e3018e024404c801905f5031e06680168117340400b8d790632031c6b3401f801202e47dc812e802f007c6bb80171ad235b46438d011af20c8404682a2803f007c092808b1ae6039c2298f7301de047c1b98d7a823f0f0c78740e781ce35d46be808b1ae60d7405c8061024a35bc6418d6b091e35a400b8d6d040a0a742f685c30aba1352077c08b1ae60d7400b80611ada35a41028c87017203bc27d811e81df35b46b48205190e039c6ba80711a02005c0458d7306ba03bc22980311af10496045832b1ae5039e6b7808b1ae60d740308d011ada35a405c8c831ad60cac62c8453024e0a746b88edf0082169c7ad831f1af1005e0458d7301ce35dc00b81251afa0d4c6ba815786563162073c0e71af635bc0458d7300c20d341a38d7d1aea01e43b541258172022c6b98061002e35f41a98d751de20d146b78c83070e0cac22c401781ce35ec6b7808b1ae6018400b876a81cf35bc0458d7300c202e41a5835906a235dc6be8d7504263bc2048c45b01cd022e0458d770122039e00f8d7c812334046b68d69040a321c092408b85d635b46b482051a02321c05c863f01ce0c5c1a48d7d0122114c0ab8d6b00ee084405a805f1ac2022c0cb80710d5e35d424384e6832f015c2de8f15126a17ac2d3839f000e326408a81c082af35a46808d6d040a0d2464383170122114c31f8d7d05d6039c6b7821302ae022c6b08ba300f235d415d84ed011a1234320833482af35a40cf806f0692340418b8d6d040a321c02b8009017216f478a85eb0b4e0e7c1d88c99038204c408a81291ac1049e15a88391bad048618b8fb4823b33946b2411b8b7216ba075c1c5007e1bd2074c2071e29039e6b98d691f5e35f431f8d00818f00fc05b8066811b0814643800901720a1c1cf8c9901d604c46448257024d00c618c831f1ae639bc6b8402f8866114200fcd691ada359464384f90172016c1028d011ace06646bc8145176a310c12b85a71dbe026406384531ade20d43338d7b1ad6007c2738d74805b0afc194401f82ee32d200bc009005e007c01880791aea0d3c6b9846506563b8a009cd6d1aca34046b480c70172187c12b82a71add004622985e8801300d40468d73002e358c004834506aa0d3c0098d7a801300246b08685019e047407380111afa03a46b28d6d1a0204e40554013823635d2008c08d1ae635a422d80131af6039c016811d00123584342808b0021039e08e8d69011a35cc07380c71afa116c6b7820f1ada35ac23a829d1aee17b431c8cbb1f5635d47368d7081cf039c00b8d63002635ec1f58d75023a35a40468d7308b632fc6b7848f041e35aa08ec08d1ae600247db8d6082370fac19d402d804e00b405c80b70c9202d41af8d76802735a40098d6c81d300cc03780711ad612746ba40139a02321c0048d6102fa02346b983bb0d0a00cc008845b1afa004c03780711ad635d4108849c802700246b0868502fa02346b983bb019e322426040118022004c17f401781d235bc12b8017024103a66b68d6900123584680861f1ac9005e07383b5011a35cc1ab8d6908b600246b0817900da01643428c150b7e3b6c31c80e9002e340400c800705fe045464940e9811a35cc1ab80091ac205e4342806d1ad2116c317408d9ad200246b0808b0d0a023408d84531ade04740748257024302e4153411d841e35b46b58c8709f502366808009191204840468093068a046c22980091ac21a14067803519320c3418283b102ae0472090c0930012358406785a71d7e04741d881211f7635da090c035068a033c04980091ac2169c75f811d07620cac182411f9ade320c6b5411b806a046c183811f0012358404580350236065c0048d0119121924183830d0762358406787ad0239046e0048d610d0a033c1a2836906c60d746bd8d751aee05f40388649023639dc260411b801235841b48b791af503a60048d610d0a033c074834506d20d8c1ae8d7b1aea35dc0be80710c922de409040e99a0235b4643803501d20c1c229830500121a14644811b02af3a1c2f48d6881d335a468080e91d0e16b42e38edb061a1a146b680eb9eb6001c0e040e981d203aa08fc32b1aed046e0048d61019e0ec4644811e81d700246b080cf1cee046a074c0091e1d022e0ba8d648013002404580e79afa031e1098d6e811735b46b48c87018e35ec1ac8d010116016c0738d6300da1a1478a8f11182a3b6c05c80e91ae6116c00b862f0032001c12b82ff19260ec4098812c81d3022c0738d6300da1a1400480b301d603a401a8bdb17b203bc186862c81df) (ReplayFast.packedGroup 6 0x14bc25c8d2f0ba6357423a86950386167c06484f28ba714bc64d437d86fa13fa28ac51f0a2a34641f745ad96e62dda2b0c06d0ca913f656782db1651106672b8e5d19850fde75a8c0119d9020e0418e78878f31642a283cc86130fdc1e342ef8bca18c40ee42b98cae01ea0d4c18306ca397c01a8c3682af076422081a882070c24156403b8076055c14c88b0808739b424f403b80760ea402140bb9d7e3d1a021c2b90176010c119803b0206055c1d8829505de269412786030c0a396c306825b0c4a394c5d886ad16da14e439a85731d4a3c8c1558359041604ec78f42ef8572010c2b38299052a049c29985510d1a107472d83f91d662182093c53304661692081c10300760a6414187a509120f8444e41038ace3cd40938291053e02ec01d83b105320a5415c8ea50a7236d477b86a5018a18640818233176233cc751813b0ba613b2081cea50d4a18146da828302060bbc0a0862085df343c0a28e9d0f710ae60938157053221a20f8cd0f027a366a0c8c13b1a15057e1568bad1775049e138815716360a5414c8157007602ec139812708320bbc1fc8eb30d5617c415681410f41049e02182950532055c01d82730ace3cd409389a507c61e62093c5f51169041e1ef896281770a4414c81571115020e7928f1880fb13845f440658a2e0b341e7404382ae0a6443d403b8ace10842b0827102ae0a64093815f00760a4414f8dca8077159c20e85610076010c0328131076201f40418d7f09da3a1c2d68d911ef23622041c561008600ec032807d02a204c40ab83b105320a54148808303e2041c5fe80cf135a015c0368db71c76383c6f58e2f09da0ae40cd803f09f901f61488123029e0a7c6d3406582620a6414880f1007a054409183c3053e376405f807d0bae0a1c0328d971c6a2ff41898e2e80fb05cc5f240438086158409883b10522175c77784ed1a3e048c14f8d44808715840988d2702e606440628d3c8077158409883b103c601f40b980bb0baa175c021803b1dde13b4688814f1a3d01f6098807d1a4d188631087b88ac30bbc14c829102ae22dc2b0829f07f21a8413988b48ac3055c14c82950f4237640818da7027e351220cc85f0f45055e2b38561053238345e8840317920e4c1e6841907a215140ab4561852a263c51f86330a9218bc14c8545164e22f445c886b1a3a188c45d856107522f8a319cb270c6618e414a898e8c730e4c31c83f107f228fc759822f0d421a9430283a9049d18e60a9863907f218cc5938299052a217443e8eb3188a3d4231cc29917a218d61c983cc8c6718bc14c88aa8c5f0a6431785410c3f0e4c70684030c3d18be14c88a087970e4c1e5462d98223a9a311c5390d42154c1fc868f021218647a7462181ea1e6a1e5c3cb07dd187e5e883cc8ac314e41c9856b0ac2159c2b686031cb6183475285731e460fe425b810b07de13fc7b183d10656188a2fbcbb1188a3a921e5c39302122f441e545f59eb23aca2f7c2030c8917ae299852d13ed02ee0b980ba89b712a426d45ab806616aa2f4c2931e7517961a78f0682e30d240b845c78ab23d921b3c3670d990bde1d982f689f7153427d45c38ab23e7226cc4a909b116f60358d8082ff05fc76645b589623ca22d8c4a91e1516be2988d5e8b5700847004135826e04d22aec55b1d8d13ee296863486770cec40340bb81760642276c1791ee1139e0c08c82823b0474271caed06320c541888d4a823b0474271831f06363542271ce410642352208ec11d1c85064e15f819289bb17e412e4147822a051a26bc3350511127614c82e8893312dc3b6448f84661a2213ac12904ea04ba23acc970aa1116e0788e84888f12fc29a833c882b044c0878592882314a420844139e96182c729440f884a117208ec11d1c95075625981d4881b0eb40ef440b835e3bea1fbc3f71726131c5cc43f7897612fc5c843c7972e2e7c25c8b9c808b17942d88044876b05dc3504337881a0cdc05a839f881e3c721c3c3e310490dce25d8c091d810d36252849f068b0844275433d8cf613ca077c4bf01dd0cee1ef83e307ae1ffa19ac06f0bdd0ca67cf82c8861709bc47d43099d420972017c4ab005d0c16119868685ff06bc73286051f2a111a17ec4230a0239ec25042fb9b0e3a9a172c57f00250b8e0078d0305421d02167c05119a20b92165c2c90609008e011803302010b1e0288ad8857705ac0268168855f102420d835d07a10a962498cff05110a8e21b80b6843b15f410e429d894a0d9c76a4265880e3c7210ec55918c107166928e9f1985070626e8ae2832f0a547818254832b072c144418f853205a20a3c555028e168434b41278ace102a092ce2109e9047e1b7841a823b2bb418e8d5281df10942fa40e9841213ea073c15307ea0cc46cf40cd852a090407c8254818f14ac7a040b9897213ca05bc4b308a1024e25b8eae8123031422a408d9ca62ec40e9818f02a9022e119811507ba33c2031cbb102a630ac350404f884e3612018c22d1b821a3c72c401f8312104a00cc2931835005e06280e880270a4c1594011810a009468d4009809e07a2002c34109d60d9c25240039ad2191c0018017019a00246ba8d65003235cc0088d611a0235a400285a71d7e3b7c195845918b20ec42298fbd0c4100260088d6106a6004a002cd651ad200446b08d010272005c066801f0006))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4c50386a10c5a0f4475446e381d2299236ac2fb11b91b3614c84108d97038c08046c583960752357c5811cd51a762598e888c8f2f2468c86468d2712cc0ff4435852e3132041c43501050bee75386990be21a3c30c82fb1b1a0aaa345c3d71f051a161f183d7103919ee0108ec285770aec7618cd4873f0e4c1cf41a7834e128a04dc09b02dd19e61f183df0f75199e1ef8ac8870f0f5c1c3465786ba0b2a32ac5ff044919260c480b48847108c21046478806353a320c69317ad18fe5568c6515650e561ca843a8c6b12dc150462f9d3a2652281c27915a90f1e201863484f3225413c8aca821304241c983c717b909e613c8503022618ba31cc331179118be51c827f101208cc13b8989006203d45708ae7049e383430181531f41140e13c89b313ba09fc296850304ee255a27bc339093d09e64eb827915ae28cc31c8ae9150218bc400827b130e13dc30286191a56394c48781cb09623bca27bc68f09ed18be1198e570d9210643168ceb0c5e1a3c1ac81770116043430c8653051518e613c863915ad18f620e8403150d18e62be8da1083918be1198e570d9210643168ceb0d1e1a641ac86190be2394c14582ab040618ba1e8c17706b2133c0c68e02878f3cbc1e383d085a70f8c16945038a060b4c3e24631839a1dba317c0c50c79004e2c0801284f309e456a462383960bf213cca3304f22b344eb8ac915ae08cc311852d075216944c046238a5a3a9c350868f0d1a0fe430c860d1762394c0a983f107160c142128427130234ec3058dde8c23100c0dc427995aa09e444a40e9846614b420c8e57191e1a3c34686990d9205dc30c860d0be20d64729825d0556031407442799592184413c8611053e0f8c16f87fd01fa0ea41d38da48c23184456b8113159518465198ad315ae3a9c5798c270d1e1a3434c86190c1a17c42968a7d13ae17ae72985d585563d2c10d860a8b6712ec727427984f209ec4004279837209e4201833a8a3b1a94632450387c61f12089c113017913de2a88bbb0a662772270c4df09c202d2206c40d17d1139e30a8cd488eb086c23a402380460952007c00f0a390e6e007839a8733003c1cc4337801e0cda25ec00f09cd065e00781968547003c151443b801e10ea0e0c00f038100260078008886f003c21b41e9801e07a224cc00f1e05112e0078ade8857003c64140b5801e02d2211c00f1cc500e60078038881b116423643dd978a0fca1ddcf69083d0e161d1830485cf072c25042e3845e32ac1d685a4844f19f470341478a062bc2082c00f07323d8401c40eb801e089a049c1cb012502b6256856e8137003c07f8f04801f18c40074061885a2be202fc3a31ce500ae2c08420804f0adc7aa401d87ba051a007c00f04fe0184015809b1bba121c311800f03720fe405e80ad001e06e402f8027003a04140758d9d0ba902b600781b908062c6a04dcd0300560dbc00780ad0136121c23e878f0f0e0e140dc83f91d261e52030c277001d00ae6ee806105c60cbc015801d05cd0b8e2418ddc85a703d4758411387f206e2087c4ad094103ae1f183d70d95035e25c8e0681533b7c2d38f5a80ab085c2fa400f801e02b404d862f0c72044c06b873901520e0c02a40d78e5e003c317863902261034244847d0daa1e1c02a836f021e1da42988e5907ba13dc34a8217043e167c27980d700c2017c0758d530776347a075c06100be0b4c7028dbf1be6045407542d380be1ac41dd8db082271cf423e8784815311ec23e873e80ab003c31780a900aa044c17182d308fa1d02171c47d0e650b4e030805f0b663c641fc849882271da4087c5b307f2035e05e8788815311cc241873880ab153405482e30152018419782d308fa14c42a886950b3e1a3c732862f081a003c030805f0daa1d4c3bc844b07ba111427a84f3085610a406480551aa634cc68f834902263baa02ac06100be015401f8fb50b12169c0878ca70c2236fa054c63f0a62154434c85f10c5e103403084b70c820cbc169847d0daa0f7405485eb096e1cbc2a8868f0c323994317800f00be015423e87530ef21bec225877f088a12b42118507085610a425087271eaa072c1478d331b6212f406b803f0b1119062a68639081a003c03086c509161cec21c874108da151c38e808b0e1118fe298862f1bba018419782d3195611f43bc46398c5e003c23c84870e7118be317875d0c6312246ee462f8c621d5c317800f0a5e15443468e5b00f61d02317c4830c5e1d32054c72f00be086c68a80a88c6318bc007848708fe1cda317c62f0c6118ce6f38e528c63003c39884870ead18be27784430a9a114c2458d2f0d1e3994212844505a61a542cf8061065e0dbc6e787628c4702b404d8384881b09c420645f58a5e17d2206c00f081a1cc22fac4b908e9112e2258778881b1c342fa827b08fa120c380874d0a66154434786051d3a10343a8462189663df22fac2830eb917561fc86a10dc512f605f80c1189512962be80c78962031a24cc0610932341a108c49f094a08447b6414d831a312c060814c86e312f41b884f286c70d8c7bb845887cf01ac0388d8286cb0f9c1b282cc8a3b15241e78f190a3a148c2ea45eb9c9613c471145e58a6217aa2ebc06f00d601c46c545d596a63c321cdc55b0a4a0e661cd8399007101f6219807d0699124e2a8868f0cda11d40f284928387) (q (ReplayFast.packedGroup 6 0xb741d684c8809f0e340a5847d090601a43df804f105501a621680688297121c023847d1cae1a3c3028eab061a265c00e899280d336143de401d822a395c346860d091e1a5c2d086950b3e1764299842d09960bd406b85d3097217d405c845f043e016c0de806903a2062c2f9801d02960a1c01e8fb4808f32842a7868f1cca070c02389c31d8a272c23989c3138e32842a786950bb22734030847f13a1011e2a6804700c60a12023cca10a9e1a3c0e186950b3e1764732834714fe2a64762842d152e0884124847f153602e425c804708ba0c5c69643479942153c0e1868d0ca21a542ec83470fea1fa41c68259885a071c178846104b218ea1a3cca10a9e1a340e18651022a0e3431d8a8d1942153c347842d05e20c1451041c3938a11f41868ca10a9e1a542cf85d90d1e19b424381c315322a6c21684b9169e17d405c845d068e07740648e748387121c6508483151a153c347842d0b122a440e1838d060a289a0e1c54f0d1a183424781c284431fb437a8974808f10b426585d3097217d405c819b092603241108047036916ae177845c8b1310b43fc87f3071a162221ac52b086912d625a89408b130c140e144c9822a00740a4818b031a24d217ac42d09920bd422e44cb885a132c7ab43bf8a9e1a5c2d0868d0ca2045400e83bf0292063415b8588886320ac5a4848f14c5020e218808284f3153413c437d8afa0df220ac0350b550f9e03683e68723016420a40d981b20e4214ec29d0941162602b85888b6b05ec3294291852216d219bc393066d0f6634283d88a0b083435842a38d6e0a8a030c53b00c112d63198a6487a71e1441742d785ae10a422243d18a9a0a120cbc9a912ba1dfc4d34109932e25643bf899a81bf0f8c1ef87e880c709ec13b806280eb151429083d10931018e031847308f209a423e80df0a8a1534180807510020e7c333407586020b7c2a68503052a14ac229807504aa03fc07c832316362c5c27882db0c7e279203ac30105be151429185210482094403a8197073e04244f18b2707f21b221cfcbc91a320e7a0cbc545052a0f4c0b78081032e0c0c70540df80c611cc134847d052a1534281854d06760b7c14f850504aa037c6db84b51c5d141614f8241025613c425a8db689e30a7c71742b18562026225ac2db0355018e239806286031e24454407580ea1d12175c2c51e7d018e23c8062835727945818115101d018e13d826905d6114c03182771d6e1d342a7868f0cda1d8c34c85f10d1a396c3978301142e1c644e887d111c627d44de8a1d0f16399c21d8eb303560aac31682dd05b208ec1fd8177043208542c943018a9e1a343068301002e29cc0748abc802f153c34c85f10d1a32ac21d82dd05b208cc11a8237145a1ca42c68419191e0aac26683b5002d10ee2138cab0746142a180c84516ae123c53c406385d63adc2a8868f0c3215142a684b50eba13c4397843b07260e7c180850316a2285c5cd806314e513c61f183a7107a32ac41744b59d6e1544347861912762ddc4ff86b314b910ee5b189fb14ae1c2449942eb84d20baa1edc3df07ae2b821e8c30308d90c8e2ad8ce3072610ea175c27b05d611f4229854d0a0612d413b85e507a2153c34c85f115e60c8c1e88af30bca153c34c85f10d1e193430c8e650c7e0b6c22286e30a0a0ebc07884f1052e0954291806307b513c62f285d4896b0f4413b870c87b728ac6ed88f287a30f6c1f288250fb21f243d5881b103e08cc0e684bb084e0a92175c27b096a151423e854d0a06114c1ef827707621c4c3868ea70d1e1a6473285f105d60f4476283238f2a2382175c70d1d4e1a642f886950b9e1a3c30c863f0f320b6c3718e0d073e054c1758bb1064613c451546e3954603a452a463f9d4e1a3472d852d0c7e2bcc371470d8e1a1e3c50c87d505b61e2a3c7c5330a9e1a3c34c87990be2253c6ed8ac08e2715543478e650f1e38340a987970e2621bc762886c8e2718645d8871311021e667328ec48f2f39943868ec511891e3e434887b0f1e03a45798aa28f1f14cc3868b51118912d613d827711420a5c23e854d1002140c2958583096a1e3c4fc85330a9e1a3c73287971d8a2d623cbce9b14b50b9618182e48f2b376c4e744b58ab612d23c7c92d16b2073452844f1855613c420c45d58aa21a642f8868d0c1a32ac447878f0baa22023c7cddb1d951e2e76085cb0d2a0f8c2aa4789914e3b4c45645d58a661e242ea8e9a8f131c24426848f0f2d038679b80e119a91e1e11686888f0b20b470488328eff12ec20c477d8dea20423bccb8317022e2c3b5c4c708310e7e201839e8ed30d6470147638f1630143be475d90e2230c42986b311051d5e1eb88ae8ea30e4c2018d308e9b0f5c1f188208e832f5c69289ba8e7314bc39c473f87c61f2a39ec3e310751cee3598a608e1b1c345064019895e14a400c46f99e2e24221cfc39f07263b946de42e58a4609045af409d813e027415382e48def1be437b8454804708fc01147398a6214cc4f94737923e1c2452147338c3217c43194731932a234c384896a8e5f2e0c50489430e12299a393c99511a61acc4b5471d8a5a15ca274c4e9054d1c56301860d1d211c4e44680e910fd1c365c3894714d21c260e68e9a8e0303d468446fb9cae1a642f8841906b2323c155817701211bd6299822d1c390f464e587cd0e2a) (ReplayFast.packedGroup 6 0x5a00dc55b0949005e00b89e9002e219c00d83d100c6005c756868d1cb627ac4f3807b13dd006e23f801700360f44023812b00c604cc33786911d6a279a099c8db13ca26d44f081cd0c721252095c52b073a0a7c0b0406981ea3932023c9e3002f011c00b88a6808f01a40318017008e14cc2a7868d1cb62ce4598807b167901a629980170a9e1a3c30289951d3a011c00d868d1cb618644068b151c1a0e7c0a98545176229d4539807b14d5011e23f801b002e14cc2a7868f0c32011c0348063025605240998a651762054c7068b5a8267018c099414996de04ce299854f0d3217c434786191cca24845988a450c66319a095c06900c6005c55a847f0a66153c3478e65155a10947398385145501a60238533002e153c34c85f10d1e18643028995045a0934034812b0c6604b675587e082573aac3d94069932a3aac3fb4047803600ec2588533002e153c34786191efa291200bc3d100c6005c452876b1159005e00b85330036011c2a7868f0d2a1864336859f00d20f44031812b025a1dfc0998149179238341988153169e2ec45384149926e035c5b041338e7624f2096c017008e01a41e88063025604b43b580e914d904b653c870912a504ae14b85330a9e1a642f8868d1cb61a3c30c84b31efa04ac3bf8a4a8257078c53c8ea508321dac64782ab099a133c0bb87530f060242034c533008e153c3478619002e006c0348063025604b409983f715e61be2096c9050d6628b2095c5330a9e1a3c336854d0256033424184b3052e1a4c7cc808103960a8c62a8bc9154a33b4550412b8b060a5c200841080d3011c00b801b00d211cc299854f0d1e19b4302812d17920cc40958b4f02672bcc55d40698a66153c347860500d104b64bb8eab0fdd01a6034897882571fe44be82d3145901a675587f0808f11fc00bc12b00d214cc00b854f0d1e1864023806302e21de4359877f14d1011e299854f0d1e18140cb814d1d561dfc4174017825601a4299801b0762109c0238e57009e399c6dd868f0d2a19b42ec859f180a04cc03183a3060a04b400b877f01ae29c200bc533002e29e2096c8f1025a23d2099ce570d1e14cc6dd804f084e1cc43bf83a3060a25ba034c06900c605240994171927e1dac4a340698a66006c1d8854f0d1e1a3434c86051cb617c40a48069029a3a9420c84cd099e323c15583b5018a0ffc2db874b0e9e025a0a6c9a91d5620ca0a4c5330a9e1a3c7328ec5090e09e2095c3d100c604ac099cb2f0ed62ca2095c01b0256018c02785331b76399c5a884271cae1a5401d81e3076204cc25884871c9e2b5c26384fc826704cc59b877f166504ce72b86950b3e1764299876b168204b602584b90ba602e422e819b036605c2095c04f0a662d444c084870211013e72b868d0a66013a034c7f31d5625ea023c04700c6006c29983b100d22d4453e4069861a121c21385330a9e1a542ec8a91151a12e42d5864e809f08b421d40478a6625cc3f580f51d62288a019c1331e4500763d786b30fb9006e00e801b13d1007600d8b070036204c00d801d00c61ce42a7868d0c1a123c522401d803627a400d85550d1e26543028eab1025006e023801d07a2018c019801b08fe013a00dc03307a2018c39c854f0d2a1764347866d003a006c259847f025604b44fa806913e504b64f3842d0b5e01842638a1c825727644ed806999da01560e58f98806715543478e650036007413c8ec513c9007600d80471cae1a542cf80690256018c019801d00aa077458440559cae1a3432886950bb21cdc1c6853304b1007672b86950b3e007456980d7159d007648887a9121a00744894033825601540318069003604b472b868f0d2a176414a861909663df40198a3b022a20540308810825b395c14a868f0c3212cc7be8a328257015423980691cae1a3c3028109045a3a743be83a5038d01a623f805587a2018c72b868d0ca214cc00d827916a22ca40d58b0305e218ea019c24903c612cc7cc81cb00aa04ac0968033015e078202acdaf1b6636c468f8199040a0dd406085db0bbe3b7c2ff80990ba60892027c7390a9e1a542cf89eb11b6035c4f3401b8036121c0238063009e0c3424187390a9e1a542cf85d90d1e0924034838d0e1e27ac76489e513ce01542e980b90d0e36ec16c82dd05ea068c33a83ad0f8e1a642f886970b423a541c8814880d31ce42a786950b3e176434781c313e1006e02789df009e1f1c2418487008e013c186847d071a14c42aa86970b421a542cf85d90d1e19b44f28e67084e36ec60282d905ba1a1c4ac89eb0e16279c125819d04620bd405c814d1d16006a027c04f1016011c027806900c6121c186848303a1077658280d7123107461248e570d2a167c2ec868f0a662c0c0e1c66d1cce109c6dd82dd16122c1406b85d309722d3c0cd845d03ba06ce0d985b90c6d01a60278e570d1e1814755898a809f011c027806300d2121c1c684831022092472b868f0a6610b40e38305046e08d43ee8e570d2a167c347866d0a66399c6dd8c0505b20b740a587e301ae1e9a0a5c1e303661b1c5df4069890e013c1868483008e395c346860d00c601a43a98431071a395c3478533084e36ec16e8687075a08dc11a83be80d314cc0238e5700c61a542ec868f0cda132c00e87630ef214cc08a8e570d1a19441c683bd0c760d5434b85a11b76))) (q (ReplayFast.packedGroup 6 0x9ec0118503053e0b7c0e3846308ca119c0228011040636947178d3f1c62050c01240458a060a7c16f81c702c23b74022804d095a2fa42068517067208da026c2df0a060a7c17882e500ea38bc69f80530642021c71640458a560954292856d06c62fa2011c1d104f609f413b8022804b20fc42184bb108d008e129825108a614ac0118025053e140c0b081c708c6119423386cb0a4a01340ed82031bd238c46fc8e15008a364a0edc29f0a0600940e3801106c6127c2538565095a076c04f80b30706108217ac83f108620c4423837305b620c209fc13f1b4d074613b827d04f60dfc40082df0a060a7c0c341a798b2069c01b81d0804b00946dc41ab888206aa0e3c30105ea071a180ce2b1a7e0c6471742f5863e0c446a042f185be140c14f82e5067638ba172c2db11450b461988578835703ac0d5807702010b2e0ba8eb88593100c08241bb907e1f9441888470c621ed20dacb27163e131c59041b38b5a2dcc0d98b7a81b3148c06c4007836a001c0dd41ab868203ac24d8497014a06aa0e8c43f03a1096629c857309ba1a9a11bc403079508d60088309172e330c50942219c5e080e16d8b2c83f70cec0c341e18a320b920eec0111155061e0c38d44834f0c1c7708c590166069a0e8c4a90b62127a0e3cd45062638d20e1cb8d09762e120d9c4bf16e100160ed8004835710fc0808e7f09d506961f1882883432e546338b8a832f07d40ff84ad0349047e08f81a0830f38f418e8e2e80c7061c0318313063a38ca0c3ce2d1a7e0c5c715417f8ab210e41cb83950071053676a834c808b011477340639a820c3c6a1403b80c600ea0a4c4ad1a09046e08d8374800b001425040a181420d32080c4a1094601e4075403595b62d541ea8afa804b00d4012810082671a041c1412f88ce0b2473f82ca823f084c27440638bfa018a084c35f083903f60cc80451f1d036629082d080c72bd457f40618166283a027c2db071a0c9201dc3e915f900762a48123078d005e2ad84108023005c00889e8802f004400b803b003a27842018bc90a2a106c20e8dd70aca114201dc01110ce007400b8011138a00ec23f89df13d6236c1eb821b1d0627ba01dc9e10ab614a41ce85e50aa21a542ec89df13d6120c23989d700c2279a00ec04f003a00444f2401d8022005c00e89ef17761a3c34a866d13c204cc01d840317920e4c20e83311a3215942be8d23196616cc508401d802225644ef853105c626d200bc9e30023004400e8533002e15443478619114e03f414b8a451e9e05a2008c01d132a00442218a8f148a14cc2a8868f0c0a349434c85f10c3218cc0a44011803a229c06c8017023e04bc008806281b3005c098801d025e04244ca8b8f0a66154434c85f10d1e186425a85330aa21a3c30c868d0c1a08b42d28b8f009209847bd81ad0dfa23cc5d88e531e96167412f8ea30406074c30585f3084a03647a641498a66154434c85f10d1e18645c7822d0b4a012472985ef055504be097801d114d04be00e80170a6615443478605025e063c30c815317622912097c0f101fa18ba08fc01d1641042600e8a8e802303f414b816f02d205440bf8bc90806004420d401d823e04242be801d0a6610741fc84030aa21a3472d8ea51635047e299811f0aa21a642f8868d1cb61a3c30c801d0212005c09881491636330c7528e090556057c26784cd0eaa1d6409741499c1a3d3c5238e09149504be062814880e712c403b807303f5047e084801d150e2f2468c8403072632cc1988533025e1544347866d15222d3c08f8aba825f15f431e411f8d1a396c34a859f097615c41fc811f09e5042600b827b021214cc2a8868f0c0a04ac4c74109802e09ec097847f16461dfc593406381fa0a5c4118168809f09ec00b401d802e09ec00e402187be0f5c4c1401d804200741eb898a804314cc2a8868f0c0a3a741d4801d803a013c180401d803a008423f810880430074010847f00c605343bf892702e314cc6f0414d92461c2452340638a66154434786051d3a08b430c84b305323df423983a5038e290a027c47f003b005c027801d00c60f5c4ce40638a663b4200ec5330aa21a3c30280631d3a2d1c078801d0ead013e0a6885b009e228a0a6c14d132205340978171188e04220b8c53316a226020a6c5330aa21a3c3028e9d01e2013c29985510d1e18640a6818f1e9e29020a6ca410e122472097cb1d009e263a023c11904bd008644380171512007407880fd0a66154434786051d3a25ca00ec15118ee05a40b38567083a10840c38661004204ba00bc017003a011c1f187ce808f007402385330fee154434c85f10d1a396c36b86d91082330c752835905563e1c0628207029305dc75c401d803a011c3e3401d808e052429980170aa21a3c34686191cb600740a686b30fad053676787b71986131c23887b0803b005c0a480470a66154434786191cca0e9c760801c82970f7c40240638a661544347860500c63a720a4c533002e15443468e5b008e052423f848307be201463288088293005c0a483df04f1052602385330aa21a3472d80170292121c1e985330aa21a3c3368249084e30146558e6900960b641d08687046e08d40a541498a66005c2a8868d1cb6011c0a486790f86330c63284c70f8211dc3df4149802e14cc2a8868f0c0a04ae1d48e9c80c70eac655404787c6) (q (ReplayFast.packedGroup 6 0xe3c0064085804a09f413b81dc80eb004455f89d300ea12ec29c86ce80a7004411a8b7d129101162398022804b008c13b827d04f611cc0178483053e00940298b9310861e445618a1b173e1e3453b85350466231c14b808512a21a4c0228c5503961aec14484b70bce1aac6584085810a062c0c6809b03961af462a86a2813708cc1448c950c36179c10a85f90d56123c2b987691d4902161568c9f0c4a12dc30c844f1d5d014e0128277053e008c2418473091a09ec50a85510d1e1a6430c85f100a62bfc4228a79158a28741f28f871ca608cc155818d19d619ac09c8d2880a7008c2398a150aa21a3c30c8025090600bc7cd82a1096e3abc35d81cb0582014c14b8c551be2026a029c8831ca621c2012c27d004a2d0c13b827d004a008c2418473005e09ec549829f086612ac026848d00a60a5c050869318aa020417086bb069a0b0c04240a1814223dc4a487b511ca08cc29a807b05720bb40df86a50d4e062c0de86190bf2097c086808c8143086c71b82ab1bee34dc70b862901860c5c2cf85051c0d014e549829f086612ac0268053052a1a4c62a86bb069a02c41b683dd1169014e42a821b1c6e34dc70b831711350096011848308e600bc21984ab04f6009402980a1052e03643498c5501020b8435d834d05860db41f78b1a81b328542a886990be2376c2a8868d0c1a1a3c30c88f90f6e239c2478233051624ac0a9893d1c1a24da050c053004a008c2398a150aa21a642f8868f0c3210cc2558483005e061c14a8693008a31540e586bb069a02c41b683dd13f9014e012802308e628542a886990be21a3472d868f0c32120c0178053052e376c06d80a101260a82050c07b11e2394c46f4053886612ac029829501421a4a029ca150aa21a642f8868d1cb6376c03d8850804b009413b8a94804b09dc0118473142a15443468e5b0d1e1864241802f04f614ac01280d9052e095406f85230a3208fc120805301b71a4c62a86350d75014e21984ab0ab22404108800903ce072c03d8052814331540508bf8804b09dc0118473005e120c13d80511e8603e46f8802480a728a472989cc804b3e6c21984ab03d200e435d834d05860db41f78a86804709dc13e805301b60044184802317322e4c50d8b9f14ee10b429a8cb10d4a18641828bb10716039c5b4402384ee09f406d8011053e014c184834100460c34124802503c637b40d0811b158d0686029827701b6004413e8309053e0d0401180251bda078c18682490342046e70d8dfd1a8e087c01f811b00cd068613e827704922afc55c8ab10a6a1dbc70d8f751a8d00960088309004a018c0d081c303a225245c881cd14262e4429c876e83a329bc47b81c7897e01ec1c48e0683432ae455889d3120e28bc25f807b0b3608cc35286a90c32167c6e68288830f0aac10d885681b7014c13e81a101b62cd45a184ad052a2cfc03d86a50c3229247be89ec81b70684256829500a6285406d85510d1e18645258f7d13dd036e0298a150342061c68e827700a6068414a84ad142a061c3a98551017a0a8434786990986131430c85f1151a057c15580c502ee01140e58a431efa0a34144871701b6190a0c3c27b04ee061c54885510d1e1a6430c85f1095a0a540f1827b0542134426981c71efa0aac15687190e361f440c6818b08a9071e15084d3017a078c13d87e3137a1cac39483e30df5061e41b8a6d1422061c55b41a184fa014c13b81a116862cd459f81c38a6a01ec25f86a50d52167c73284f50386109473981c7043623dc1c288e4838f274c1c28a2e838725147038ab08343014c13b827b142a070c2a8868f0d1a1a6473286190be2071c0e881a112a629e45628633143907460e8842503be0e8c28581db0556086c473830511f1076e518823313a907465598ddb128d071e55d894b1bb62e520e1ca150aa21a3472d868f038601ec595842503be0e8c523830513d5070e59985510d3217c454682ab04361ec446f88f1030f0f8c074417f81b222b20b6c8a5097e22a2097c27d163103fe164854a81b328542a8868d1cb6021e452807b115102161b683ef163101d60088abf13a6241c3598a2e80c700444aa8a7b173e2b1c50f8f131f4500960088025171225145058b8d15622df4661405388fa008e13e80230915013662c8673093d01162568f9880470b7c13b827d008a0134281829f00460a5c12a816d03c6114c12480630022014a031c5210a320a5c13d84ad03fe3e64040807f093201d420680631ed2138203ac49900ea0c0c1b380d880c7148428c81e1023a1194206404d804609dc022804d0022078c229827d04920a7c2818053840634fc6f48df91c2a0dd40cc82050561013613e85030cfe12b421c855901f203fc12882970a5607fc7cc807f03b205fc097811d1f263da4270849e808b09dc022801104f609f414f8503009a0dbc17a83e104410116022843900460a5c13e827704aa1464026805309be0d742364053852e014c042816e80a71964029404d8a060a7c0268203030e38b41908d3e809b0a7c1ef8186808b011401180f901fe094413b827d0a0615640e8852b053e01340e384670cad013614f8323038e156421c85450a4a11941ae83c1083a15941668be8808b09440e8827704fa09ec295829f0a0607ec14f80630ab210e42a285250782106a012c1c31711008e0e8827704fa) (ReplayFast.packedGroup 6 0x367471f87df097e1f9a026c04d00520084043854d01ba0a6423f8583002d021e2a680dd005200bc7cd85590966001c2948101090605242398df11d1e04ba014c04d000e008401480dd08e600442ad80190a6615443478605131e34945918b21163e17d407585d28053008401780dd08fe11cc2418e8f1be212ac2198005016601f40f4802902a63ce2026c021161d00a629985510d1e18645d88a3e80430374294847f012612cc01080111d1217a40dc802b0a360d7c15a80b68043024c259852901ba026c23f8533000e15342ac802f0866036c2a8868d0c1a03a42418473029a01347478021048e00a41168409184900860838021010e102461140e9812603742ac84b30a523a2477a81d701b600bc7cd80070a9a031e24184731d1e0a141238559028e03ec07f82ea8127031c049801102262c6a063c4ab086600bc049847f090603a2049c09b08fe024c00881b9080609fc54e80c70e99024e06e847f0a6615443478605024214cc2a8868d1cb61a3c30c800708e603e408a8093133503e64d7809312d5026e23f852901f212cc04d80111d12047c0b0409b813603e425980dd053211fc0178433053a072c241812d08e60534058879301e2063c7478614813703e406e847f053212cc294809b00223bd40e5812d03ae00bc00b81fd01b614cc2a7868f0c0a001c2a68e9d01e211cc0a3c55b053235640c7816f066e056c097c0810a963d9c01c412d896614cc2a7868d1cb61a3c30c8007025a11cc7be8114825b3a6c4b540f9800e11fc299854f01f2037400882930d1e051c09786190c0a3a74078816902a63d44008868f0c0a09fc0968ed31495051e30c87270c32181474e80f102d2054c5d88a46825f2654769899a81f311fc07c8b170a66153c3468e5b163601ec2398b1281f3037423f85330a9e1a3c30280f902433a74078811b895600bc219848308e637c4002809f016601f423481eb02ce0fac20e40938542024c729411592de01ec4b440f9800e11fc4cb800708e603e2086c4b3086e020468241018bd20a6419b81d703ed03e64cd8c27132503ae0f2891a81d337c4239807481cf082432240dd88e611fc0bf40db83b23bd206cc07f010201562708054819b033449340d787c6052a066ca95166e035c59e40c79da60e1a014c54b0051030e2be8de281430f7c1f18808813716046f14091886e0e6a045c4390819021e299823319d1001e1348006810b080c0a34075800a02cc0a64029858a00a2031c1c109410156080807701d613dc01c405387ae0f7c56e40458a9a0e1c3fd89290e9a071c1ec402586da0d3200dc4bf1c0d00363468e5b010e22b2003c00708fe003413b829f000e09f402280250962006c02988b4804b011413e8b4304fa01144f68007001a09f4022802500aa08cc097841707f2100c67981151615015613e80451491014e0b08434804b0094022800d000e09ec13e852b0fca1ed437087d30dba08cc29c8053052e087441f81bb0d66073426784cd0c36186464a85f90c4a086412f82cb0559014e13d827d0f460116003800d0afa09dc0088559018e001c0068277002212a42ac8435004a11e40228873110a22fc42b88c11a5e357434787330d310116003800d04ee00442548559086a219c13b827d04f6001c0068025002212a42ac843508f221e450a879f008a022c5d8805300aa34bc212868f054202f4182835901ba16d202ac0e907ca121c281405382a622bc70688b2804b0034003827d04ee0094029801b154d014e006800700aa1564254843500a5015613b827d004a2ac448389d3145e08cc5638007157e109c0e682a5098e11e455c4053804a09dc13e8890804b003400382770022156425484351126001c006827700221564254843510c609dc003800d04f600442ac84a9086a00943ce804501162ec40a988891c1a222a022c52d16cd009621a8874801b001c0068fa90396078c13e827709de09ec0128b7f14be28043b88aa9104e1dd429c8e530466325430d85e70c3217e435586251e96097c7528cc3055a0834088835901210096003800d1f52072c13b827b004a01145308829140614cc0318e9a808b09dc13d8007001a3ea40e5802503c613bc296804500a6015439f80639ca608cc30d86190bf2189412f813b0559015629680230f95014e13d83e30fb501163508ea91d4e0d6434786990c3217c415682ab018a081c11285fb008a3a6c14687110ac101164dc87210e461bea012caab144a2724296802396ce394a006c27d164a09f4003827b001a121c400400d84ee003450a85530d1e1a6430c85f1163a2a240128b7514c224f40118a02804b09dc50a85530d1e2a2434c85f1055a0aac06280070c3213bc3508ea906b205dc10386f7147e278c58f80238c663572006c479000f09f413b8023004a00440038b9914362e7c53b84730612330c3528619118e1acc14b862112a1001e011848304ee09f4012801100460114184800714f62e740318a1f172e08cc21684b300aa0a92003c277053e008c13e80250022011418483411bda021414b844304f6092400681e3019a001c2ed85990d26386c6fe8d471dbe16a404082050d6a00fc151853905c20cf415f81211c710036008807500a614d403d82b90d4a1aa435586190b3e17c41558217043e086c48a894d11ee1ed4472842d1b3e0c145d8818b06e2)))) (q (q (ReplayFast.packedGroup 6 0x17e2968c64805300a448d805f0d1e228414c8a3f004202b202fcb2517762c9a014c0291235013e01086a480532c3c06d8b2301ba2c8423d8b1f085a09cc4f18007164e06cc0278acb09062c7402f80df0b9617642ee859f1ce619dc0148491066602e427a834905de058c06483fd00e9037e29c86a918c9013e23d80dd036609cc0038b2113c6263c5938b1f0a7208b4216804f09022c7402f83f917ba0b6c168404f89022c740278b0081bb09cc240847b000e228406e804d895a0a640ff81f90102013206ec3f900bf2c7459189e3131e2c9c58f8539045a10945fd86a51cca017c34340db9236228424e855b161d035e10d869a817f02fc75c40cd86be1922063c0350dd102de29c825d01ca3a9205ac15f18e23dec15080bd0b3a03140bb820b097e3482059c2ff044d02c610286b4815f002400840ad800e263a051c507032a0bf204fc1af045e314204ecd9d1b32027409a81411a2502766cc81911a19026e77f81f1028604dc68b409386c213aa048c19f04120cd2043c29903fd00662408b24801f12b419c8019001d020e121815680e739cc33185e1075d018e2b684a080c3151c031404d83b2003a012c55901590086302861900190066012849e8013001c004400f9dca0082006cbe308b63d42004c009164e0034004827f17761a3c30289e3101a3a72006c98f0013003c13f800d00320114009829303720fe40c480bd054e266c1078213009a018423e800880c30fe405e84150806389c2f2838702a6153c347868d0c3218347a889c10fce1e1c527404d895a303476c4019808a0064009402b8b0e11bc0b44019801a018400c8189054e027c1c1802a801f044c007404380fa013430a401980c2160462783bb026500362438043008a110c16f800d003209e423c807309ca04741b580a31dd901ce04e838100c23ba2021c019001a0114009827f013a018400982931dda0a4425e8e7080330114149800d00e600642438479142a011413f854d08860b7c400854f0d2a176413c809d00863ba4030838109ca138c25b840f166d010e04e8ee900c20a841c08f5e80331564258857f00260e7428784db0bd2010c7c580b4801b003400c899b124e021c72380828033003400c8c470126278c048898e812726546e189388033003400c800f054211e40da401984fe044c23c8a1500310036243800c801f003c4cd400d88f22854022827f0032024c565804504fe153423c8a150032024c400844305be12a42bf809d034e026c0068b0e8137143c67384db0702138a049c6350125006600c80a11839024e14984a90ab23134287801309420df45e6807c812314cc3b983ad1955021e7bd894e81073dec473407f845e10ea03ac7490e8e16fa029c1cb00a500d6022803480c711f40454045800e22b4022885b114e14b41718878808b216c7bd884b095a22b45dd868d1cb614b443c822f186201141d2850a80a712dc7c040458c4631c2021c4a9015e083c031403b85b61ff201ac005114500a629e84ca80433a64082401993360bfc4934017979a334a007cf7b124d00361498de2800b11cc241854d000a021c40085550d1a396c23f8b23163e01ec593400996362c4c6168b16800b120c23f8005001e13ec2a8868d1cb6002456d805318ca0f6a004c00d003211fc00780050012005c58b8b13184e2c6a00bc2990966095c20a801703fa00846f8827103fe020403f8c5507323bf41f78129080a02d40fb820f1e41008614c84b300e90066010847f001e13ec2a8868d1cb61a542cf85d9000a001c00c8029019a01ec01a402996122d0459c8ad31aae2cca00cc0531e5a00ec7038ebc801f008423f8005001a00240228647008612cc14c800f1006035c0fb80191625003e01480b71be2003a021c6470076010c09182af183e0fe43b68b1a808b002423f80050089003e14c84b30a52048c66682af175207fc040800e80eb02dc21b808103fd01163238b1716362bcc58a40439006037c06b80a11ba23b3a017c10908410016006847f010e00bc003800509063a3c7998042800b001c006802f010e10cc23f84ab090637c474780051e66027c0598469070607ac21040439d1e0a6421984ab02de05a40408c5505c21aec1a682c301620db47804035923e290c4c982fb1519003601a847f09f600342a84035914211fc004803500ea12cc0178433008a0534204841b06c2010a022c5490c3d00d60108045010602442418034812322842578021000e14a444f829b0185020e0228009114201d6323889e80770f7c01d40358a9a13ec0418f2d006a3af41ed8053097611d2022c8a1090610cc01784ab0042021c23f8e8f1be2001403a80af02ba38340228082810f09c4004408389f6153c34a859f110e22a4456816d1c0e212a026c67b009901f614982ba809b038427340298246020a010c26d001100660e585d28013002400c847f13d627bc76989e8803300244f1800913c212ac2ac80dd0a521abc0178f9b000e153400c8ef501b6075c063401981ba11fc01784831be23a3c25584730866046c0028051016607a403e400980422c3c241802901ba013420a80110532005c0fe8021021a02dc29985510d1e186429484b30ab600640038df11a0a0024123808101220e641fa83ef02a60594591808704661b1414740878a9a36b423981d50682152c79383c504fe) (q (ReplayFast.packedGroup 6 0x1045e0804b175d02c62948527065a122a00fc56304260624211801e815714a40c94041808200fc62d40a787522fc2029cf97003100f601e847b00a500f601e8ace80c708b41278605008f1894156860f0c4a1a947488689008e0aac7528cc3041a03141fd8140809f0ee4055403d809e018c573803d00a6156c5778cc705322272031c04f1472013c48b8007131208bc20580ea809f018c0278053000e12140748ad3159a0a04058897080c7013c031800712c5018e0278063007a029c23f8ad300f61a94003861911963df414c8858814f2b3405f84250a6a2b4c03d86a5060a0e8c57b404f80a6121402780b3045a018c29a8ad3097e01ec01b86a50d4e181430c866d0bf234945f1869f04c2097412f804901a6066c0df817901f602342e6842d169e029c15e83048167018c4858877017e2b4c25f8453146a0a6401e80530a4e15ec01280df198d013e02780bf15a5013e0318053009e236418580b101d5013e25f84ef08a600f40298527009e02cc14c80250ade037e1a08c128167041c432404f80a615ec44b80530af6159c0278a348163109425f8cb10572049422386a70d52031405886010bda19dc2e08f8c80c7018c05f8ad301d606bc2cd4063800e02fc56984bf00c614d402989571baa09bc4b84063816603a4566800700a638a403140bf890a014a059c05301be02fa031c28112e100f601e8007130100f6029803d09022b3201ec053017e0394059891700c62a0c02982ff15de19f401e8e548167018c53e8053017e0394059890a809f013c03d40b3816612fc029847b159d0396072810784e6014a072c56d00a6157c1748ad3095a275c56b8ad1084e041a05fc48515a5018e140805395aa014c00380e9159a02bc00e868f1cca018c4ca806d1d81018e56a805301d22b5c56680af15a20074296868d087608bc519405395aa039413c826d15aa03940ab8279003a1a642f88ad3000e014c031898912e202f46ed83f9119601344c2406395ae2b540728acd04f200743478f7b00a618643028161017e057463882a1001a10e40e584b700c5058613c8299003a1a3c30c8605001a28ca029cad502ae001c5698161113a216443b8d1d18e20a84029889882c32b540728acd000e21247bd885882af03942818157112905760038acd15aa1bc44658917122202fc47d852d0169055e56a80e502ae00743468e5b0d1e001c254890b05322b5c5668a330c321814732800d00da028c2224157803a1a3c0038acd05fe26020a6c07b025d052e2c081610d99052629c80210a3903b616a80ec81cf3a6c31980e71e95048e0be8122825f330c7528359045a17c42f185a305560ab46928e91018a05dc09740b18a6a12fc21285cb0bb2319c058845e828f18cc69240a184e23cc4133401d977600742a88531161900762a8852f177600740a38b74803b2eec00e8555177609c40d2401d963615545dd801d0ea202820a3c5510a5e15545dd873d003a2c6a05fc8eb000e28dc5668a391b86258a017c02f017d02d601780b4828700bc37d4141805e3ae209bc02f1c0504d60178592826700bc235412f805e3baa055c02f015504b601786b8825300bc2c24123805e1302090c02f0b21025e0178096823f00bc62940f9805e3c52076c02f0b29029e017858c814b00bc0e4408f805e1152038c02f0c55007e1b6801e80df3dfc59a406d85b62602035c00516310156003898c807b0dbc7ae40378a721b7a017c007006e00bc5dd87070aaa1cb41d480a4806f1a3c00386190e061ab438f402f806e00bc3754037805e1b9401b806d00de0a342f386ab00f61d4c23d875e806f00bc37384850ebd00be3af802f0031003e256815b01f2056401b8055001d00be053808f00da01c4037811f0b8e0a64090849d198e01ac0f980ed1b8e05946d18dd3005e384c186803d1a6903b62e3857b025a171c0908d190532331c0f9806d00de10547a483eb080e100c13a8da91b8a01bc0368dc9076e1d0a035c5c700d616f42eb81290bae15ec096406b8af61074035807102460f9c14c85c70242365429380ed041e31b42a1819682470a64091816a825b0cfc6c741238b8e048c094c3eb1e91048e61783430c2904862898ce102423c9c0b041218a262edc038806f180632742c581a91945047e0538007023d00be2bd8f5d005e196208fc2830e06047c07a80a50e3d047e035806f0d861afc36086ad0c3a088c0f781ed0da611fc36d40a785021d7a052cc330d5901de03b8079014a029c5ae411b9bca39ca08acbe31d3a235a086c43908ca145c24f401783fe005c0fa4109800a04241eb8b071dae2c0a084c3d71619009614c802481c3038403d41079c1208b429c86a50c0a1a1c1d28e9c820b171422e41018a6630fa05cc53b017103fe1ae8c2081f705e47b740d9895a036207cc4390355011e29f804681d703a456640a9807e02a405840e9890203960028ad48123031404840e1884a12fc35286a70d523994300859f1ce619dc18784f281bf14f425f8dd481bb10e417340db8a521a72064cb6b02d6032c20f40b985e610bc22e403d807a06141938228815b0f0c22c4029845a1c5474e401980520064003898f1ef6001458e4075839a02e200cc0ad003201d458e40b989760a2415285e70a021aac6324075964a00a40d780750c12172c633847b163d01d651f8e7d0051) (ReplayFast.packedGroup 6 0x2eea01fc00300ca2c6402b8015002212a42ac852d113e00641ce8435007e23fc37988ef119e02d423c892e807f015444f80651632015c00a80110ab212a400c843500ce256c1198977091a13bc23c89a11a5e00fc6ae40679ef62c6202acb1900ae00540088065113e00642ac84a9086a15f44db8967009634aa00acb19002a019c6e1805480cf019423f8b10802b001c44f8015053228f44c68b19003a1a3c30c8605001a227a00ac05711fe2c640af801d0d3217c415580c50de61a3472d8eb302ee019427782a1040e0054266808e802b2c6400e86990be21a3472d86950bb21a3c30c82570a5a0194277805700ce01e447f86f311de057c15582a11d6605dc10380c506b201ac08f833519f200540d1808b82aa0a2a03ccb19003a227c032807908fe01c425485590032370c21a898c80f3019c58c801d0d3217c43468e5b0d2a176434786190c0a095c296806509de015c5518a551262057c15582a11d6605dc10a821906b2001c035899503ca2f5a038c68f0c0a01942778057153e001c529899f00df2f5c117803e80cf000c44f806500ce170c1ce801880cf019c02a406b85120a34283823b047205542e88c5d0b76029404b84d500ba1182033c89f0532019c58c4065962e019458a8b1900ca2c6c2968057002200743468e5b18c9019e00e80210d1d019658b8057150e2c64033806b1ef62c6c2468065035a01bc37988ef17761a642f8868d1cb61a3c30c8f5118e2057c75982ab054205ec10580c506b20cd2037cb19163601ac5dd868f0c32181444f8299001a28f2035cb1916362eec3478619000e227c0358299095a01bc4ad8f7d12cd01be58d806b095a001c58c8d1d134210e42a3810d1cc101ae02b800712ee2c645dd86990be2376c4674067963601ac003899f00ae2a7c2468b1914a6009e0138c7080cb2c64035843d1621015e44f806b00ae294c003899f16322c6c14980210d1e2eea016cbbb0d1e1864150802d1ca5015e58c805384da0022028c4b7097e01ba025c6031cb63cd4752404185b600f201fc6990be21a3c30c82ad05563e94144402f818a023a016c4b701b9009e29682a118623be42ce84c500920794322401f818a05dc0474003803e121c001401f817e000c06f801f08f21d9a00fc0bf0006009c00f803d005e0c7c2948019000600b416f8c0b017e31040ba80e509f2337c09e83690a1a0ec4201806519b20d4c0968c7c805b158c2b484ff005a336a017c02f174a007c01e80bf000614a429382df17820c441018bc30ece02b41e184d9021100be017801f007a02fc00185290a1a149c2b48f8917820c445e184f9007e31cc0458109040500fe5dc8003005e007c08584f917aa081c02c80bf06be143400c840317560194062813b02ea2f1c1a98140805f007c01e80030ac615a427f8bcb062a0c6c5e1802d1781007e5e7852901d232dc01e831d003e33da013c47918e5007e05f80cb06d2015c001850d003e312427c83c319fa305c103813902ea0064201806519de0d4c017401f88f23dca001c053003e000c1bb8018803f0144001830d0096007c634832d065633740338c8b007e32dc7ad85a7194e339c15b82870182015c2868511040a02a4013812904ae33f4067883519f60f241aa8a5901f22b9408c8c16803f0144001804b00e2029c1968041061a02c42d38ca71dbe02ac186801f195e31d465682b70129007e1868f91018e31f415b8f6b0b2e0bdc17c8c85076232341ab8079003e3242058c1851eb630e2055c30d18be316c15b8f6b0b2e0bdc17c8c63076231ac1ab8079003e31ba053c32b000501c6001832b0032012c0018051065a0104053830d06de143c286856b0ad214441bd80b3031210ac0fb84a100e2033410080b1079e100c0558263006a010c00840b1840215a428784a1021202ae2b4850f094215ac0fb84530a4e0c2465e8c6f194a07946fa844712a9029e229868280a3000c195805117862f3c287850d0a4e15a4288835b06c20d7c24f8bd307920fbc08483b316890146001832b065a012c186847d0d0602c45ea40038a52149c01e848b08a6000c5dc8bcf175e3e245e0831117860d745d980fd0cb22e82001c03d0196000c634831f18b602ac02880a6800714a4293848b08a6032c07580d30156197c02883a900062fd2069c03d0a52149c2458453019603ac18f80e518fa3e4476f85a701a503ae1ae8cb7191603f432c8bee819700f429480cb01d5031e6578f911901012e025847d018d019e1868453179e32dc673832d007e030466e8067056e169c6538edf191602560cc8094818f031c06fc529007a037c5e780eb99ce0c4c074c2df19b9037e01e852901962f0c1888f84819700f4294831f19ad031e294832b007a031c5d78c69063e316c15f8db9014d031e0258529065600f41ae8453018e0e0c16f80cb01be03965dc831f1959037e06f831f176603f45d0400397e603f400140df98fa03f45f540d387c23de2063c04b08a632dc64580fd17de032c07f404b809602fe00c80b38ac61072058cbc117862ebc0138bb280e315ac2938ccd018d012e05880411952333c0258bf7177a315c2b58563056630f4294852709160c3406080670b4e3afc19581451982331415b8c79015208140998257019e19c40a78c0700e2045c276834f185233241f581830c29012e1d48cce8083))) (q (ReplayFast.packedGroup 6 0x340168011091a019400c800f0012311c01c89bb1412009c4e54039806a003c5dd8d550d1a03c4306808f02a100d60068009005a019400c8947141a2acc6238171171500b600680230032004c75d827f0012003c03e8181008618443458071101d0036006801d80122902006c00f00460064006801d0d1e18143468e5b0c3201b2011c0091145003e002800700122642006cb2f001300340228023015e00642ac80a9091a00240f1800f1d6e27ac5a0875515221544347868d0d320a8405e86190c1a17c41ac8a4717623d2c1568e53055605cc048400f801a002400789c5152a008c05784ad144634740168a8c801f00340228023015e12b414c800f13de14cc2a8868f0c323df4525400f97761a64346860d1cb61a3c30c800d008a008c05780bd07f2003c02689e0801f003468e852d004602bc24681e3029a104c033400d806a00e401184ad00ee003c006801d0d1e18140298a471a3a290c43c829900be148c115823d048609144b2824f00320054078826501b205ba02fc879002a15645238d1d148610e42a38095004612b400e868d1cb6017c034836500fd01a65f48dff07e5017e21c80a50ab2151c04a815907da2fa433480a080a700345254035803a00e4006868d1cb6292c522805f148d003e0068023006a005c51f400d801a00e400e868f0c0a008c02988ad1636003c40c83e300d201ba007c299004a12b403b826b13362f8c0788d5902d207ac0418081001d014e0068053002901fe026802280a7008c00e868d1cb63acc1fc804d0069003601c802300a601fc006801d0d1e399476082d905ba33d4296868d1cb610ec1d3819d0476022c6328a908117007434c85f10d1a396c75982ad05560a845798359018a05dc1038755026900364538299000e003203fcb3d003a1a3c73286051d820eb45f1806f800e266a01cc015004600d414c84b101560062006c01d0d1e18643028a45001a2652018c3ef0029008e02980391ef600c4011403991fa00c40118039003a1a3c30c86990be201bc47c860517c603cc732807f087a06c40d686ff045e02d40908c5d011502d61568173051502ce10b82aa80ff10a41d6844480df14b42ce8039003a1a3472d8eb3006200640228039003a1a3c30286190d1a396c34c85f1087a01b447a8217043e06b43778d1d11e206c473282a1055a130c0bb814108fa03d401e824f05ae08c409a406d801a3acc2b38f34807300e40188023015e123421e81ad0aa23cf42ce868f0d1a1a6406286050c32396c08a824b124e02f4150817706b2081c03688d70dda135a036c14d005623d201cc52d0a66239a018c04500da23b405a806d017e006400386051cca00e4060803117c6253c1d68ec0807302d4059801d0d1a02fc036800700fe39941bc803d00720b6c760806e80ff242447488c9120614b403f40c180622352036c0b500320bfc03640bf803215642548435091a02cc00e80b500720bfc47e88ed00df1814277806e8167110c05940b588861a3c00e80b380ca311c00c406d800e00e64cd803900da077c23c899280730de40184023808a008c00e86990be2001c4cb88cd1bb625ca011c44300ca001c4cb80150046347423e8992804725fc011896080632f7c05e400f82b6003c01c402b802a14cc32e82570552004430d86a71762394c759871d02a6072c1fc84b707e2006428f8035021e12842b2856d0191008e12b8011091a00ac68e80b30062054c05f8eb307f20fc428f848d016a12dc0118d1d017e3acc1fc80c10031008e29980228183072c2508565083902fe29986a50d4e1aac30c85f90be217aa05ac2331a3a14cc2b98dd504b21a943058764816700ac29985510d1a1a6472d814d00cf001c4b240318a662d9c5d8402b8a66292c0038de10aa2249c34782990042266a00bc281002e036c002827f02960a4c40b802b174d005e0dc83f904da001c13f8017017a00245068833135200c400a86111699005e136829304fe001c009801700ce00ac140881701661054712809c81670a0458c40b18c2e3d42056c11d065e00f2001c0030651009600180248157000c06140a980060e72053c003058d0296001855c812f000c071409580061492047c10b0201019601e808f00ca0b6c1ef82df09e1023e032803d011e001c01a8a8b02620254382895d13520f7c69c8c8f0d423aa434c817706b217c415580c5040e050204ac09502620f7c008848d00d61a3c34686990c0a186430685f10e823424024824b00ea283436a89ba80eb0ab415580c50a6604046ef826102ea08140738a69083201d435040958022078c256829907be01ac347868d0d32186472d860d03ee072c34f89bb0e4a29a4097814d1bbe1a840df8142811f019401e83df00f2001c4c8407980f2023c0f1807100d61a642f8868d0c1a396c3e686d10fe63a940a68ddf055608140a1408f80f201ac34c85f10d1a396c03887cd0da21ebc3f98ea505563aa464781770432085403ac3590281019601e806504fe01d203cca0d0dea20ca03ac009101e0f7c004807180d61a3c302870080d73a9c7d3406780063b62032c01904ee002408989a880af08cc03a403f845a181a00ac03f00ae122400a405796220054242803d002a2c6c23d8b1701c22c4a025c04b1d5501560628136807f120400acb1b00ca015c58c80150022123401f847f00e2) (q (ReplayFast.packedGroup 6 0x5e00a80251065003600d8083002a007401285350002005c01587cd1baa0ae400681c4802f000429a8041084a39cc077865b007a0412009c0251029000e00d8003004a020c3de4003806a007400780110046386400b800311a2086c4d54003933600740118d45080200943de8011006a00e400d8001196238fc35580030be2004c1568021027d005e4cd801d004637ec6f581991c3208146a284010022003c01c801b03c60dd42ed858f1dbe02640008e3f0682000c246804303a6024c0eb8e0e801b0004176807b00b6066435286a70c0a17e43008e9d1e46012406881b701da176c05c80ba80133a7430286250c06183472d8f2300523a94661811106b2083415580550559000600e8001097e003c4f540018002001c25f800f132d000626884bf09a614d41168001084a002401c8027002e016c00f8f230216013401783f90c4a1a1c1c583b9079a0032013c001084a08b412b84bf0a6a00b46ad86870c06183c12f802702163a7401180f1013500b6000822d0015009e012800f004d002e1d283a30236093a004ce29000312fc0058015000208b425f80091d2200b40224009845a1344269853508ae002430d86191d2e17e43128f23055a2fb401b40098a6a134c268800100b6115c01f802500661f5c729800903ca3bda019c53509a61344000805b08ae00fc25f80331d4a0114004c3f9045a2ec431981530c4a1a1c1c58008808b003c533403f845a093401f864b1ca21a6c30181770432142c1dc8136806f08b430d85e70c323a5c2e486ab0c4a3a7406a8ea5055a013c155402d8c1e17e430286190c4e051a000c4bf0002002e00a800f0059000611684bf09a614d401b80590002002c04482610c9617e40db86270bbe19541554037897e011c0228037045a13442698535003e3a447918457021601341fc802f0c4a1a1c1c583cc805f0ab401782aa808f08b426884bf09a614d40078046809b36d40178ef6808f0054012877b105e007c3444045801e00545a5400d801a08b425f804505561894302824f001e009407a8820808b003429a84d3097e1344714801700b6007c79181bd084a08b4263802f055a36d4312817d0c0a1864343824f01aa003c0468a4c805f05d4017401f8b4617e435586270aea0ab400f82aa802f10941168535002e097405b81770c2617e42ec862708c20aac02e802e806708b435286a70d5618142fc85f10066093a021c045008601f401e8d40808b350c719808b1c79010e6a2808f1c69001600280188043010c0108f3280870b3c12880a6800b15ec00240398aae001201bc541000900360068a84806b00344b94031801a2a32016c00d155d00ae00687f2804f00343fc402585060012011c00d053d00862268096803b09cc002401b8912001200ac4810009004e00980151a82021471a401580fe02446a240139c5e34fc0458e2a802311ec002400f890a0016002800d801a0062002c0650046001c00280430ab2004c013802b001e0114008805f009a0a6425680250b060084352807b00d6151c21c801b00f201dc0438031012a020400a844a8037019c03085371cf5001601c8013005612ec00d8005084e0114008804d045e0a6415281cf003a3d4c39a815301e2063a00ec02d084e12ec01086250d4a0aac6328577043e14dc0bb813706960d44607401b8056004c0228011009a0074117829909663c241444013807200ac10d801b0022376c3208629035e167c00980048057009c01a400f804e00d4013801b002200ac02980390492008c29c804d001e015c7d18dd5000a010c0e584ab00a100ae01c80270022006c03a803500a60a64011802d005603c407a80f3031e00840a9860f0c4a1a9402380b1006e3c8c0598ea5043e130c091402b8a720a640f18be30c06396c306825b029201ec20940278032001c02280270056182430185cb1cb6096c008847f000a01943c080a9004601340d7809f0892010c25480a280570044032847f000a2f5c0d7878101520132013c48708fe01a200ec5e70d5601ba00dc0070089005e11685390205004e239801b00d5003e01a8039008a01c406b8052801b06e4140800707f209b4032806d00263aec00b8153001e003401385f70055003e04e8e450c0600746d5800e813b01d4127403b8076203a036c28100ca09b413f80f1052605a47978281013a01b201ec31500790246189803c811f0c5c01e408b863200f2042c31f0079020e1f0803c80ff0c4401e407d864200f200ac339002901e6201801480ef0e4c00a4017802e01f2037c07b00dd000e0018ee080eb08bc116800e80e301140d7804c80df11cc0354005800a2cb2028c00500a101b6002881680d7001459a4069800a0212033c0051615019600288aa80bf00143b04053800a27b2026c0051249011600289988087001459d4039800a2a4a01ac005167d00b6002875a805700144b64027800a257a011c005168500760028a7a80230014524400f800a26fa006c005136100261f88014800b00140068009101e0024597800f0a5a0b4c00e400d800a09c4007800d004e00245f089e4801b0034011829904fe00442468131001e0024013806b0d1e1a3434c86050c3218342f88d09004203dc12589bb00ea289a013c3a9001e0024520812713c90036002800d001e00240168035004e01e41f187d70f9a00ac3f94027806a) (ReplayFast.packedGroup 3 0x36001c00a8011003a009400180050002002c006877710560024502400d85be01040128001004638bc0418810801303d4004400b80022cda004c06300110016008803100030034007801b08a6004c0008005002a009416f803b1c3e35346f78e491ef20d042d3848d0b1e31ec708834506c20dac05640058026003400180f50036005400e800b000a2792005c0410015001600c80050095004e006801b002a000c5978041002603d4005c0730a12002a009c02510310036007801b003a009400180830026003400b80411ce619942f1812b0fa9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24007 : (runProg 6 (evenMask 217) (s24007,get4 s24007 0) p24007).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h42 h46 h64 h80 h84 h92 h93 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s24007 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4842 u48 48),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1129,(R Z5492 u48 48),Z1129,Z1129⟩,⟨(R Z2427 u45 45),(R Z6184 u83 83),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3548,(R (R Z7608 u83 83) u108 108),Z3548,Z3548⟩⟩,⟨⟨Z290,(R (R Z4975 u14 14) u93 93),Z290,Z290⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5591 u48 48),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6422 u83 83),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3829⟩,⟨⟨(R Z488 u106 106),Z5242,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1799,(R (R (R Z5718 u38 38) u48 48) u102 102),Z1799,Z1799⟩,⟨(R u57 Z2939 57),(R Z6713 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4270 u38 38) u102 102)⟩,⟨⟨(R u71 Z745 71),(R (R Z5352 u38 38) u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z2078 u102 102),Z5854,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 Z3306 126),Z6920,(R u126 Z3306 126),(R u126 Z3306 126)⟩,Z4695⟩⟩,⟨⟨⟨(R u65 Z21 65),Z4873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1203 u20 20),(R Z5509 u93 93),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2506 u80 80) u108 108) u110 110),(R Z6240 u82 82),(R (R (R Z2506 u80 80) u108 108) u110 110),(R (R (R Z2506 u80 80) u108 108) u110 110)⟩,⟨Z3613,(R Z7713 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z5005 u14 14) u38 38) u48 48) u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5627 u45 45),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2767,(R Z6480 u108 108),Z2767,Z2767⟩,Z3880⟩,⟨⟨Z519,(R (R Z5264 u38 38) u102 102),Z519,Z519⟩,⟨Z1836,(R (R (R Z5734 u38 38) u48 48) u102 102),Z1836,Z1836⟩,⟨(R u121 Z2962 121),(R (R Z6785 u68 68) u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4393 u48 48) u93 93)⟩,⟨⟨(R u1 Z827 1),(R Z5392 u45 45),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u42 Z2138 42),(R Z5954 u68 68),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨Z3337,(R (R Z7078 u80 80) u108 108),Z3337,Z3337⟩,(R (R Z4743 u14 14) u45 45)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4900 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1271 121),(R (R (R Z5536 u38 38) u93 93) u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2551 121),(R Z6318 u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3665,Z7798,Z3665,Z3665⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5050 u14 14) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1692 65),(R Z5649 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2831,(R Z6570 u31 31),Z2831,Z2831⟩,(R Z3995 u93 93)⟩,⟨⟨Z559,Z5299,Z559,Z559⟩,⟨(R Z1922 u102 102),(R (R (R Z5751 u38 38) u102 102) u127 127),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z3047 121),(R (R Z6849 u31 31) u68 68),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4510 u127 127)⟩,⟨⟨(R Z938 u20 20),(R (R Z5430 u93 93) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2226,(R Z5998 u68 68),Z2226,Z2226⟩,⟨Z3422,Z7275,Z3422,Z3422⟩,Z4796⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4951 u14 14) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5571 u48 48) u93 93) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2637 u52 52),(R Z6376 u82 82),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3780⟩,⟨⟨(R u65 Z418 65),Z5218,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5679 u127 127),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2864,Z6628,Z2864,Z2864⟩,Z4043⟩,⟨⟨(R Z650 u93 93),(R Z5326 u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u71 Z2013 71),(R (R Z5831 u45 45) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3199 126),Z6884,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R Z4548 u38 38) u102 102)⟩,⟨⟨(R Z1075 u93 93),(R (R (R Z5456 u38 38) u45 45) u102 102),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u42 Z2257 42),(R Z6048 u82 82),(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3495,(R (R Z7479 u80 80) u108 108),Z3495,Z3495⟩,(R Z4822 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4848 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1141 7),Z5496,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2432,(R Z6200 u31 31),Z2432,Z2432⟩,⟨Z3568,(R (R Z7623 u83 83) u108 108),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z303 7),(R Z4982 u14 14),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z5601 u38 38) u48 48) u102 102),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6432 u83 83),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,Z3837⟩,⟨⟨(R Z492 u106 106),(R Z5246 u127 127),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1816,(R (R Z5722 u38 38) u102 102),Z1816,Z1816⟩,⟨(R u57 Z2947 57),(R (R Z6727 u68 68) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4322⟩,⟨⟨(R u71 Z751 71),(R Z5362 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z2082 u102 102),Z5860,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z3319,(R (R Z6955 u82 82) u108 108),Z3319,Z3319⟩,(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4888 u48 48) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1208 u20 20),(R Z5516 u93 93),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u57 Z2515 57),(R Z6258 u31 31),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3617,(R (R Z7727 u88 88) u108 108),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5009 u14 14) u38 38) u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1606,(R Z5636 u48 48),Z1606,Z1606⟩,⟨(R u126 Z2800 126),(R (R Z6498 u31 31) u88 88),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3884⟩,⟨⟨Z541,Z5283,Z541,Z541⟩,⟨(R u116 Z1847 116),(R (R Z5738 u38 38) u102 102),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R (R Z6797 u31 31) u68 68) u82 82),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4409 u93 93)⟩,⟨⟨(R (R Z859 u82 82) u83 83),(R Z5407 u127 127),(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨(R u46 (R u42 Z2149 42) 46),(R Z5968 u68 68),(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨Z3352,Z7176,Z3352,Z3352⟩,Z4772⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4925 u14 14),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1288,(R (R (R Z5540 u38 38) u93 93) u102 102),Z1288,Z1288⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6334 u80 80) u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3691,(R Z7814 u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u7 Z344 7),Z5195,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1700 65),(R (R (R Z5655 u38 38) u45 45) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2837,(R Z6578 u31 31),Z2837,Z2837⟩,(R (R Z4006 u38 38) u102 102)⟩,⟨⟨(R Z570 u28 28),Z5305,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u7 Z1984 7),Z5802,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3060 121),(R Z6856 u68 68),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R (R (R Z4527 u38 38) u48 48) u102 102)⟩,⟨⟨Z943,(R Z5436 u48 48),Z943,Z943⟩,⟨(R Z2236 u108 108),(R Z6008 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3437,(R Z7339 u108 108),Z3437,Z3437⟩,Z4804⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4958 u14 14) u45 45),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5576 u93 93) u127 127),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2651,(R (R Z6386 u82 82) u108 108),Z2651,Z2651⟩,Z3787⟩,⟨⟨(R u65 Z427 65),(R Z5222 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5687 u48 48),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R Z2875 u127 127),Z6644,(R Z2875 u127 127),(R Z2875 u127 127)⟩,(R Z4116 u14 14)⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5335 u93 93),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R u71 Z2021 71),(R Z5835 u45 45),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3204 126),(R Z6888 u83 83),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4602⟩,⟨⟨Z1082,(R (R Z5460 u38 38) u102 102),Z1082,Z1082⟩,⟨Z2334,(R Z6068 u31 31),Z2334,Z2334⟩,⟨Z3503,(R (R Z7531 u31 31) u82 82),Z3503,Z3503⟩,Z4826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4854 u38 38) u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1171 71),Z5500,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2451 u127 127),Z6208,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3575,(R Z7663 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z314 7),(R Z4989 u14 14),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u126 Z1541 126),(R (R Z5605 u38 38) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6446 u83 83),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3860⟩,⟨⟨Z499,Z5253,Z499,Z499⟩,⟨Z1820,(R (R (R Z5726 u38 38) u45 45) u102 102),Z1820,Z1820⟩,⟨(R u121 Z2952 121),(R (R Z6744 u68 68) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4341 u48 48)⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z5367 u38 38) u102 102),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u57 Z2097 57),Z5864,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3323,(R (R Z6988 u88 88) u108 108),Z3323,Z3323⟩,Z4723⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4892,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 Z1245 57),(R (R Z5520 u93 93) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2535 121),Z6292,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3644,(R Z7775 u31 31),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5029 u14 14) u45 45) u48 48),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u92 Z1633 92),Z5641,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u126 Z2813 126),(R Z6508 u88 88),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R Z3931 u38 38) u102 102)⟩,⟨⟨Z546,(R Z5288 u45 45),Z546,Z546⟩,⟨Z1871,(R (R Z5743 u38 38) u102 102),Z1871,Z1871⟩,⟨(R u57 Z3021 57),(R (R Z6811 u68 68) u83 83),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4470 u38 38) u102 102)⟩,⟨⟨Z884,(R Z5417 u127 127),Z884,Z884⟩,⟨Z2189,(R (R Z5976 u68 68) u82 82),Z2189,Z2189⟩,⟨Z3373,(R (R Z7223 u83 83) u108 108),Z3373,Z3373⟩,Z4779⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4932 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 Z1317 92),(R (R (R Z5559 u45 45) u48 48) u93 93),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R Z2611 u82 82),(R (R Z6352 u82 82) u83 83),(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3716,(R Z7845 u108 108),Z3716,Z3716⟩⟩,⟨⟨(R u1 Z389 1),Z5203,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1706,(R (R Z5659 u38 38) u102 102),Z1706,Z1706⟩,⟨Z2842,(R (R Z6588 u31 31) u108 108),Z2842,Z2842⟩,Z4025⟩,⟨⟨(R (R (R Z594 u68 68) u80 80) u108 108),Z5310,(R (R (R Z594 u68 68) u80 80) u108 108),(R (R (R Z594 u68 68) u80 80) u108 108)⟩,⟨(R u7 Z1992 7),Z5809,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6864 u68 68),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4534 u38 38) u102 102)⟩,⟨⟨Z1044,Z5440,Z1044,Z1044⟩,⟨(R Z2240 u108 108),(R (R Z6016 u68 68) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3447,(R (R (R Z7419 u80 80) u83 83) u108 108),Z3447,Z3447⟩,Z4810⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4963 u14 14),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R Z5580 u93 93) u127 127),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u116 Z2695 116),(R Z6400 u82 82),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3806⟩,⟨⟨Z440,(R Z5230 u93 93),Z440,Z440⟩,⟨Z1773,Z5696,Z1773,Z1773⟩,⟨Z2888,(R Z6660 u108 108),Z2888,Z2888⟩,Z4205⟩,⟨⟨Z705,Z5340,Z705,Z705⟩,⟨Z2036,(R Z5843 u48 48),Z2036,Z2036⟩,⟨(R (R Z3232 u61 61) u64 64),Z6893,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4665 u48 48)⟩,⟨⟨Z1110,Z5475,Z1110,Z1110⟩,⟨(R Z2344 u110 110),(R Z6114 u82 82),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3519,(R Z7547 u82 82),Z3519,Z3519⟩,(R Z4831 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4858 u38 38) u102 102) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1196,(R Z5505 u127 127),Z1196,Z1196⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z6220 u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3591,(R (R (R Z7701 u31 31) u88 88) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z318 71),(R Z4997 u14 14),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u126 Z1546 126),Z5620,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2757,Z6464,Z2757,Z2757⟩,Z3864⟩,⟨⟨Z512,(R (R Z5259 u38 38) u102 102),Z512,Z512⟩,⟨Z1827,(R (R (R Z5730 u38 38) u45 45) u102 102),Z1827,Z1827⟩,⟨(R u121 Z2957 121),(R Z6756 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4357⟩,⟨⟨(R u1 Z814 1),(R (R Z5371 u38 38) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2126 121),Z5869,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3327,(R Z7038 u80 80),Z3327,Z3327⟩,(R Z4735 u14 14)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4896,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1253 57),(R (R Z5531 u93 93) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2544 121),(R (R Z6306 u80 80) u88 88),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3651,(R Z7781 u31 31),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5037 u14 14) u48 48),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u1 Z1666 1),Z5645,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2826,(R (R Z6520 u88 88) u108 108),Z2826,Z2826⟩,Z3967⟩,⟨⟨Z551,(R Z5294 u48 48),Z551,Z551⟩,⟨Z1914,(R (R Z5747 u38 38) u102 102),Z1914,Z1914⟩,⟨(R u57 Z3031 57),(R (R Z6831 u68 68) u88 88),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4494⟩,⟨⟨(R Z888 u20 20),(R (R Z5424 u48 48) u93 93),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z2202,(R (R Z5986 u68 68) u88 88),Z2202,Z2202⟩,⟨Z3385,Z7265,Z3385,Z3385⟩,(R Z4785 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4940 u14 14),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1355,(R (R (R Z5565 u45 45) u93 93) u127 127),Z1355,Z1355⟩,⟨Z2631,(R (R Z6368 u31 31) u82 82),Z2631,Z2631⟩,Z3763⟩,⟨⟨(R u1 Z402 1),Z5210,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u42 Z1720 42),(R Z5673 u48 48),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2852,Z6606,Z2852,Z2852⟩,Z4035⟩,⟨⟨Z629,(R (R Z5316 u38 38) u102 102),Z629,Z629⟩,⟨(R u7 Z1997 7),(R (R Z5819 u45 45) u48 48),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R (R Z6874 u68 68) u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R (R Z4543 u38 38) u102 102)⟩,⟨⟨Z1056,Z5449,Z1056,Z1056⟩,⟨(R u42 Z2246 42),Z6030,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3472,(R (R (R Z7457 u31 31) u80 80) u108 108),Z3472,Z3472⟩,(R Z4817 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R (R Z4968 u14 14) u38 38) u93 93) u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u92 Z1432 92),(R (R Z5585 u93 93) u127 127),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R Z6414 u31 31) u83 83),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3825⟩,⟨⟨Z472,(R (R Z5234 u93 93) u127 127),Z472,Z472⟩,⟨Z1788,Z5702,Z1788,Z1788⟩,⟨(R u116 Z2910 116),Z6688,(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4227 u48 48)⟩,⟨⟨(R u7 Z716 7),(R Z5345 u48 48),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2073,(R Z5848 u48 48),Z2073,Z2073⟩,⟨(R u126 Z3301 126),(R Z6897 u108 108),(R u126 Z3301 126),(R u126 Z3301 126)⟩,Z4674⟩,⟨⟨(R (R Z1125 u82 82) u88 88),(R (R Z5481 u45 45) u48 48),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2401,(R Z6136 u31 31),Z2401,Z2401⟩,⟨Z3531,(R (R Z7597 u31 31) u83 83),Z3531,Z3531⟩,Z4835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4845,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1132 7),(R (R Z5493 u48 48) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2428,Z6188,Z2428,Z2428⟩,⟨Z3563,(R Z7613 u83 83),Z3563,Z3563⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4976 u14 14) u93 93),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5597 u127 127),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6424 u83 83),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,Z3830⟩,⟨⟨(R Z489 u106 106),Z5243,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1805,(R (R Z5719 u38 38) u102 102),Z1805,Z1805⟩,⟨(R u57 Z2941 57),(R (R Z6716 u68 68) u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4271 u38 38) u102 102)⟩,⟨⟨(R u71 Z746 71),Z5354,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z2079 u102 102),Z5857,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R Z3315 u127 127),Z6926,(R Z3315 u127 127),(R Z3315 u127 127)⟩,Z4697⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1204 u20 20),(R (R (R Z5510 u38 38) u93 93) u102 102),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2507,(R Z6244 u83 83),Z2507,Z2507⟩,⟨Z3614,(R (R Z7714 u88 88) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5006 u14 14) u38 38) u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5628 u45 45),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2769,Z6484,Z2769,Z2769⟩,Z3881⟩,⟨⟨Z529,(R (R Z5265 u38 38) u102 102),Z529,Z529⟩,⟨(R Z1839 u52 52),(R (R (R Z5735 u38 38) u48 48) u102 102),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u121 Z2963 121),(R (R Z6786 u68 68) u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4395 u48 48) u93 93)⟩,⟨⟨(R u1 Z828 1),(R Z5393 u45 45),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u46 (R u42 Z2141 42) 46),(R Z5956 u68 68),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3339,Z7112,Z3339,Z3339⟩,(R Z4749 u14 14)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4901,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1276 121),(R (R (R Z5537 u38 38) u93 93) u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2560,(R Z6324 u80 80),Z2560,Z2560⟩,⟨Z3666,(R Z7799 u108 108),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z341 7),(R Z5051 u14 14),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1694 65),Z5650,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2833,(R Z6572 u31 31),Z2833,Z2833⟩,Z3999⟩,⟨⟨Z561,Z5300,Z561,Z561⟩,⟨Z1923,(R (R (R Z5752 u38 38) u102 102) u127 127),Z1923,Z1923⟩,⟨(R u121 Z3048 121),(R (R Z6851 u31 31) u68 68),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4519 u38 38) u102 102)⟩,⟨⟨(R Z940 u20 20),Z5431,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2233,(R Z6002 u68 68),Z2233,Z2233⟩,⟨Z3425,(R Z7283 u108 108),Z3425,Z3425⟩,(R Z4798 u127 127)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4953 u14 14),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u92 Z1373 92),(R Z5572 u93 93),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u116 Z2642 116),(R Z6378 u82 82),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3782⟩,⟨⟨(R u65 Z421 65),Z5219,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1761 u102 102),(R Z5683 u45 45),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R Z2872 u127 127),Z6632,(R Z2872 u127 127),(R Z2872 u127 127)⟩,(R Z4046 u127 127)⟩,⟨⟨(R Z651 u93 93),(R Z5328 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u71 Z2016 71),(R Z5832 u45 45),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3200 126),Z6885,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R (R (R Z4550 u38 38) u102 102) u127 127)⟩,⟨⟨Z1076,(R (R (R Z5457 u38 38) u48 48) u102 102),Z1076,Z1076⟩,⟨(R u42 Z2258 42),(R Z6052 u83 83),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨Z3498,(R (R Z7508 u82 82) u108 108),Z3498,Z3498⟩,(R Z4823 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4850 u38 38) u102 102),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u7 Z1145 7),Z5497,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2434,Z6202,Z2434,Z2434⟩,⟨Z3570,(R (R Z7627 u83 83) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4983 u14 14) u45 45),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R Z5602 u38 38) u102 102),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u116 Z2713 116),(R (R Z6434 u83 83) u108 108),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z3854⟩,⟨⟨Z493,(R (R Z5247 u38 38) u102 102),Z493,Z493⟩,⟨Z1817,(R (R Z5723 u38 38) u102 102),Z1817,Z1817⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6731 u68 68),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4325 u38 38) u102 102)⟩,⟨⟨Z764,(R (R Z5364 u38 38) u102 102),Z764,Z764⟩,⟨Z2083,(R Z5861 u127 127),Z2083,Z2083⟩,⟨Z3320,Z6976,Z3320,Z3320⟩,Z4711⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4889,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1235,(R Z5517 u93 93),Z1235,Z1235⟩,⟨(R u57 Z2516 57),(R Z6260 u31 31),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3619,(R Z7769 u31 31),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5010 u14 14) u38 38) u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R Z5637 u48 48) u127 127),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u126 Z2803 126),(R (R Z6500 u31 31) u88 88),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3886⟩,⟨⟨Z543,(R Z5284 u127 127),Z543,Z543⟩,⟨(R u116 Z1850 116),(R (R Z5740 u38 38) u102 102),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6799 u68 68) u82 82),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4411 u93 93)⟩,⟨⟨Z871,Z5409,Z871,Z871⟩,⟨(R u42 Z2151 42),(R (R Z5970 u68 68) u80 80),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨Z3353,(R Z7195 u80 80),Z3353,Z3353⟩,Z4775⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4926 u14 14) u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1296,(R (R (R (R Z5541 u38 38) u93 93) u102 102) u127 127),Z1296,Z1296⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6336 u80 80) u108 108),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3696,(R Z7823 u108 108),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z364 71),Z5196,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1701 65),(R (R (R Z5656 u38 38) u48 48) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2838,(R Z6580 u31 31),Z2838,Z2838⟩,Z4014⟩,⟨⟨(R Z571 u28 28),(R Z5306 u127 127),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u7 Z1986 7),Z5804,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3069 u127 127),(R Z6858 u68 68),(R Z3069 u127 127),(R Z3069 u127 127)⟩,(R (R Z4529 u38 38) u102 102)⟩,⟨⟨Z1023,Z5437,Z1023,Z1023⟩,⟨(R Z2237 u108 108),(R Z6010 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3443,(R (R Z7366 u31 31) u108 108),Z3443,Z3443⟩,(R Z4806 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4959 u14 14) u48 48),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u92 Z1423 92),(R Z5577 u93 93),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2656,(R Z6390 u82 82),Z2656,Z2656⟩,Z3789⟩,⟨⟨(R u65 Z428 65),(R Z5223 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1765,(R Z5689 u48 48),Z1765,Z1765⟩,⟨(R Z2876 u127 127),Z6652,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R (R Z4119 u14 14) u127 127)⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5337 u93 93),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R u71 Z2022 71),(R (R Z5836 u45 45) u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3206 126),Z6889,(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R Z4633 u45 45)⟩,⟨⟨Z1088,(R (R Z5461 u38 38) u102 102),Z1088,Z1088⟩,⟨Z2336,Z6070,Z2336,Z2336⟩,⟨Z3505,(R (R (R Z7535 u31 31) u82 82) u108 108),Z3505,Z3505⟩,(R (R Z4827 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4855 u38 38) u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1175 71),Z5501,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2452 u127 127),Z6212,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3577,(R Z7674 u108 108),Z3577,Z3577⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4990 u14 14) u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u126 Z1542 126),(R (R Z5606 u38 38) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6448 u83 83),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3861⟩,⟨⟨Z500,Z5255,Z500,Z500⟩,⟨Z1822,(R (R (R Z5727 u38 38) u45 45) u102 102),Z1822,Z1822⟩,⟨(R u121 Z2954 121),(R (R Z6749 u68 68) u80 80),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4345⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R (R Z5368 u38 38) u102 102),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R u121 Z2121 121),Z5866,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3324,(R Z7001 u31 31),Z3324,Z3324⟩,(R Z4726 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4893 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1248 57),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2538 121),(R (R Z6296 u80 80) u82 82),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3645,(R Z7777 u31 31),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5030 u14 14) u45 45),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5642 u127 127),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u126 Z2816 126),(R Z6512 u88 88),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3939⟩,⟨⟨Z547,(R Z5289 u45 45),Z547,Z547⟩,⟨(R (R Z1893 u38 38) u45 45),(R (R Z5744 u38 38) u102 102),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R u57 Z3022 57),(R (R (R Z6814 u68 68) u83 83) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4478⟩,⟨⟨(R Z885 u20 20),(R Z5419 u93 93),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2194,(R (R Z5978 u68 68) u83 83),Z2194,Z2194⟩,⟨Z3375,(R (R Z7244 u88 88) u108 108),Z3375,Z3375⟩,Z4780⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4934 u14 14),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u92 Z1326 92),(R (R Z5560 u45 45) u93 93),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨Z2613,(R Z6356 u82 82),Z2613,Z2613⟩,Z3752⟩,⟨⟨(R u1 Z392 1),Z5205,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1712,(R (R Z5660 u38 38) u102 102),Z1712,Z1712⟩,⟨Z2843,(R Z6592 u31 31),Z2843,Z2843⟩,Z4027⟩,⟨⟨Z599,(R Z5311 u127 127),Z599,Z599⟩,⟨(R u7 Z1993 7),(R Z5810 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z6865 u68 68) u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R Z4535 u38 38) u102 102)⟩,⟨⟨Z1046,Z5441,Z1046,Z1046⟩,⟨Z2241,(R Z6018 u68 68),Z2241,Z2241⟩,⟨Z3469,(R Z7428 u80 80),Z3469,Z3469⟩,Z4811⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4965 u14 14) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5581 u93 93),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6404 u83 83),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3821⟩,⟨⟨(R u42 Z450 42),(R Z5231 u93 93),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1779,Z5698,Z1779,Z1779⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6664,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4221 u45 45)⟩,⟨⟨(R u7 Z707 7),(R (R Z5341 u38 38) u102 102),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z2052 u38 38) u48 48),(R Z5844 u48 48),(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R (R (R Z3233 u31 31) u61 61) u64 64),Z6894,(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z3233 u31 31) u61 61) u64 64)⟩,(R Z4666 u48 48)⟩,⟨⟨Z1112,Z5476,Z1112,Z1112⟩,⟨(R Z2345 u110 110),(R Z6118 u83 83),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3521,(R (R Z7548 u82 82) u108 108),Z3521,Z3521⟩,Z4832⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4870,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1197,Z5506,Z1197,Z1197⟩,⟨(R (R (R Z2502 u80 80) u108 108) u110 110),Z6224,(R (R (R Z2502 u80 80) u108 108) u110 110),(R (R (R Z2502 u80 80) u108 108) u110 110)⟩,⟨Z3593,(R (R Z7704 u31 31) u88 88),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z319 71),(R Z5000 u14 14),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1547 u93 93),Z5622,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2758,Z6468,Z2758,Z2758⟩,Z3866⟩,⟨⟨Z514,(R (R (R Z5261 u38 38) u48 48) u102 102),Z514,Z514⟩,⟨Z1829,(R (R (R (R Z5731 u38 38) u45 45) u102 102) u127 127),Z1829,Z1829⟩,⟨(R u121 Z2958 121),(R Z6757 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4359⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5372 u38 38) u102 102) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u121 Z2128 121),(R Z5870 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3331,(R Z7044 u31 31),Z3331,Z3331⟩,(R (R Z4737 u14 14) u93 93)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4897 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1254 57),(R (R (R Z5533 u38 38) u93 93) u102 102),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2547 121),(R (R Z6308 u80 80) u88 88),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3653,(R (R Z7783 u31 31) u108 108),Z3653,Z3653⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5039 u14 14) u48 48),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u1 Z1672 1),(R Z5646 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2827,(R Z6524 u88 88),Z2827,Z2827⟩,(R Z3971 u127 127)⟩,⟨⟨Z553,(R Z5295 u48 48),Z553,Z553⟩,⟨(R Z1919 u102 102),(R (R Z5748 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z3032 57),(R (R Z6832 u68 68) u88 88),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4498⟩,⟨⟨(R Z890 u20 20),(R Z5425 u93 93),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z2207,(R (R Z5988 u68 68) u88 88),Z2207,Z2207⟩,⟨Z3386,(R Z7268 u108 108),Z3386,Z3386⟩,Z4787⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4941 u14 14) u38 38) u102 102),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1361,(R (R Z5566 u48 48) u93 93),Z1361,Z1361⟩,⟨Z2632,(R Z6370 u82 82),Z2632,Z2632⟩,Z3775⟩,⟨⟨(R u1 Z404 1),(R (R Z5211 u38 38) u102 102),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u42 Z1726 42),Z5676,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2854,Z6610,Z2854,Z2854⟩,Z4039⟩,⟨⟨Z632,(R Z5319 u45 45),Z632,Z632⟩,⟨(R u71 Z2007 71),(R Z5824 u45 45),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6875 u68 68),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4545 u38 38) u102 102)⟩,⟨⟨(R Z1070 u93 93),Z5451,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2250,Z6032,Z2250,Z2250⟩,⟨Z3488,(R Z7461 u80 80),Z3488,Z3488⟩,(R (R Z4819 u48 48) u93 93)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4971 u14 14) u45 45) u93 93),Z247,Z247⟩,⟨(R u92 (R u84 Z1434 84) 92),(R (R Z5586 u93 93) u127 127),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z6416 u31 31) u83 83),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3826⟩,⟨⟨Z477,Z5235,Z477,Z477⟩,⟨Z1789,Z5703,Z1789,Z1789⟩,⟨(R u116 Z2916 116),(R Z6690 u108 108),(R u116 Z2916 116),(R u116 Z2916 116)⟩,Z4234⟩,⟨⟨(R u7 Z720 7),Z5346,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2074,(R (R Z5849 u48 48) u127 127),Z2074,Z2074⟩,⟨(R u126 Z3302 126),Z6898,(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4681⟩,⟨⟨(R Z1126 u88 88),(R Z5485 u45 45),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2418,Z6172,Z2418,Z2418⟩,⟨Z3545,(R (R (R Z7601 u31 31) u83 83) u108 108),Z3545,Z3545⟩,Z4836⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4846,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1135 7),Z5494,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2429,(R Z6192 u88 88),Z2429,Z2429⟩,⟨Z3564,(R (R Z7614 u83 83) u108 108),Z3564,Z3564⟩⟩,⟨⟨(R Z296 u102 102),(R (R (R Z4978 u14 14) u93 93) u127 127),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u92 Z1443 92),(R (R Z5599 u38 38) u102 102),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6426 u83 83),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3833⟩,⟨⟨(R Z490 u106 106),Z5244,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1813,(R (R Z5720 u38 38) u102 102),Z1813,Z1813⟩,⟨(R u57 Z2945 57),(R Z6723 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4289⟩,⟨⟨(R u71 Z748 71),(R Z5355 u45 45),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z2080 u102 102),Z5858,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3317,(R (R Z6942 u80 80) u108 108),Z3317,Z3317⟩,Z4698⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4875 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1205 u20 20),(R (R Z5514 u48 48) u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u57 Z2509 57),Z6248,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3615,(R Z7715 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5007 u14 14) u38 38) u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1604 u127 127),(R Z5629 u45 45),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2770,Z6490,Z2770,Z2770⟩,Z3882⟩,⟨⟨Z535,(R (R Z5266 u38 38) u102 102),Z535,Z535⟩,⟨(R Z1843 u52 52),(R (R (R Z5736 u38 38) u48 48) u102 102),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u121 Z2964 121),(R (R Z6788 u68 68) u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4397 u93 93)⟩,⟨⟨(R u65 Z854 65),(R Z5395 u45 45),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u46 (R u42 Z2143 42) 46),(R Z5962 u68 68),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z3341,(R Z7137 u31 31),Z3341,Z3341⟩,(R (R Z4750 u14 14) u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4902 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1277 121),(R (R (R Z5538 u38 38) u93 93) u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6328 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3670,(R Z7808 u108 108),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5053 u14 14) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1695 65),(R Z5651 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2834,(R Z6574 u31 31),Z2834,Z2834⟩,Z4002⟩,⟨⟨Z564,Z5301,Z564,Z564⟩,⟨Z1977,(R Z5794 u45 45),Z1977,Z1977⟩,⟨(R u121 Z3058 121),(R (R (R Z6852 u31 31) u68 68) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R (R Z4524 u38 38) u45 45) u102 102)⟩,⟨⟨(R Z941 u20 20),(R (R Z5432 u38 38) u102 102),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2234,(R Z6004 u68 68),Z2234,Z2234⟩,⟨Z3427,Z7336,Z3427,Z3427⟩,Z4801⟩⟩,⟨⟨⟨Z163,(R Z4954 u14 14),Z163,Z163⟩,⟨Z1386,(R Z5573 u93 93),Z1386,Z1386⟩,⟨(R u116 Z2645 116),(R Z6380 u82 82),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3783⟩,⟨⟨(R u65 Z422 65),Z5220,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1762 u106 106),(R Z5685 u45 45),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2873 u127 127),Z6636,(R Z2873 u127 127),(R Z2873 u127 127)⟩,(R (R Z4067 u14 14) u93 93)⟩,⟨⟨Z683,(R (R (R Z5329 u38 38) u93 93) u102 102),Z683,Z683⟩,⟨(R u71 Z2018 71),(R Z5833 u45 45),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3201 126),(R Z6886 u80 80),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4594 u48 48)⟩,⟨⟨Z1077,(R (R Z5458 u38 38) u102 102),Z1077,Z1077⟩,⟨Z2262,Z6056,Z2262,Z2262⟩,⟨Z3500,(R (R (R Z7513 u31 31) u82 82) u88 88),Z3500,Z3500⟩,(R Z4824 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4852 u38 38) u48 48) u102 102),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u7 Z1148 7),(R Z5498 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2438,Z6204,Z2438,Z2438⟩,⟨Z3572,(R (R Z7639 u88 88) u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z306 7),(R Z4985 u14 14),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z5603 u38 38) u102 102),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2719,(R Z6438 u83 83),Z2719,Z2719⟩,Z3858⟩,⟨⟨Z496,Z5249,Z496,Z496⟩,⟨Z1818,(R (R (R Z5724 u38 38) u102 102) u127 127),Z1818,Z1818⟩,⟨(R u121 Z2949 121),(R (R Z6733 u68 68) u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4326 u38 38) u102 102)⟩,⟨⟨Z775,(R (R (R Z5365 u38 38) u45 45) u102 102),Z775,Z775⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5862 u127 127),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z3321,(R Z6978 u108 108),Z3321,Z3321⟩,Z4721⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4890,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u57 Z1239 57),(R Z5518 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2518 57),Z6268,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3620,(R Z7771 u31 31),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R (R Z5011 u14 14) u38 38) u102 102) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5639,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R u126 Z2807 126),(R Z6502 u88 88),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3895⟩,⟨⟨Z544,(R (R Z5285 u45 45) u48 48),Z544,Z544⟩,⟨(R u116 Z1856 116),(R (R Z5741 u38 38) u102 102),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u57 Z3019 57),(R (R (R Z6802 u68 68) u82 82) u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4419 u93 93) u127 127)⟩,⟨⟨Z873,(R Z5414 u127 127),Z873,Z873⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R Z5972 u68 68) u80 80),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3355,(R (R Z7198 u80 80) u108 108),Z3355,Z3355⟩,(R Z4776 u45 45)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4928 u14 14),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5556 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u116 Z2589 116),(R Z6340 u80 80),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3708,(R Z7827 u108 108),Z3708,Z3708⟩⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u88 88),(R (R Z5197 u38 38) u102 102),(R (R (R Z386 u68 68) u80 80) u88 88),(R (R (R Z386 u68 68) u80 80) u88 88)⟩,⟨(R u65 Z1703 65),(R (R Z5657 u38 38) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2839,(R Z6584 u31 31),Z2839,Z2839⟩,(R Z4018 u45 45)⟩,⟨⟨(R Z572 u28 28),Z5308,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u7 Z1987 7),(R Z5806 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3071,(R (R Z6859 u68 68) u108 108),Z3071,Z3071⟩,(R (R Z4530 u38 38) u102 102)⟩,⟨⟨Z1032,Z5438,Z1032,Z1032⟩,⟨(R Z2238 u108 108),(R Z6012 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3445,(R (R Z7404 u80 80) u82 82),Z3445,Z3445⟩,Z4807⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4960 u14 14),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5578 u93 93),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R Z2665 u83 83),(R Z6392 u82 82),(R Z2665 u83 83),(R Z2665 u83 83)⟩,Z3803⟩,⟨⟨(R u65 Z431 65),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1770,(R Z5691 u48 48),Z1770,Z1770⟩,⟨(R Z2877 u127 127),Z6656,(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z4193⟩,⟨⟨(R Z703 u110 110),(R Z5338 u93 93),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u71 Z2023 71),(R (R Z5837 u45 45) u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3208 126),(R Z6890 u88 88),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4650 u48 48)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R (R Z5462 u38 38) u102 102),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2339,Z6076,Z2339,Z2339⟩,⟨Z3506,(R (R Z7538 u31 31) u82 82),Z3506,Z3506⟩,Z4829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4856 u38 38) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1184,(R Z5502 u127 127),Z1184,Z1184⟩,⟨(R Z2453 u127 127),Z6216,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3579,(R (R Z7697 u31 31) u88 88),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4991 u14 14) u38 38) u102 102),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u126 Z1544 126),(R (R (R Z5607 u38 38) u102 102) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6452 u88 88),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3862⟩,⟨⟨Z503,Z5256,Z503,Z503⟩,⟨Z1823,(R (R (R Z5728 u38 38) u45 45) u102 102),Z1823,Z1823⟩,⟨(R u121 Z2955 121),(R (R Z6753 u68 68) u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4347⟩,⟨⟨(R Z783 u48 48),(R (R Z5369 u38 38) u102 102),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R u121 Z2123 121),(R Z5867 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3325,(R Z7003 u31 31),Z3325,Z3325⟩,(R Z4730 u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4894,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1250 57),(R (R Z5525 u48 48) u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2541 121),(R (R Z6300 u80 80) u83 83),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3647,(R (R Z7778 u31 31) u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z5034 u14 14) u45 45),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1659,Z5643,Z1659,Z1659⟩,⟨(R Z2821 u102 102),(R Z6516 u88 88),(R Z2821 u102 102),(R Z2821 u102 102)⟩,(R Z3947 u48 48)⟩,⟨⟨Z548,(R Z5290 u45 45),Z548,Z548⟩,⟨(R Z1897 u45 45),(R (R Z5745 u38 38) u102 102),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z3029 57),(R Z6823 u68 68),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4486 u48 48)⟩,⟨⟨(R Z886 u20 20),(R (R (R Z5420 u38 38) u93 93) u102 102),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z2196,(R (R Z5980 u68 68) u83 83),Z2196,Z2196⟩,⟨Z3382,(R Z7258 u31 31),Z3382,Z3382⟩,Z4782⟩⟩,⟨⟨⟨Z88,(R Z4935 u14 14),Z88,Z88⟩,⟨(R Z1339 u82 82),(R (R Z5562 u45 45) u93 93),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2625,(R (R Z6360 u82 82) u88 88),Z2625,Z2625⟩,Z3754⟩,⟨⟨(R u1 Z396 1),(R Z5207 u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u42 Z1714 42),(R (R Z5661 u38 38) u102 102),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨Z2848,(R Z6600 u31 31),Z2848,Z2848⟩,Z4030⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z5312 u127 127),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨(R u7 Z1995 7),Z5812,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6866 u68 68),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4541 u38 38) u102 102)⟩,⟨⟨Z1049,(R Z5442 u127 127),Z1049,Z1049⟩,⟨(R u42 Z2244 42),(R Z6026 u68 68),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3470,(R (R Z7437 u80 80) u88 88),Z3470,Z3470⟩,(R Z4812 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4966 u14 14) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u92 Z1430 92),(R (R Z5583 u93 93) u127 127),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u116 Z2697 116),(R (R Z6406 u83 83) u88 88),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3823⟩,⟨⟨(R u42 Z456 42),(R Z5232 u93 93),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1782,Z5699,Z1782,Z1782⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6672,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4224 u45 45)⟩,⟨⟨(R u7 Z710 7),Z5343,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z2055 u48 48),(R (R Z5846 u48 48) u127 127),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R (R Z3234 u31 31) u61 61) u64 64),Z6895,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R (R Z3234 u31 31) u61 61) u64 64)⟩,(R Z4667 u48 48)⟩,⟨⟨(R (R Z1123 u82 82) u88 88),Z5478,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R Z2346 u110 110),(R Z6126 u88 88),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3522,(R (R Z7557 u82 82) u108 108),Z3522,Z3522⟩,Z4833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4871,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1198,(R Z5507 u127 127),Z1198,Z1198⟩,⟨(R (R (R Z2503 u80 80) u108 108) u110 110),Z6232,(R (R (R Z2503 u80 80) u108 108) u110 110),(R (R (R Z2503 u80 80) u108 108) u110 110)⟩,⟨Z3594,(R Z7705 u88 88),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5001 u14 14) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1600 u93 93),Z5623,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2761,Z6472,Z2761,Z2761⟩,Z3868⟩,⟨⟨Z515,(R (R Z5262 u38 38) u102 102),Z515,Z515⟩,⟨Z1831,(R (R (R Z5732 u38 38) u48 48) u102 102),Z1831,Z1831⟩,⟨(R u121 Z2959 121),(R Z6759 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4374 u93 93)⟩,⟨⟨(R u1 Z819 1),Z5384,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z2131 u106 106),(R Z5871 u127 127),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3333,(R Z7049 u108 108),Z3333,Z3333⟩,(R Z4738 u14 14)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4898,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1265 121),(R (R (R (R Z5534 u38 38) u45 45) u93 93) u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2548 121),(R (R Z6314 u31 31) u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3656,(R (R Z7787 u31 31) u108 108),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5040 u14 14) u48 48),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u1 Z1677 1),Z5647,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2828,(R Z6530 u88 88),Z2828,Z2828⟩,(R Z3974 u14 14)⟩,⟨⟨Z555,(R (R Z5297 u48 48) u127 127),Z555,Z555⟩,⟨(R Z1920 u102 102),(R (R (R Z5749 u38 38) u102 102) u127 127),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z3033 57),(R (R (R Z6835 u68 68) u88 88) u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4502⟩,⟨⟨Z932,(R Z5428 u93 93),Z932,Z932⟩,⟨Z2212,(R (R Z5994 u31 31) u68 68),Z2212,Z2212⟩,⟨Z3388,Z7273,Z3388,Z3388⟩,(R (R Z4788 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4945 u14 14) u48 48),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1363 u28 28) u31 31),(R (R Z5569 u48 48) u93 93),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2634 u52 52),(R Z6372 u82 82),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3776⟩,⟨⟨(R u1 Z405 1),Z5216,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u42 Z1732 42),Z5677,(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2855,(R Z6614 u108 108),Z2855,Z2855⟩,Z4041⟩,⟨⟨(R Z646 u93 93),Z5321,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u71 Z2010 71),(R Z5828 u45 45),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3195 126),(R (R Z6878 u68 68) u108 108),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4546 u38 38) u102 102)⟩,⟨⟨(R Z1073 u93 93),(R Z5453 u127 127),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2252,Z6040,Z2252,Z2252⟩,⟨Z3489,(R (R Z7464 u80 80) u108 108),Z3489,Z3489⟩,(R Z4820 u93 93)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R (R Z4972 u14 14) u48 48) u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R (R Z5587 u38 38) u102 102),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6418 u83 83),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z3827⟩,⟨⟨Z478,(R (R Z5236 u38 38) u102 102),Z478,Z478⟩,⟨Z1790,(R Z5704 u127 127),Z1790,Z1790⟩,⟨(R u116 Z2921 116),(R Z6698 u108 108),(R u116 Z2921 116),(R u116 Z2921 116)⟩,Z4239⟩,⟨⟨(R u7 Z723 7),Z5349,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2076,(R (R Z5851 u48 48) u127 127),Z2076,Z2076⟩,⟨(R u126 Z3304 126),Z6900,(R u126 Z3304 126),(R u126 Z3304 126)⟩,Z4683⟩,⟨⟨(R Z1127 u82 82),(R (R Z5487 u45 45) u127 127),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2420,(R Z6176 u80 80),Z2420,Z2420⟩,⟨Z3546,(R (R Z7604 u31 31) u83 83),Z3546,Z3546⟩,(R (R Z4838 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4847,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1139 7),Z5495,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2431,(R Z6198 u31 31),Z2431,Z2431⟩,⟨Z3566,(R Z7615 u83 83),Z3566,Z3566⟩⟩,⟨⟨(R Z297 u102 102),(R (R (R Z4980 u14 14) u38 38) u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1464,(R (R (R Z5600 u38 38) u45 45) u102 102),Z1464,Z1464⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6428 u83 83),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,Z3835⟩,⟨⟨(R Z491 u106 106),Z5245,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1814,(R (R Z5721 u38 38) u102 102),Z1814,Z1814⟩,⟨(R u57 Z2946 57),(R Z6724 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4311 u127 127)⟩,⟨⟨(R u71 Z749 71),(R Z5356 u48 48),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z2081,(R Z5859 u127 127),Z2081,Z2081⟩,⟨Z3318,(R (R Z6950 u31 31) u82 82),Z3318,Z3318⟩,Z4702⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4887 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1207 u20 20),(R Z5515 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u57 Z2512 57),(R Z6252 u88 88),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3616,(R (R Z7723 u88 88) u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5008 u14 14) u38 38) u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5630 u45 45),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2771,Z6492,Z2771,Z2771⟩,Z3883⟩,⟨⟨Z540,(R (R (R Z5267 u38 38) u102 102) u127 127),Z540,Z540⟩,⟨Z1845,(R (R (R (R Z5737 u38 38) u48 48) u102 102) u127 127),Z1845,Z1845⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R (R Z6789 u68 68) u80 80) u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4402 u93 93)⟩,⟨⟨(R u65 Z856 65),Z5405,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u46 (R u42 Z2147 42) 46),(R Z5964 u68 68),(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨Z3351,(R (R Z7141 u31 31) u108 108),Z3351,Z3351⟩,(R Z4770 u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4903 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1282 u93 93),(R (R (R Z5539 u38 38) u93 93) u102 102),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6332 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3689,(R Z7812 u108 108),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z343 7),(R Z5054 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1698 65),(R Z5652 u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2836,(R Z6576 u31 31),Z2836,Z2836⟩,(R (R Z4005 u38 38) u102 102)⟩,⟨⟨(R Z569 u28 28),(R Z5302 u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u7 Z1981 7),(R Z5796 u48 48),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3059 121),(R (R Z6855 u31 31) u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R Z4525 u38 38) u48 48) u102 102)⟩,⟨⟨(R Z942 u20 20),Z5434,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2235,(R Z6006 u68 68),Z2235,Z2235⟩,⟨Z3428,Z7337,Z3428,Z3428⟩,(R (R Z4802 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4955 u14 14) u38 38) u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1393 u83 83),(R Z5574 u93 93),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u116 Z2647 116),(R Z6384 u82 82),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3784⟩,⟨⟨(R u65 Z424 65),(R Z5221 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5686 u45 45) u127 127),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2874,(R Z6638 u108 108),Z2874,Z2874⟩,(R Z4111 u14 14)⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z5332 u45 45) u93 93),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R u71 Z2019 71),(R (R Z5834 u45 45) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3203 126),(R Z6887 u82 82),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4595 u48 48)⟩,⟨⟨Z1079,(R (R Z5459 u38 38) u102 102),Z1079,Z1079⟩,⟨Z2332,(R Z6060 u88 88),Z2332,Z2332⟩,⟨Z3501,(R (R (R Z7518 u82 82) u88 88) u108 108),Z3501,Z3501⟩,(R (R Z4825 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4853 u38 38) u102 102),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z1169 71),Z5499,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2440,Z6206,Z2440,Z2440⟩,⟨Z3574,(R (R Z7656 u31 31) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z308 7),(R Z4987 u14 14),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5604 u38 38) u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2735,(R Z6440 u83 83),Z2735,Z2735⟩,Z3859⟩,⟨⟨Z497,(R Z5251 u48 48),Z497,Z497⟩,⟨Z1819,(R (R (R (R Z5725 u38 38) u45 45) u48 48) u102 102),Z1819,Z1819⟩,⟨(R u121 Z2951 121),(R (R Z6739 u31 31) u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4327 u38 38) u102 102)⟩,⟨⟨(R Z779 u14 14),(R (R (R Z5366 u38 38) u48 48) u102 102),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z5863,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨Z3322,(R (R Z6983 u31 31) u88 88),Z3322,Z3322⟩,Z4722⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4891,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u57 Z1242 57),(R Z5519 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2521 57),Z6272,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3642,(R (R Z7772 u31 31) u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u71 Z330 71),(R Z5023 u14 14),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5640,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u126 Z2809 126),(R Z6506 u88 88),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3927⟩,⟨⟨Z545,(R Z5287 u45 45),Z545,Z545⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R (R Z5742 u38 38) u102 102) u127 127),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨(R u57 Z3020 57),(R (R Z6810 u68 68) u83 83),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4426 u38 38) u102 102)⟩,⟨⟨Z882,(R Z5416 u127 127),Z882,Z882⟩,⟨(R (R u42 Z2160 42) u58 58),(R (R Z5974 u68 68) u82 82),(R (R u42 Z2160 42) u58 58),(R (R u42 Z2160 42) u58 58)⟩,⟨Z3357,(R (R Z7211 u82 82) u108 108),Z3357,Z3357⟩,Z4778⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4929 u14 14) u45 45),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5558 u93 93) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u116 Z2598 116),(R Z6348 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3713,(R Z7843 u108 108),Z3713,Z3713⟩⟩,⟨⟨Z387,(R Z5200 u45 45),Z387,Z387⟩,⟨(R u65 Z1704 65),(R (R Z5658 u38 38) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2840,(R (R Z6586 u31 31) u108 108),Z2840,Z2840⟩,(R Z4022 u48 48)⟩,⟨⟨(R u92 Z575 92),(R Z5309 u127 127),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u7 Z1990 7),Z5807,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6862 u68 68),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R (R Z4531 u38 38) u102 102)⟩,⟨⟨Z1038,Z5439,Z1038,Z1038⟩,⟨(R Z2239 u108 108),(R (R Z6014 u68 68) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3446,(R (R Z7416 u80 80) u83 83),Z3446,Z3446⟩,Z4809⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4962 u14 14),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u92 Z1427 92),(R Z5579 u93 93),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u116 Z2693 116),(R Z6398 u82 82),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3805⟩,⟨⟨Z436,(R (R Z5227 u45 45) u93 93),Z436,Z436⟩,⟨Z1771,(R (R Z5692 u48 48) u127 127),Z1771,Z1771⟩,⟨Z2878,(R Z6658 u108 108),Z2878,Z2878⟩,(R Z4197 u93 93)⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R Z5339 u93 93) u127 127),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z2030,(R Z5839 u48 48),Z2030,Z2030⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6892 u31 31),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,(R Z4654 u48 48)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z5463 u38 38) u102 102) u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z2342 u110 110),(R Z6086 u108 108),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3517,(R (R Z7542 u82 82) u108 108),Z3517,Z3517⟩,(R Z4830 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4857 u38 38) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1191,Z5503,Z1191,Z1191⟩,⟨Z2488,(R Z6218 u108 108),Z2488,Z2488⟩,⟨Z3589,(R (R Z7698 u31 31) u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4995 u14 14) u48 48),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u126 Z1545 126),Z5619,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2746,(R Z6460 u31 31),Z2746,Z2746⟩,Z3863⟩,⟨⟨Z509,(R Z5257 u127 127),Z509,Z509⟩,⟨Z1825,(R (R (R Z5729 u38 38) u45 45) u102 102),Z1825,Z1825⟩,⟨(R u121 Z2956 121),(R (R Z6755 u31 31) u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4349⟩,⟨⟨Z811,(R (R Z5370 u38 38) u102 102),Z811,Z811⟩,⟨(R u121 Z2125 121),(R Z5868 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3326,(R (R Z7005 u31 31) u108 108),Z3326,Z3326⟩,(R Z4734 u14 14)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4895,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1251 57),(R Z5530 u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2542 121),(R Z6304 u80 80),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3649,(R Z7779 u31 31),Z3649,Z3649⟩⟩,⟨⟨Z334,(R (R (R Z5035 u14 14) u45 45) u127 127),Z334,Z334⟩,⟨(R u1 Z1663 1),Z5644,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2825,(R (R Z6518 u88 88) u108 108),Z2825,Z2825⟩,Z3963⟩,⟨⟨Z550,(R (R Z5291 u45 45) u127 127),Z550,Z550⟩,⟨Z1911,(R (R (R Z5746 u38 38) u102 102) u127 127),Z1911,Z1911⟩,⟨(R u57 Z3030 57),(R (R (R Z6830 u31 31) u68 68) u88 88),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4490⟩,⟨⟨(R Z887 u20 20),(R (R Z5423 u45 45) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2198,(R Z5984 u68 68),Z2198,Z2198⟩,⟨Z3384,(R (R Z7261 u31 31) u108 108),Z3384,Z3384⟩,(R Z4783 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4936 u14 14) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1341,(R (R Z5563 u45 45) u93 93),Z1341,Z1341⟩,⟨Z2626,(R (R Z6366 u31 31) u82 82),Z2626,Z2626⟩,Z3756⟩,⟨⟨(R u1 Z398 1),(R Z5208 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1715,(R (R (R Z5662 u38 38) u102 102) u127 127),Z1715,Z1715⟩,⟨Z2851,Z6602,Z2851,Z2851⟩,Z4033⟩,⟨⟨(R Z625 u45 45),Z5315,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u7 Z1996 7),(R Z5815 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u116 (R u92 Z3106 92) 116),(R (R Z6870 u68 68) u108 108),(R u116 (R u92 Z3106 92) 116),(R u116 (R u92 Z3106 92) 116)⟩,(R (R Z4542 u38 38) u102 102)⟩,⟨⟨Z1053,(R (R Z5443 u38 38) u102 102),Z1053,Z1053⟩,⟨(R u42 Z2245 42),(R Z6028 u68 68),(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3471,(R (R (R Z7440 u80 80) u88 88) u108 108),Z3471,Z3471⟩,(R (R (R Z4815 u38 38) u93 93) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4967 u14 14) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5584 u93 93),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u116 Z2698 116),(R (R Z6408 u83 83) u88 88),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3824⟩,⟨⟨(R u42 Z460 42),(R Z5233 u93 93),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨Z1787,(R Z5701 u127 127),Z1787,Z1787⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6674 u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4225 u48 48)⟩,⟨⟨(R u7 Z714 7),(R Z5344 u45 45),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z2061,(R Z5847 u48 48),Z2061,Z2061⟩,⟨(R (R (R Z3235 u31 31) u61 61) u64 64),Z6896,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩,Z4673⟩,⟨⟨(R (R Z1124 u82 82) u88 88),(R Z5480 u127 127),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2347,(R Z6134 u31 31),Z2347,Z2347⟩,⟨Z3524,(R (R (R Z7579 u31 31) u83 83) u88 88),Z3524,Z3524⟩,Z4834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4872,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1202,(R Z5508 u127 127),Z1202,Z1202⟩,⟨(R (R Z2504 u80 80) u110 110),(R Z6236 u80 80),(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,⟨Z3596,(R (R Z7708 u88 88) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z5004 u14 14) u38 38) u45 45) u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5626 u45 45),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2766,Z6476,Z2766,Z2766⟩,Z3875⟩,⟨⟨Z517,(R (R Z5263 u38 38) u102 102),Z517,Z517⟩,⟨Z1833,(R (R (R Z5733 u38 38) u48 48) u102 102),Z1833,Z1833⟩,⟨(R u121 Z2961 121),(R (R Z6760 u68 68) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4379 u38 38) u93 93) u102 102)⟩,⟨⟨(R u1 Z823 1),(R Z5391 u45 45),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u46 (R u42 Z2137 42) 46),(R Z5872 u127 127),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨Z3335,(R Z7075 u80 80),Z3335,Z3335⟩,(R (R (R Z4740 u14 14) u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4899,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1270 121),(R (R (R (R Z5535 u38 38) u48 48) u93 93) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2550 121),(R (R Z6316 u31 31) u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3663,(R (R Z7793 u31 31) u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5046 u14 14) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1689 65),Z5648,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2830,(R Z6532 u88 88),Z2830,Z2830⟩,Z3983⟩,⟨⟨Z557,Z5298,Z557,Z557⟩,⟨(R Z1921 u102 102),(R (R Z5750 u38 38) u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u57 Z3034 57),(R (R Z6848 u31 31) u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4506⟩,⟨⟨Z935,(R Z5429 u93 93),Z935,Z935⟩,⟨Z2213,(R (R Z5996 u31 31) u68 68),Z2213,Z2213⟩,⟨Z3390,(R Z7274 u108 108),Z3390,Z3390⟩,Z4794⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4950 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5570 u48 48) u93 93),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2635 u52 52),(R Z6374 u82 82),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3778⟩,⟨⟨(R u65 Z415 65),Z5217,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5678,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2863,Z6626,Z2863,Z2863⟩,Z4042⟩,⟨⟨(R Z649 u93 93),Z5325,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u71 Z2012 71),(R Z5829 u45 45),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 Z3197 126),(R (R Z6880 u68 68) u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4547 u38 38) u102 102)⟩,⟨⟨(R Z1074 u93 93),(R (R Z5455 u38 38) u102 102),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u42 Z2256 42),(R Z6044 u80 80),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨Z3491,(R (R Z7470 u80 80) u108 108),Z3491,Z3491⟩,(R Z4821 u93 93)⟩⟩,⟨⟨⟨Z287,(R (R Z4973 u14 14) u93 93),Z287,Z287⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5589,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6420 u83 83),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3828⟩,⟨⟨Z483,(R Z5239 u45 45),Z483,Z483⟩,⟨Z1791,(R Z5706 u127 127),Z1791,Z1791⟩,⟨(R Z2928 u88 88),Z6708,(R Z2928 u88 88),(R Z2928 u88 88)⟩,(R Z4249 u127 127)⟩,⟨⟨(R u71 Z742 71),(R Z5351 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z2077 u102 102),(R (R Z5852 u48 48) u127 127),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u126 Z3305 126),(R Z6913 u108 108),(R u126 Z3305 126),(R u126 Z3305 126)⟩,Z4694⟩,⟨⟨(R (R Z1128 u82 82) u88 88),(R Z5491 u48 48),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z6180 u82 82),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3547,(R Z7605 u83 83),Z3547,Z3547⟩,Z4840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24007 ok24007)
