import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s20492 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412535047308448284716) (lf 155653) (lf 155653)) (node (lf 30239992635415) (lf 1117019159478976570) (lf 30239992635415) (lf 30239992635415)) (node (lf 131957302001836) (lf 138000118562858) (lf 131957302001836) (lf 131957302001836)) (lf 98964502642695)) (node (node (lf 5436219409) (lf 1080958476085968940) (lf 5436219409) (lf 5436219409)) (node (lf 15235342531) (lf 1008916274136842312) (lf 15235342531) (lf 15235342531)) (node (lf 2105593) (lf 101165002637332) (lf 2105593) (lf 2105593)) (lf 8855211858086892765208)) (node (node (lf 3422871587) (lf 1008905281033994292) (lf 3422871587) (lf 3422871587)) (node (lf 1712209) (lf 1117019159478976588) (lf 1712209) (lf 1712209)) (lf 3178789) (lf 8486529178191163850776)) (node (node (lf 10994736881380117200906) (lf 1026920777712959542) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 52232909938767) (lf 126452293779558) (lf 52232909938767) (lf 52232909938767)) (lf 3211615) (lf 900805692481929244))) (node (node (node (lf 2483101701) (lf 864785691555921964) (lf 2483101701) (lf 2483101701)) (node (lf 16711622839) (lf 9150485886046581620800) (lf 16711622839) (lf 16711622839)) (node (lf 1974385) (lf 138001997447238) (lf 1974385) (lf 1974385)) (lf 1026926274868150283)) (node (node (lf 10537345173) (lf 900818886352912436) (lf 10537345173) (lf 10537345173)) (node (lf 98531217785703672605851654) (lf 1026930672914874440) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17249018049) (lf 114354578604054) (lf 17249018049) (lf 17249018049)) (lf 8855256894083166552088)) (node (node (lf 10773132750418740527108) (lf 7379562420672666271798) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5839151171) (lf 8855446079352376918102) (lf 5839151171) (lf 5839151171)) (lf 3178801) (lf 8412490002516081475612)) (node (node (lf 6936768500368374268044) (lf 1008911876090232890) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7181459523) (lf 1130534357481406472) (lf 7181459523) (lf 7181459523)) (lf 3457387) (lf 1080949679992700956))) (node (node (node (lf 73735) (lf 900814491930394668) (lf 73735) (lf 73735)) (node (lf 12953559197) (lf 9150548936441364922432) (lf 12953559197) (lf 12953559197)) (node (lf 679987) (lf 6272631650169745866760) (lf 679987) (lf 679987)) (lf 123151745499147)) (node (node (lf 153933305774088) (lf 864790091615698996) (lf 153933305774088) (lf 153933305774088)) (node (lf 13490512069) (lf 1035937873914544200) (lf 13490512069) (lf 13490512069)) (node (lf 3383707) (lf 1071957877524906022) (lf 3383707) (lf 3383707)) (lf 864774698452910104)) (node (node (lf 125906229502117) (lf 8855337975369133785142) (lf 125906229502117) (lf 125906229502117)) (node (lf 135254360342726) (lf 123152416637018) (lf 135254360342726) (lf 135254360342726)) (lf 3522875) (lf 7379517370382741323804)) (node (node (lf 16174686381) (lf 117653516156986) (lf 16174686381) (lf 16174686381)) (node (lf 1062975421309026468) (lf 16845094934) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3473785) (lf 85770363420700))) (node (node (node (lf 80999653353768227677749252) (lf 94565114265644) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12953559217) (lf 1026926275271098432) (lf 12953559217) (lf 12953559217)) (node (lf 8121147447) (lf 792710503452557324) (lf 8121147447) (lf 8121147447)) (lf 702645109854011416)) (node (node (lf 12684861581) (lf 98963160662068) (lf 12684861581) (lf 12684861581)) (node (lf 5436448843) (lf 126450683035724) (lf 5436448843) (lf 5436448843)) (node (lf 3293455) (lf 936856486981271620) (lf 3293455) (lf 3293455)) (lf 83569997873176)) (node (node (lf 1450151) (lf 9150548930943806783542) (lf 1450151) (lf 1450151)) (node (lf 6376087579) (lf 131949851967578) (lf 6376087579) (lf 6376087579)) (lf 3293511) (lf 1026906483658801180)) (node (node (lf 1482805) (lf 7114276922) (lf 1482805) (lf 1482805)) (node (lf 1892553) (lf 138001058660388) (lf 1892553) (lf 1892553)) (lf 1116978477548142599) (lf 1116978477951549468)))) (node (node (node (node (lf 286731) (lf 819749698637578284) (lf 286731) (lf 286731)) (node (lf 11437512784544503578646) (lf 8456585274) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 62129856929871) (lf 138000521052208) (lf 62129856929871) (lf 62129856929871)) (lf 1026920777309929483)) (node (node (lf 1812127763) (lf 1116987274044571692) (lf 1812127763) (lf 1812127763)) (node (lf 55530505150531) (lf 1080973869248512072) (lf 55530505150531) (lf 55530505150531)) (node (lf 2056381) (lf 101166210138134) (lf 2056381) (lf 2056381)) (lf 810731500911099928)) (node (node (lf 12013854883) (lf 864791188308705334) (lf 12013854883) (lf 12013854883)) (node (lf 62127843418185) (lf 8456585292) (lf 62127843418185) (lf 62127843418185)) (lf 3309861) (lf 8855473066865280729112)) (node (node (lf 1400994) (lf 8855473083357955145782) (lf 1400994) (lf 1400994)) (node (lf 12913153249393756520526) (lf 131949851967594) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3514795) (lf 8412616103305648078876))) (node (node (node (lf 4630618117) (lf 8412580083304722071596) (lf 4630618117) (lf 4630618117)) (node (lf 12416622745) (lf 1008911876090331200) (lf 12416622745) (lf 12416622745)) (node (lf 202317723467824) (lf 138002668585034) (lf 202317723467824) (lf 202317723467824)) (lf 1080969471201902603)) (node (node (lf 12147990677) (lf 1008905279020417076) (lf 12147990677) (lf 12147990677)) (node (lf 1035945575462789314) (lf 1117002666804461640) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1157561459784024256) (lf 114361557975066) (lf 1157561459784024256) (lf 1157561459784024256)) (lf 83567984459800)) (node (node (lf 11611185315) (lf 8265006136212335362102) (lf 11611185315) (lf 11611185315)) (node (lf 1728659) (lf 1026938371241181270) (lf 1728659) (lf 1728659)) (lf 3391797) (lf 6715425576528734748700)) (node (node (lf 8707709974640019669132) (lf 1116998268757737530) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15504007331) (lf 1130496974353940492) (lf 15504007331) (lf 15504007331)) (lf 3408241) (lf 8265105201110486532124))) (node (node (node (lf 1122313) (lf 1026915279751970860) (lf 1122313) (lf 1122313)) (node (lf 35738356244535) (lf 1035933474257322048) (lf 35738356244535) (lf 35738356244535)) (node (lf 2023635) (lf 101164197068808) (lf 2023635) (lf 2023635)) (lf 8456454151)) (node (node (lf 1253513) (lf 7896107282434980642868) (lf 1253513) (lf 1253513)) (node (lf 14027399365) (lf 1080973870188331080) (lf 14027399365) (lf 14027399365)) (node (lf 3260681) (lf 936849888971980842) (lf 3260681) (lf 3260681)) (lf 900803494398197784)) (node (node (lf 56628540137507) (lf 100061598548022) (lf 56628540137507) (lf 56628540137507)) (node (lf 1761433) (lf 125351439925338) (lf 1761433) (lf 1761433)) (lf 3350935) (lf 8264961085922410414108)) (node (node (lf 3691421747) (lf 126450682921018) (lf 3691421747) (lf 3691421747)) (node (lf 13208400242012121219110) (lf 138000118136858) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3219847) (lf 8855446047466539712540))) (node (node (node (lf 94568470126724) (lf 8412724198492798189612) (lf 94568470126724) (lf 94568470126724)) (node (lf 1153027620096901296) (lf 1035933474525855808) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7986798679) (lf 828753600296828940) (lf 7986798679) (lf 7986798679)) (lf 8486204919017992585240)) (node (node (lf 1843357) (lf 8265105214304626065460) (lf 1843357) (lf 1843357)) (node (lf 5436448837) (lf 8456454220) (lf 5436448837) (lf 5436448837)) (node (lf 3162391) (lf 108863999950918) (lf 3162391) (lf 3162391)) (lf 963853889181499416)) (node (node (lf 1450149) (lf 1035927976699183158) (lf 1450149) (lf 1450149)) (node (lf 52232909840411) (lf 8855473106447699329120) (lf 52232909840411) (lf 52232909840411)) (lf 3162443) (lf 1116978477548388380)) (node (node (lf 1387137825643986964) (lf 1026943867054456890) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 2040049) (lf 1130500274633703462) (lf 2040049) (lf 2040049)) (lf 94561892663307) (lf 7379508371979579588652)))) (node (node (node (node (lf 1597573) (lf 963864884029112364) (lf 1597573) (lf 1597573)) (node (lf 135252279746738) (lf 900825483691229248) (lf 135252279746738) (lf 135252279746738)) (node (lf 61030076833871) (lf 16845832266) (lf 61030076833871) (lf 61030076833871)) (lf 100064014286859)) (node (node (lf 29139004497941) (lf 819754093328646196) (lf 29139004497941) (lf 29139004497941)) (node (lf 13490495683) (lf 8265105225299742343240) (lf 13490495683) (lf 13490495683)) (node (lf 140754267504828) (lf 108863999754262) (lf 140754267504828) (lf 140754267504828)) (lf 8486313005409049673752)) (node (node (lf 8338730055520019054755) (lf 100061598400566) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 62128917192721) (lf 1026938369496268886) (lf 62128917192721) (lf 62128917192721)) (lf 3260711) (lf 9150666008041444212760)) (node (node (lf 24741897609229) (lf 100064014712886) (lf 24741897609229) (lf 24741897609229)) (node (lf 6510338129) (lf 137997836304392) (lf 6510338129) (lf 6510338129)) (lf 3457381) (lf 9150485866255372320796))) (node (node (node (lf 10000343173) (lf 9150449846254446313516) (lf 10000343173) (lf 10000343173)) (node (lf 9150449853405433594008) (lf 1080969471202000960) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 16175177905) (lf 1130534362313244752) (lf 16175177905) (lf 16175177905)) (lf 6040420359)) (node (node (lf 47832446984211) (lf 98964502691892) (lf 47832446984211) (lf 47832446984211)) (node (lf 44535120453701) (lf 1008916274808094792) (lf 44535120453701) (lf 44535120453701)) (node (lf 3227907) (lf 1071957877390688292) (lf 3227907) (lf 3227907)) (lf 83569997725720)) (node (node (lf 125906229436579) (lf 8855301946572114755638) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613973) (lf 1080981565830152278) (lf 1613973) (lf 1613973)) (lf 3359031) (lf 810733699934355484)) (node (node (lf 62126769446957) (lf 109957203165242) (lf 62126769446957) (lf 62126769446957)) (node (lf 195719848542276) (lf 16844537878) (lf 195719848542276) (lf 195719848542276)) (lf 3539313) (lf 8855401011470265925660))) (node (node (node (lf 9740205138888510980100) (lf 94566456328236) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1432213955031851062) (lf 105561572720704) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 1859795) (lf 101164197330952) (lf 1859795) (lf 1859795)) (lf 1080989262411497483)) (node (node (lf 10404224881745549475850) (lf 8486403092794760036404) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 1712329) (lf 1026938369496236108) (lf 1712329) (lf 1712329)) (node (lf 3244301) (lf 1071953475719905328) (lf 3244301) (lf 3244301)) (lf 8855337958876459368472)) (node (node (lf 12282290339) (lf 100062672289846) (lf 12282290339) (lf 12282290339)) (node (lf 2040033) (lf 126450951569498) (lf 2040033) (lf 2040033)) (lf 3473729) (lf 8855256896282189807644)) (node (node (lf 3959873587) (lf 8456339514) (lf 3959873587) (lf 3959873587)) (node (lf 16040911015) (lf 138001997414426) (lf 16040911015) (lf 16040911015)) (lf 3408255) (lf 1026906484061798428))) (node (node (node (lf 94568470126724) (lf 1026915280154820652) (lf 94568470126724) (lf 94568470126724)) (node (lf 5570601027) (lf 1080969471202246720) (lf 5570601027) (lf 5570601027)) (node (lf 16577781975) (lf 891813890684928012) (lf 16577781975) (lf 16577781975)) (lf 7379472332187444281368)) (node (node (lf 15101075613) (lf 1026919677798596660) (lf 15101075613) (lf 15101075613)) (node (lf 6376005711) (lf 1080987063388209228) (lf 6376005711) (lf 6376005711)) (node (lf 3293463) (lf 114361558089808) (lf 3293463) (lf 3293463)) (lf 1008889885857890328)) (node (node (lf 1450121) (lf 100064014581814) (lf 1450121) (lf 1450121)) (node (lf 794701) (lf 1080987064327864416) (lf 794701) (lf 794701)) (lf 3178833) (lf 7896071240443822080028)) (node (node (lf 103916265447573) (lf 123153758814266) (lf 103916265447573) (lf 103916265447573)) (node (lf 61030076604459) (lf 137999850127398) (lf 61030076604459) (lf 61030076604459)) (lf 819754091852234763) (lf 8486313016404165951532)))) (node (node (node (node (lf 106663500726404) (lf 1080958476085575724) (lf 106663500726404) (lf 106663500726404)) (node (lf 106115288719541) (lf 8412616123096857378880) (lf 106115288719541) (lf 106115288719541)) (node (lf 16108085478) (lf 16844931134) (lf 16108085478) (lf 16108085478)) (lf 125351036928011)) (node (node (lf 99516339626131) (lf 8486322028001467220020) (lf 99516339626131) (lf 99516339626131)) (node (lf 1026930679425286276) (lf 8855401035659521736776) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1720444884563509310) (lf 107756703432726) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 7379517368183718068248)) (node (node (lf 29140078338053) (lf 100062672142390) (lf 29140078338053) (lf 29140078338053)) (node (lf 15034097864) (lf 1117010363385856086) (lf 15034097864) (lf 15034097864)) (lf 3244331) (lf 774704902915325980)) (node (node (lf 97318390292645) (lf 900825483422728250) (lf 97318390292645) (lf 97318390292645)) (node (lf 7181475939) (lf 138001058430984) (lf 7181475939) (lf 7181475939)) (lf 3424615) (lf 1008892084881031196))) (node (node (node (lf 11074117765) (lf 900814489514475564) (lf 11074117765) (lf 11074117765)) (node (lf 1414164371814563866) (lf 8412679173491640680512) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 974947) (lf 6493884492663606050824) (lf 974947) (lf 974947)) (lf 125351037075467)) (node (node (lf 1253401) (lf 864790090541957172) (lf 1253401) (lf 1253401)) (node (lf 1477224663142154308) (lf 9150611991234194735176) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 3449251) (lf 891813892429758502) (lf 3449251) (lf 3449251)) (lf 7379562404179991855128)) (node (node (lf 12148056197) (lf 8265042165009354391606) (lf 12148056197) (lf 12148056197)) (node (lf 12618104422856248672326) (lf 1080981566769725526) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3359035) (lf 8486313007608072929308)) (node (node (lf 1369155862660481040) (lf 109958276907066) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 15369789637) (lf 16844832790) (lf 15369789637) (lf 15369789637)) (lf 3375481) (lf 1035913683048022044))) (node (node (node (lf 221195) (lf 963864885371519020) (lf 221195) (lf 221195)) (node (lf 175926223028272) (lf 8855446067257749012544) (lf 175926223028272) (lf 175926223028272)) (node (lf 2023543) (lf 936823494652968968) (lf 2023543) (lf 2023543)) (lf 136347898544135)) (node (node (lf 15944730714125) (lf 98962086920244) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829979623499) (lf 1117010363385823308) (lf 58829979623499) (lf 58829979623499)) (node (lf 3162383) (lf 12348801086) (lf 3162383) (lf 3162383)) (lf 83568924131352)) (node (node (lf 12416508069) (lf 8412679167994082541622) (lf 12416508069) (lf 12416508069)) (node (lf 2039961) (lf 131948912394330) (lf 2039961) (lf 2039961)) (lf 3195205) (lf 85767007715356)) (node (node (lf 12148170899) (lf 1080981565829988410) (lf 12148170899) (lf 12148170899)) (node (lf 9076870067985174806694) (lf 138004682096666) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 83566776221703) (lf 1080949679992946716))) (node (node (node (lf 3288473613) (lf 1035922479409578028) (lf 3288473613) (lf 3288473613)) (node (lf 13356277955) (lf 1080969472141819968) (lf 13356277955) (lf 13356277955)) (node (lf 25233924214) (lf 828753600833699860) (lf 25233924214) (lf 25233924214)) (lf 8264916047727113371672)) (node (node (lf 2617548835) (lf 98964502954036) (lf 2617548835) (lf 2617548835)) (node (lf 7449731147) (lf 1080989262411497548) (lf 7449731147) (lf 7449731147)) (node (lf 3244315) (lf 936856480001851454) (lf 3244315) (lf 3244315)) (lf 83571340165144)) (node (node (lf 32438613270563) (lf 8855446061760190873654) (lf 32438613270563) (lf 32438613270563)) (node (lf 53332690034775) (lf 9150666049822886068324) (lf 53332690034775) (lf 53332690034775)) (lf 3490135) (lf 8486367050803601473564)) (node (node (lf 828761849185206420) (lf 1117018059967332410) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1630361895557480490) (lf 138000118300714) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 963869282075574279) (lf 7379517379178834346028))))) (node (node (node (node (node (lf 286725) (lf 819749697295401004) (lf 286725) (lf 286725)) (node (lf 34638307581975) (lf 126452293746746) (lf 34638307581975) (lf 34638307581975)) (node (lf 1957999) (lf 1130534359763107882) (lf 1957999) (lf 1957999)) (lf 98964502642699)) (node (node (lf 1543675923) (lf 94566456573996) (lf 1543675923) (lf 1543675923)) (node (lf 1017928977795809475) (lf 1026930672914759752) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 2039993) (lf 93461307146262) (lf 2039993) (lf 2039993)) (lf 9150359763266782461976)) (node (node (lf 11476967587) (lf 8486529193584326639668) (lf 11476967587) (lf 11476967587)) (node (lf 62127843434573) (lf 126452293746764) (lf 62127843434573) (lf 62127843434573)) (lf 3195173) (lf 1026904285038542872)) (node (node (lf 11544125602) (lf 8855464076158700388406) (lf 11544125602) (lf 11544125602)) (node (lf 69825364451415) (lf 9150666050922397696102) (lf 69825364451415) (lf 69825364451415)) (lf 3244383) (lf 7896107269240841109532))) (node (node (node (lf 4630585349) (lf 7896071249239915102252) (lf 4630585349) (lf 4630585349)) (node (lf 12953526453) (lf 900825487046672448) (lf 12953526453) (lf 12953526453)) (node (lf 62129856716849) (lf 1130517868967493702) (lf 62129856716849) (lf 62129856716849)) (lf 1035933474257109003)) (node (node (lf 12147957909) (lf 98961147248692) (lf 12147957909) (lf 12147957909)) (node (lf 127008023044291) (lf 1035937872303833160) (lf 127008023044291) (lf 127008023044291)) (node (lf 17248952545) (lf 101166210138138) (lf 17248952545) (lf 17248952545)) (lf 9150404799263056248856)) (node (node (lf 10773348927599370608674) (lf 864791189114060854) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5839151123) (lf 8486529212276024311894) (lf 5839151123) (lf 5839151123)) (lf 3211569) (lf 8486276978811053899804)) (node (node (lf 8707709976289488486564) (lf 1026926274868150330) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15369789635) (lf 137998104707084) (lf 15369789635) (lf 15369789635)) (lf 3244399) (lf 1116978477548535836))) (node (node (node (lf 188423) (lf 963864884029259820) (lf 188423) (lf 188423)) (node (lf 12685058221) (lf 963875881829974080) (lf 12685058221) (lf 12685058221)) (node (lf 1666396739890462770) (lf 6493992579054663139336) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 125351037190155)) (node (node (lf 10268876937) (lf 8855301945472603127860) (lf 10268876937) (lf 10268876937)) (node (lf 14027399367) (lf 1080973869248757832) (lf 14027399367) (lf 14027399367)) (node (lf 3178761) (lf 1071947978161766438) (lf 3178761) (lf 3178761)) (lf 9150449835259330035736)) (node (node (lf 125906229436549) (lf 9150485880549023481910) (lf 125906229436549) (lf 125906229436549)) (node (lf 1843415) (lf 1080987063388209242) (lf 1843415) (lf 1843415)) (lf 3244351) (lf 819740899189112860)) (node (node (lf 132504104607917) (lf 6040420410) (lf 132504104607917) (lf 132504104607917)) (node (lf 1892455) (lf 138004682096662) (lf 1892455) (lf 1892455)) (lf 3506553) (lf 8412724189696705167388))) (node (node (node (lf 81000833945388945089052676) (lf 1080958476085837868) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953526449) (lf 8855464081656258527296) (lf 12953526449) (lf 12953526449)) (node (lf 8523800679) (lf 882782497342144524) (lf 8523800679) (lf 8523800679)) (lf 702645110793535512)) (node (node (lf 103364630315148) (lf 1080962874132234292) (lf 103364630315148) (lf 103364630315148)) (node (lf 44535388921869) (lf 7114276940) (lf 44535388921869) (lf 44535388921869)) (node (lf 3178773) (lf 107764488323140) (lf 3178773) (lf 3178773)) (lf 1080947480969445400)) (node (node (lf 12416508041) (lf 963870384271835190) (lf 12416508041) (lf 12416508041)) (node (lf 6107586635) (lf 136347898544218) (lf 6107586635) (lf 6107586635)) (lf 3342663) (lf 1035913683047759900)) (node (node (lf 29140480991253) (lf 131948912263226) (lf 29140480991253) (lf 29140480991253)) (node (lf 1974501) (lf 137999715647524) (lf 1974501) (lf 1974501)) (lf 1116978477548142603) (lf 6715425585324827770924)))) (node (node (node (node (lf 286739) (lf 864785690750566444) (lf 286739) (lf 286739)) (node (lf 11437512780695877238806) (lf 1117024657037197370) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69826572574823) (lf 138000521216048) (lf 69826572574823) (lf 69826572574823)) (lf 100062672109575)) (node (node (lf 5570256915) (lf 819754092120686644) (lf 5570256915) (lf 5570256915)) (node (lf 55530505183301) (lf 1117002666804346952) (lf 55530505183301) (lf 55530505183301)) (node (lf 2105581) (lf 792726996127137814) (lf 2105581) (lf 2105581)) (lf 7896017195049270280216)) (node (node (lf 15235080355) (lf 900819985864540214) (lf 15235080355) (lf 15235080355)) (node (lf 44535388905489) (lf 131949851967564) (lf 44535388905489) (lf 44535388905489)) (lf 3162407) (lf 1035911485635477528)) (node (node (lf 1417261) (lf 9150620988537844842550) (lf 1417261) (lf 1417261)) (node (lf 12913288357932669026382) (lf 136347898544234) (lf 12913288357932669026382) (lf 12913288357932669026382)) (lf 3375461) (lf 8486403079600620503068))) (node (node (node (lf 2483200005) (lf 8486367059599694495788) (lf 2483200005) (lf 2483200005)) (node (lf 16711622837) (lf 1026926274868248640) (lf 16711622837) (lf 16711622837)) (node (lf 16175194289) (lf 16845094986) (lf 16175194289) (lf 16175194289)) (lf 105561572507655)) (node (node (lf 12147925125) (lf 1026919677798334516) (lf 12147925125) (lf 12147925125)) (node (lf 126458200129735) (lf 109959619231816) (lf 126458200129735) (lf 126458200129735)) (node (lf 3162371) (lf 828753601907441700) (lf 3162371) (lf 3162371)) (lf 963853888912834584)) (node (node (lf 12148056227) (lf 8412580088802280210486) (lf 12148056227) (lf 12148056227)) (node (lf 14430134467) (lf 1035945569153761366) (lf 14430134467) (lf 14430134467)) (lf 3424565) (lf 810733698726395932)) (node (node (lf 8707709976289488437388) (lf 105561572507706) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1035953273856082082) (lf 137998105034764) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3441009) (lf 8412679153700431380508))) (node (node (node (lf 40133852274697) (lf 1035922479140929580) (lf 40133852274697) (lf 40133852274697)) (node (lf 69823350956091) (lf 105560230543424) (lf 69823350956091) (lf 69823350956091)) (node (lf 2023603) (lf 882806691161735176) (lf 2023603) (lf 2023603)) (lf 1035951066443415563)) (node (node (lf 1515673) (lf 900818887560986676) (lf 1515673) (lf 1515673)) (node (lf 114912455598217) (lf 1117002667207360584) (lf 114912455598217) (lf 114912455598217)) (node (lf 3293449) (lf 101166479032362) (lf 3293449) (lf 3293449)) (lf 8265042148516679974936)) (node (node (lf 1324087979878400006) (lf 1008906378532192310) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 15101255881) (lf 1080989262411497562) (lf 15101255881) (lf 15101255881)) (lf 3375425) (lf 8412535038512355262492)) (node (node (lf 3959857203) (lf 7114162234) (lf 3959857203) (lf 3959857203)) (node (lf 13208400238163494748198) (lf 138000520839194) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3416479) (lf 9150593952646429409308))) (node (node (node (lf 10470137988) (lf 8855446056262632734764) (lf 10470137988) (lf 10470137988)) (node (lf 1597507) (lf 8855473088855513284672) (lf 1597507) (lf 1597507)) (node (lf 7986798647) (lf 828755799320117260) (lf 7986798647) (lf 7986798647)) (lf 702645111867277336)) (node (node (lf 1843353) (lf 8412679166894570913844) (lf 1843353) (lf 1843353)) (node (lf 44535388872717) (lf 1026943867054456908) (lf 44535388872717) (lf 44535388872717)) (node (lf 3211543) (lf 1071965575314260038) (lf 3211543) (lf 3211543)) (lf 8265105198911463276568)) (node (node (lf 1515685) (lf 100062672404534) (lf 1515685) (lf 1515685)) (node (lf 794715) (lf 9150621011627589025888) (lf 794715) (lf 794715)) (lf 3195211) (lf 85770363158556)) (node (node (lf 169328347742228) (lf 123152416636986) (lf 169328347742228) (lf 169328347742228)) (node (lf 1974473) (lf 138001058676774) (lf 1974473) (lf 1974473)) (lf 94566456066055) (lf 810742496027377708)))) (node (node (node (node (lf 1335443) (lf 94564040261676) (lf 1335443) (lf 1335443)) (node (lf 1107986675685277862) (lf 7896107289032050409536) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 69826438324303) (lf 16845832286) (lf 69826438324303) (lf 69826438324303)) (lf 105557411708939)) (node (node (lf 29138736029701) (lf 7896026217641687826484) (lf 29138736029701) (lf 29138736029701)) (node (lf 15369543875) (lf 8412679177889687191624) (lf 15369543875) (lf 15369543875)) (node (lf 69826438225983) (lf 114361557975062) (lf 69826438225983) (lf 69826438225983)) (lf 8855247886883911794712)) (node (node (lf 1351717) (lf 1008906378532044854) (lf 1351717) (lf 1351717)) (node (lf 101553310987325458780586000) (lf 1035945568885227606) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3309863) (lf 1080947481909264408)) (node (node (lf 26941055082509) (lf 9150666024534118629430) (lf 26941055082509) (lf 26941055082509)) (node (lf 1843409) (lf 1130493675550572552) (lf 1843409) (lf 1843409)) (lf 3506533) (lf 900805695837372444))) (node (node (node (lf 11074084997) (lf 864785694911365164) (lf 11074084997) (lf 11074084997)) (node (lf 34638576050203) (lf 1116998268757835840) (lf 34638576050203) (lf 34638576050203)) (node (lf 17248952529) (lf 138004682096734) (lf 17248952529) (lf 17248952529)) (lf 6040420363)) (node (node (lf 10256632912558071889926) (lf 7379562419573154644020) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 40136939708425) (lf 8855446071655795523656) (lf 40136939708425) (lf 40136939708425)) (node (lf 3260675) (lf 1071946878650138660) (lf 3260675) (lf 3260675)) (lf 1080947480969297944)) (node (node (lf 12148121765) (lf 9150449851752004452406) (lf 12148121765) (lf 12148121765)) (node (lf 14094467220) (lf 1117010363385987158) (lf 14094467220) (lf 14094467220)) (lf 3424567) (lf 7896017197248293535772)) (node (node (lf 62125695672337) (lf 1008916274136809530) (lf 62125695672337) (lf 62125695672337)) (node (lf 195719848542244) (lf 137999849668630) (lf 195719848542244) (lf 195719848542244)) (lf 3359091) (lf 963856090620674076))) (node (node (node (lf 9740205143286557491204) (lf 963864884297777196) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1432213954964701238) (lf 8412724209487914467392) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 1859763) (lf 1071957875511640072) (lf 1859763) (lf 1859763)) (lf 125352782102539)) (node (node (lf 10404368996933625331722) (lf 9150485879449511854132) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 14027399305) (lf 1035945568885194828) (lf 14027399305) (lf 14027399305)) (node (lf 3260685) (lf 107764488110142) (lf 3260685) (lf 3260685)) (lf 9150485864056349065240)) (node (node (lf 15503646887) (lf 1080963973643862070) (lf 15503646887) (lf 15503646887)) (node (lf 1843353) (lf 1080990361923141722) (lf 1843353) (lf 1843353)) (lf 3522881) (lf 9150404801462079504412)) (node (node (lf 3959840787) (lf 117653784674362) (lf 3959840787) (lf 3959840787)) (node (lf 16577781959) (lf 16844931098) (lf 16577781959) (lf 16577781959)) (lf 3441023) (lf 9150611967044938924060))) (node (node (node (lf 647185) (lf 8855464070661142249516) (lf 647185) (lf 647185)) (node (lf 5033746499) (lf 1116998268758081600) (lf 5033746499) (lf 5033746499)) (node (lf 16577781943) (lf 101164465602572) (lf 16577781943) (lf 16577781943)) (lf 774702703892070424)) (node (node (lf 15101075609) (lf 98963160776756) (lf 15101075609) (lf 15101075609)) (node (lf 7449747535) (lf 1117015860944044108) (lf 7449747535) (lf 7449747535)) (node (lf 3326231) (lf 1071971072872398928) (lf 3326231) (lf 3326231)) (lf 83569997987864)) (node (node (lf 1515657) (lf 8412724203990356328502) (lf 1515657) (lf 1515657)) (node (lf 794653) (lf 9150621013826612281444) (lf 794653) (lf 794653)) (lf 3244369) (lf 864776896402423836)) (node (node (lf 103915996881045) (lf 1035953265466703930) (lf 103915996881045) (lf 103915996881045)) (node (lf 1630363545429098570) (lf 1130534359494672422) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 98959939239947) (lf 810742499382820908)))) (node (node (node (node (lf 1089541) (lf 1116987273641410604) (lf 1089541) (lf 1089541)) (node (lf 12416639157) (lf 8486403099391829803072) (lf 12416639157) (lf 12416639157)) (node (lf 1966319) (lf 138002668585022) (lf 1966319) (lf 1966319)) (lf 126450682773515)) (node (node (lf 10537312403) (lf 8855256909476329340980) (lf 10537312403) (lf 10537312403)) (node (lf 1630279) (lf 9150548940839411433544) (lf 1630279) (lf 1630279)) (node (lf 1720444884026638398) (lf 108856349278230) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 8412535036313332006936)) (node (node (lf 55528894341157) (lf 1080963973643714614) (lf 55528894341157) (lf 55528894341157)) (node (lf 131956429430984) (lf 117656200626262) (lf 131956429430984) (lf 131956429430984)) (lf 3260715) (lf 7895981168451274506268)) (node (node (lf 97318390292621) (lf 105558217064506) (lf 97318390292621) (lf 97318390292621)) (node (lf 6778806339) (lf 137997836599304) (lf 6778806339) (lf 6778806339)) (lf 3457383) (lf 1026906483658948636))) (node (node (node (lf 13221601413) (lf 8265042159511796252716) (lf 13221601413) (lf 13221601413)) (node (lf 1414162721943142426) (lf 8486466149786613104704) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 974899) (lf 828743704423596040) (lf 974899) (lf 974899)) (lf 126450682920971)) (node (node (lf 13745439023113) (lf 8265006135112823734324) (lf 13745439023113) (lf 13745439023113)) (node (lf 1477220814650114056) (lf 1026930674659786824) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 3482023) (lf 101166210433062) (lf 3482023) (lf 3482023)) (lf 864774696439644184)) (node (node (lf 15369412773) (lf 8412616117599299239990) (lf 15369412773) (lf 15369412773)) (node (lf 12618104422856248672278) (lf 1117010363788755030) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3391803) (lf 810733703289798684)) (node (node (lf 11216124835161333661712) (lf 1080973869248479290) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 125909316706469) (lf 138001997414422) (lf 125909316706469) (lf 125909316706469)) (lf 3408249) (lf 85769021243420))) (node (node (node (lf 352267) (lf 8855401020266358947884) (lf 352267) (lf 352267)) (node (lf 21475369022) (lf 9150593972437638709312) (lf 21475369022) (lf 21475369022)) (node (lf 8523817079) (lf 1071931485487349768) (lf 8523817079) (lf 8523817079)) (lf 136347898544139)) (node (node (lf 1946378261) (lf 1008905279020564532) (lf 1946378261) (lf 1946378261)) (node (lf 99739700883462732043010058) (lf 117656200593484) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3211535) (lf 130854232637502) (lf 3211535) (lf 3211535)) (lf 1008889885857775640)) (node (node (lf 1368229) (lf 8486466144289054965814) (lf 1368229) (lf 1368229)) (node (lf 1117015867253129368) (lf 136347495776346) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3227973) (lf 963856087936090140)) (node (node (lf 12282388643) (lf 117656200593466) (lf 12282388643) (lf 12282388643)) (node (lf 1892581) (lf 1130494776941264932) (lf 1892581) (lf 1892581)) (lf 1008892084880637959) (lf 1116978477548781596))) (node (node (node (lf 5435957261) (lf 8855473077860397006892) (lf 5435957261) (lf 5435957261)) (node (lf 14161584323) (lf 1116998269160849472) (lf 14161584323) (lf 14161584323)) (node (lf 25233924214) (lf 101165002375188) (lf 25233924214) (lf 25233924214)) (lf 8412490000317058220056)) (node (node (lf 2885984291) (lf 8412724202890844700724) (lf 2885984291) (lf 2885984291)) (node (lf 6375989319) (lf 125352782102604) (lf 6375989319) (lf 6375989319)) (node (lf 3277083) (lf 936857579513495614) (lf 3277083) (lf 3277083)) (lf 8412724187497681911832)) (node (node (lf 58827831877675) (lf 9150593966940080570422) (lf 58827831877675) (lf 58827831877675)) (node (lf 53332690034767) (lf 1080989263351119972) (lf 53332690034767) (lf 53332690034767)) (lf 3178845) (lf 864776897476165660)) (node (node (lf 846776247694688404) (lf 125352782102586) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16175177957) (lf 1130512369530224682) (lf 16175177957) (lf 16175177957)) (lf 1008905279020367879) (lf 819749695282135084))))) (node (node (node (node (node (lf 548869) (lf 8855256905078282829868) (lf 548869) (lf 548869)) (node (lf 65424633159703) (lf 131948912394298) (lf 65424633159703) (lf 65424633159703)) (node (lf 62129856929895) (lf 138000520953904) (lf 62129856929895) (lf 62129856929895)) (lf 1008906378532012039)) (node (node (lf 1812111379) (lf 9150666019036560490540) (lf 1812111379) (lf 1812111379)) (node (lf 1613893) (lf 1035937872303718472) (lf 1613893) (lf 1613893)) (node (lf 2105595) (lf 765702099425329174) (lf 2105595) (lf 2105595)) (lf 774702707247513624)) (node (node (lf 15235063971) (lf 8855473082258443518004) (lf 15235063971) (lf 15235063971)) (node (lf 62127843434569) (lf 131948912394316) (lf 62127843434569) (lf 62127843434569)) (lf 3227941) (lf 8855464059666025971736)) (node (node (lf 1409195) (lf 1026920779055136822) (lf 1409195) (lf 1409195)) (node (lf 69825364451407) (lf 1117019159881777254) (lf 69825364451407) (lf 69825364451407)) (lf 3277151) (lf 900805693421453340))) (node (node (node (lf 1409392645) (lf 864785692495446060) (lf 1409392645) (lf 1409392645)) (node (lf 106115288703129) (lf 963875879145537600) (lf 106115288703129) (lf 106115288703129)) (node (lf 202317723713616) (lf 138001997611078) (lf 202317723713616) (lf 202317723713616)) (lf 105560230330375)) (node (node (lf 99516339626117) (lf 963869282075623476) (lf 99516339626117) (lf 99516339626117)) (node (lf 117661167575234) (lf 109958277054536) (lf 117661167575234) (lf 117661167575234)) (node (lf 17248952513) (lf 12348538906) (lf 17248952513) (lf 17248952513)) (lf 819738703521300504)) (node (node (lf 10773348923200854310916) (lf 7896071254737473241142) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1761491) (lf 1026938369899003990) (lf 1761491) (lf 1761491)) (lf 3309873) (lf 8855211860285916020764)) (node (node (lf 8707655931444491223180) (lf 1035933474257109050) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 15369789603) (lf 137998104739852) (lf 15369789603) (lf 15369789603)) (lf 3285391) (lf 85770363306012))) (node (node (node (lf 319495) (lf 94564040409132) (lf 319495) (lf 319495)) (node (lf 12685058205) (lf 1008911876090445888) (lf 12685058205) (lf 12685058205)) (node (lf 2056439) (lf 828753600028393480) (lf 2056439) (lf 2056439)) (lf 131948912263175)) (node (node (lf 1253525) (lf 864790092957876276) (lf 1253525) (lf 1253525)) (node (lf 1646791) (lf 109959619362888) (lf 1646791) (lf 1646791)) (node (lf 3211529) (lf 828759099868315690) (lf 3211529) (lf 3211529)) (lf 864774699795087384)) (node (node (lf 8412526040113556504708) (lf 900819989488533558) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1761481) (lf 1117015860944044122) (lf 1761481) (lf 1761481)) (lf 3277119) (lf 7896026204447548293148)) (node (node (lf 16174817457) (lf 123151745384506) (lf 16174817457) (lf 16174817457)) (node (lf 61029808136231) (lf 137999715434522) (lf 61029808136231) (lf 61029808136231)) (lf 3539321) (lf 8486511165991677591580))) (node (node (node (lf 81000834017446539126980612) (lf 1116987273641672748) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 17248559289) (lf 9150611986836148224064) (lf 17248559289) (lf 17248559289)) (node (lf 8523800663) (lf 76970780180492) (lf 8523800663) (lf 8523800663)) (lf 8264843990133075312664)) (node (node (lf 1286297) (lf 98964502839348) (lf 1286297) (lf 1286297)) (node (lf 5167996997) (lf 131948912263244) (lf 5167996997) (lf 5167996997)) (node (lf 3227925) (lf 1071964475802632260) (lf 3227925) (lf 3227925)) (lf 1116976278525280280)) (node (node (lf 1515687) (lf 1008906378532306998) (lf 1515687) (lf 1515687)) (node (lf 6107586587) (lf 8855464099248444571744) (lf 6107586587) (lf 6107586587)) (lf 3457353) (lf 85769020981276)) (node (node (lf 169328347856932) (lf 136347495645242) (lf 169328347856932) (lf 169328347856932)) (node (lf 2040037) (lf 137999715909668) (lf 2040037) (lf 2040037)) (lf 819749693805658123) (lf 810742494819418156)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900814488306401324) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101167352135846) (lf 131949851967546) (lf 101167352135846) (lf 101167352135846)) (node (lf 69826572574799) (lf 16845832254) (lf 69826572574799) (lf 69826572574799)) (lf 100062672109579)) (node (node (lf 1220629) (lf 7084369478396991160372) (lf 1220629) (lf 1220629)) (node (lf 55530236715013) (lf 109959619117128) (lf 55530236715013) (lf 55530236715013)) (node (lf 2105533) (lf 101166478606358) (lf 2105533) (lf 2105533)) (lf 810731501850624024)) (node (node (lf 12013887651) (lf 100060658876470) (lf 12013887651) (lf 12013887651)) (node (lf 62128917192781) (lf 136347898544204) (lf 62128917192781) (lf 62128917192781)) (lf 3211559) (lf 1080947480969691160)) (node (node (lf 26941055131685) (lf 1035927978309894198) (lf 26941055131685) (lf 26941055131685)) (node (lf 12913288357382577635406) (lf 1117024657439916144) (lf 12913288357382577635406) (lf 12913288357382577635406)) (lf 3391845) (lf 900805694495195164))) (node (node (node (lf 4630814725) (lf 864785693569187884) (lf 4630814725) (lf 4630814725)) (node (lf 12953526425) (lf 1035933474257207360) (lf 12953526425) (lf 12953526425)) (node (lf 132507191877809) (lf 138004682096714) (lf 132507191877809) (lf 132507191877809)) (lf 963880277192015879)) (node (node (lf 30238247673875) (lf 1035926877187293236) (lf 30238247673875) (lf 30238247673875)) (node (lf 126458200121538) (lf 8412724213885960978504) (lf 126458200121538) (lf 126458200121538)) (node (lf 3187075) (lf 828755800930730020) (lf 3187075) (lf 3187075)) (lf 1026904284635545624)) (node (node (lf 15369281699) (lf 8486367065097252634678) (lf 15369281699) (lf 15369281699)) (node (lf 1728709) (lf 8855473100950141190230) (lf 1728709) (lf 1728709)) (lf 3473717) (lf 7084360458003596869660)) (node (node (lf 1450033) (lf 109956263641146) (lf 1450033) (lf 1450033)) (node (lf 1876069) (lf 137998105296908) (lf 1876069) (lf 1876069)) (lf 3457393) (lf 8486466129995403804700))) (node (node (node (lf 9739988966106397196292) (lf 94565114150956) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 69823350956087) (lf 1080969471202115648) (lf 69823350956087) (lf 69823350956087)) (node (lf 2056403) (lf 891813890416492552) (lf 2056403) (lf 2056403)) (lf 123153758814219)) (node (node (lf 50031738724379) (lf 8265042163909842763828) (lf 50031738724379) (lf 50031738724379)) (node (lf 1646789) (lf 117653784674380) (lf 1646789) (lf 1646789)) (node (lf 3178765) (lf 1071957877793341482) (lf 3178765) (lf 3178765)) (lf 8486403077401597247512)) (node (node (lf 1324114368157466630) (lf 1026920777310109750) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 16711950551) (lf 1117018059967332442) (lf 16711950551) (lf 16711950551)) (lf 3408193) (lf 8486322014807327686684)) (node (node (lf 3557187619) (lf 131948912148538) (lf 3557187619) (lf 3557187619)) (node (lf 15504007367) (lf 16845832218) (lf 15504007367) (lf 15504007367)) (lf 3359103) (lf 1008892086894460956))) (node (node (node (lf 11543879812) (lf 9150593961442522431532) (lf 11543879812) (lf 11543879812)) (node (lf 4765294659) (lf 9150620994035402981440) (lf 4765294659) (lf 4765294659)) (node (lf 7986667575) (lf 101164465504268) (lf 7986667575) (lf 7986667575)) (lf 8855139800492854706200)) (node (node (lf 1843393) (lf 8486466143189543338036) (lf 1843393) (lf 1843393)) (node (lf 5436465227) (lf 1035951066443415628) (lf 5436465227) (lf 5436465227)) (node (lf 3227927) (lf 114361557975114) (lf 3227927) (lf 3227927)) (lf 963853890255241240)) (node (node (lf 1351817) (lf 1080963973643976758) (lf 1351817) (lf 1351817)) (node (lf 745549) (lf 1035951068054077536) (lf 745549) (lf 745549)) (lf 3244363) (lf 7379562406379015110684)) (node (node (lf 101716973740181) (lf 1080987063388209210) (lf 101716973740181) (lf 101716973740181)) (node (lf 2040009) (lf 137999849865254) (lf 2040009) (lf 2040009)) (lf 94566456066059) (lf 7896017206044386557996)))) (node (node (node (node (lf 1597587) (lf 1035922479140782124) (lf 1597587) (lf 1597587)) (node (lf 135252279746726) (lf 900825484630753344) (lf 135252279746726) (lf 135252279746726)) (node (lf 13503584176538450182222) (lf 138004682702958) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 5100748811)) (node (node (lf 10182728842672787832836) (lf 8264961099116549947444) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 13490495621) (lf 8486466154184659615816) (lf 13490495621) (lf 13490495621)) (node (lf 1720444884563640414) (lf 12348801046) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 810731504266543128)) (node (node (lf 55528357404707) (lf 1026920777309962294) (lf 55528357404707) (lf 55528357404707)) (node (lf 101553901283135817486237712) (lf 117654858448982) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 3162411) (lf 1116976278928293912)) (node (node (lf 1351106279510458380) (lf 1080963974583681078) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1859683) (lf 1130494775062216712) (lf 1859683) (lf 1859683)) (lf 3539301) (lf 963856087936237596))) (node (node (node (lf 13221568645) (lf 900814488574951468) (lf 13221568645) (lf 13221568645)) (node (lf 1414164371814629418) (lf 105561572606016) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 16174948529) (lf 6051162634893771505672) (lf 16174948529) (lf 16174948529)) (lf 123151745384455)) (node (node (lf 10256777027746147745798) (lf 864790089602433076) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 44535120453641) (lf 9150593976835685220424) (lf 44535120453641) (lf 44535120453641)) (node (lf 3293443) (lf 828759099599880230) (lf 3293443) (lf 3293443)) (lf 1116976278525132824)) (node (node (lf 11611185285) (lf 864791192469504054) (lf 11611185285) (lf 11611185285)) (node (lf 1761367) (lf 117656200757334) (lf 1761367) (lf 1761367)) (lf 3506487) (lf 810733700873879580)) (node (node (lf 62126769446929) (lf 1026930672914726970) (lf 62126769446929) (lf 62126769446929)) (node (lf 1603336999258325028) (lf 138000118136854) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3391859) (lf 1008892084881145884))) (node (node (node (lf 109961364447364) (lf 8412679162496524402732) (lf 109961364447364) (lf 109961364447364)) (node (lf 1581121) (lf 8486511185782886891584) (lf 1581121) (lf 1581121)) (node (lf 1728691) (lf 882780298319216648) (lf 1728691) (lf 1728691)) (lf 1117019159478976523)) (node (node (lf 10404369013426299748362) (lf 900818889976905780) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 14027399305) (lf 117654858416204) (lf 14027399305) (lf 14027399305)) (node (lf 3293453) (lf 12348637246) (lf 3293453) (lf 3293453)) (lf 900803496814116888)) (node (node (lf 126456052375714) (lf 1116992771199696950) (lf 126456052375714) (lf 126456052375714)) (node (lf 2040009) (lf 1117019159478976602) (lf 2040009) (lf 2040009)) (lf 3547567) (lf 819740902544556060)) (node (node (lf 12282405043) (lf 1026938369496236090) (lf 12282405043) (lf 12282405043)) (node (lf 15503777959) (lf 138002668584986) (lf 15503777959) (lf 15503777959)) (lf 3473791) (lf 1026906485403975708))) (node (node (node (lf 1216014781417340934) (lf 9150611975841031946284) (lf 1216014781417340934) (lf 1216014781417340934)) (node (lf 5570650179) (lf 105561572851776) (lf 5570650179) (lf 5570650179)) (node (lf 16577650871) (lf 936849886958714892) (lf 16577650871) (lf 16577650871)) (lf 7895981166252251250712)) (node (node (lf 123158188490904) (lf 1080962874132348980) (lf 123158188490904) (lf 123158188490904)) (node (lf 5302214727) (lf 123153758814284) (lf 5302214727) (lf 5302214727)) (node (lf 3490073) (lf 130854232637534) (lf 3490073) (lf 3490073)) (lf 1080947480969560088)) (node (node (lf 828759099600830600) (lf 8486511180285328752694) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 630813) (lf 1080989262411546724) (lf 630813) (lf 630813)) (lf 3342673) (lf 8265006121918684200988)) (node (node (lf 846777897163571364) (lf 125351439925306) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1630363545429098538) (lf 1130500274902138922) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 864790088797028363) (lf 819749694074175532)))) (node (node (node (node (lf 872488965) (lf 94566456180780) (lf 872488965) (lf 872488965)) (node (lf 12953526455) (lf 900825485704495168) (lf 12953526455) (lf 12953526455)) (node (lf 16108085478) (lf 16845094974) (lf 16108085478) (lf 16108085478)) (lf 7114014731)) (node (node (lf 12147925139) (lf 819754096684089396) (lf 12147925139) (lf 12147925139)) (node (lf 56630687899719) (lf 963880279876485192) (lf 56630687899719) (lf 56630687899719)) (node (lf 17249018097) (lf 107757106135062) (lf 17249018097) (lf 17249018097)) (lf 8486322012608304431128)) (node (node (lf 55528357404677) (lf 1116992771199549494) (lf 55528357404677) (lf 55528357404677)) (node (lf 1728595) (lf 8412724221582542372950) (lf 1728595) (lf 1728595)) (lf 3309867) (lf 774704903854850076)) (node (node (lf 97318390243469) (lf 963875879145439290) (lf 97318390243469) (lf 97318390243469)) (node (lf 6778806307) (lf 137997836697608) (lf 6778806307) (lf 6778806307)) (lf 3391851) (lf 1035913683047907356))) (node (node (node (lf 13221666949) (lf 8486403088396713525292) (lf 13221666949) (lf 13221666949)) (node (lf 12953559221) (lf 963875880487796800) (lf 12953559221) (lf 12953559221)) (node (lf 811091) (lf 101164196741128) (lf 811091) (lf 811091)) (lf 136347495530507)) (node (node (lf 153933305790484) (lf 8412580087702768582708) (lf 153933305790484) (lf 153933305790484)) (node (lf 1477224663142154248) (lf 1035937872572366920) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 3514795) (lf 936849888703545382) (lf 3514795) (lf 3514795)) (lf 8412580072309605793816)) (node (node (lf 15369281669) (lf 8486403093894271664182) (lf 15369281669) (lf 15369281669)) (node (lf 12618104419007622332438) (lf 1026943867054456922) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3440955) (lf 819740897981153308)) (node (node (lf 1369155863667154960) (lf 1117002666804314170) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 15906676933) (lf 16844931094) (lf 15906676933) (lf 15906676933)) (lf 3424633) (lf 1080949679992815644))) (node (node (node (lf 614411) (lf 963864886713696300) (lf 614411) (lf 614411)) (node (lf 175926223028272) (lf 1008911878103760960) (lf 175926223028272) (lf 175926223028272)) (node (lf 8121147495) (lf 738667307118805004) (lf 8121147495) (lf 8121147495)) (lf 6641530511643681980440)) (node (node (lf 1946378253) (lf 1026919677798481972) (lf 1946378253) (lf 1946378253)) (node (lf 99740291233317385855918090) (lf 123151745499212) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 3244303) (lf 891820490707484740) (lf 3244303) (lf 3244303)) (lf 1026904284635693080)) (node (node (lf 12416589991) (lf 963870382929657910) (lf 12416589991) (lf 12416589991)) (node (lf 6376087635) (lf 8456585306) (lf 6376087635) (lf 6376087635)) (lf 3293509) (lf 85767947239452)) (node (node (lf 12282388627) (lf 123151745499194) (lf 12282388627) (lf 12282388627)) (node (lf 1974503) (lf 1130496975964553252) (lf 1974503) (lf 1974503)) (lf 1008892084880637963) (lf 85770363551772))) (node (node (node (lf 3288473609) (lf 9150620983040286703660) (lf 3288473609) (lf 3288473609)) (node (lf 15235326147) (lf 963880277192048712) (lf 15235326147) (lf 15235326147)) (node (lf 25233924214) (lf 891813891221798932) (lf 25233924214) (lf 25233924214)) (lf 8486276976612030644248)) (node (node (lf 3422855203) (lf 8486511179185817124916) (lf 3422855203) (lf 3422855203)) (node (lf 7449731143) (lf 126450951569484) (lf 7449731143) (lf 7449731143)) (node (lf 3293467) (lf 8781587036667273412678) (lf 3293467) (lf 3293467)) (lf 8855446045267516456984)) (node (node (lf 10994520700901422022666) (lf 1008906380545622070) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 69825498701915) (lf 1117018060370149476) (lf 69825498701915) (lf 69825498701915)) (lf 3195229) (lf 8855301932278463594524)) (node (node (lf 846777897163456660) (lf 126450951569466) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 16175177901) (lf 138000118399018) (lf 16175177901) (lf 16175177901)) (lf 1008905279020367883) (lf 7896026213243641315372))))) (node (node (node (node (node (lf 286727) (lf 9150404810258172526636) (lf 286727) (lf 286727)) (node (lf 11437512784544503578662) (lf 136347495776314) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69826572574827) (lf 1130512369932877872) (lf 69826572574827) (lf 69826572574827)) (lf 1026920777309929479)) (node (node (lf 3422724115) (lf 1080958477025542188) (lf 3422724115) (lf 3422724115)) (node (lf 55530236715075) (lf 109958276939848) (lf 55530236715075) (lf 55530236715075)) (node (lf 2056429) (lf 792723697592205334) (lf 2056429) (lf 2056429)) (lf 810731499703140376)) (node (node (lf 11476983971) (lf 1035926878798266420) (lf 11476983971) (lf 11476983971)) (node (lf 53331750395977) (lf 136347495776332) (lf 53331750395977) (lf 53331750395977)) (lf 3260709) (lf 1035911484293300248)) (node (node (lf 11544125602) (lf 1035927976967716918) (lf 11544125602) (lf 11544125602)) (node (lf 69825364418639) (lf 1117024657037197418) (lf 69825364418639) (lf 69825364418639)) (lf 3318163) (lf 8265042150715703230492))) (node (node (node (lf 2483134469) (lf 8265006130714777223212) (lf 2483134469) (lf 2483134469)) (node (lf 136902151184565) (lf 105559156686912) (lf 136902151184565) (lf 136902151184565)) (node (lf 202317723713584) (lf 1130534361642156102) (lf 202317723713584) (lf 202317723713584)) (lf 105560230330379)) (node (node (lf 10537312389) (lf 98962086772788) (lf 10537312389) (lf 10537312389)) (node (lf 126457260597442) (lf 1080973869248626760) (lf 126457260597442) (lf 126457260597442)) (node (lf 17248821441) (lf 12348637210) (lf 17248821441) (lf 17248821441)) (lf 900803493190123544)) (node (node (lf 10773348927599370608644) (lf 864791190053584950) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1728707) (lf 8855464093750886432854) (lf 1728707) (lf 1728707)) (lf 3375413) (lf 9150359765465805717532)) (node (node (lf 8707709976289488486540) (lf 105560230330426) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15504007363) (lf 1130494775330652172) (lf 15504007363) (lf 15504007363)) (lf 3375473) (lf 963856088204754972))) (node (node (node (lf 581639) (lf 1008900880974053420) (lf 581639) (lf 581639)) (node (lf 12684992669) (lf 1026926274868363328) (lf 12684992669) (lf 12684992669)) (node (lf 2023651) (lf 6494019600652427411464) (lf 2023651) (lf 2023651)) (lf 136347495645195)) (node (node (lf 10268876937) (lf 900818886621462580) (lf 10268876937) (lf 10268876937)) (node (lf 13490512009) (lf 9150666034429723279432) (lf 13490512009) (lf 13490512009)) (node (lf 3227913) (lf 891813892698193962) (lf 3227913) (lf 3227913)) (lf 900803493458673688)) (node (node (lf 1368103) (lf 963870381587398710) (lf 1368103) (lf 1368103)) (node (lf 2040023) (lf 123153758814298) (lf 2040023) (lf 2040023)) (lf 3309887) (lf 819740900128636956)) (node (node (lf 1466419) (lf 125351037075514) (lf 1466419) (lf 1466419)) (node (lf 13208400242012121219142) (lf 137999849668634) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3187075) (lf 1008892085552283676))) (node (node (node (lf 95118293049477) (lf 94566456442924) (lf 95118293049477) (lf 95118293049477)) (node (lf 17248559281) (lf 1026926276613275712) (lf 17248559281) (lf 17248559281)) (node (lf 8523800631) (lf 936825693675896844) (lf 8523800631) (lf 8523800631)) (lf 8412417942723020161048)) (node (node (lf 1581213) (lf 963869282344288308) (lf 1581213) (lf 1581213)) (node (lf 42336231399437) (lf 136347495645260) (lf 42336231399437) (lf 42336231399437)) (node (lf 3277077) (lf 936857586492899398) (lf 3277077) (lf 3277077)) (lf 83571340050456)) (node (node (lf 1368201) (lf 1026920777310224438) (lf 1368201) (lf 1368201)) (node (lf 6107521051) (lf 1026943868799320160) (lf 6107521051) (lf 6107521051)) (lf 3490121) (lf 1080949679992553500)) (node (node (lf 169328347856916) (lf 8456454202) (lf 169328347856916) (lf 169328347856916)) (node (lf 1876169) (lf 1130496976098770982) (lf 1876169) (lf 1876169)) (lf 94561892663303) (lf 7084360466799689891884)))) (node (node (node (node (lf 1335429) (lf 94563100737580) (lf 1335429) (lf 1335429)) (node (lf 1107986675685277862) (lf 136347898544186) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 69826438324327) (lf 138001998348358) (lf 69826438324327) (lf 69826438324327)) (lf 1080963973643681803)) (node (node (lf 29138736029715) (lf 7379517383576880857140) (lf 29138736029715) (lf 29138736029715)) (node (lf 11953832472922519257092) (lf 963880277460566088) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1941693) (lf 12348538902) (lf 1941693) (lf 1941693)) (lf 8412526029114077249560)) (node (node (lf 15235113123) (lf 963870381587251254) (lf 15235113123) (lf 15235113123)) (node (lf 62128917192777) (lf 1008923970718351446) (lf 62128917192777) (lf 62128917192777)) (lf 3227943) (lf 1116976278525526040)) (node (node (lf 26941055131661) (lf 1080963973644107830) (lf 26941055131661) (lf 26941055131661)) (node (lf 1843297) (lf 137997836271624) (lf 1843297) (lf 1843297)) (lf 3424613) (lf 8855337961075482624028))) (node (node (node (lf 9463472261) (lf 8855301941074556616748) (lf 9463472261) (lf 9463472261)) (node (lf 16711688377) (lf 105560230428736) (lf 16711688377) (lf 16711688377)) (node (lf 16175177937) (lf 138002668699728) (lf 16175177937) (lf 16175177937)) (lf 963880277192015883)) (node (node (lf 47832447000599) (lf 1080962874132086836) (lf 47832447000599) (lf 47832447000599)) (node (lf 1646665) (lf 8486511190180933402696) (lf 1646665) (lf 1646665)) (node (lf 3195139) (lf 101166076379172) (lf 3195139) (lf 3195139)) (lf 1035911484024504344)) (node (node (lf 99517413499043) (lf 864791191127326774) (lf 99517413499043) (lf 99517413499043)) (node (lf 1728661) (lf 1035945570495938646) (lf 1728661) (lf 1728661)) (lf 3522869) (lf 7379508363183486566428)) (node (node (lf 35737416605713) (lf 963880277192015930) (lf 35737416605713) (lf 35737416605713)) (node (lf 55531981545509) (lf 137998642167828) (lf 55531981545509) (lf 55531981545509)) (lf 3482023) (lf 963856089278496796))) (node (node (node (lf 79791760533807327459983364) (lf 1116987273641558060) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 69823216705591) (lf 1116998268757950528) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056371) (lf 936849886690279432) (lf 2056371) (lf 2056371)) (lf 125351439925259)) (node (node (lf 50031738707987) (lf 8412616116499787612212) (lf 50031738707987) (lf 50031738707987)) (node (lf 13490495625) (lf 1008923970718318668) (lf 13490495625) (lf 13490495625)) (node (lf 3195149) (lf 936849889374634032) (lf 3195149) (lf 3195149)) (lf 900803495471939608)) (node (node (lf 1324114369164140550) (lf 1035927976699068470) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1843401) (lf 125352782102618) (lf 1843401) (lf 1843401)) (lf 3440961) (lf 819740901202378780)) (node (node (lf 3557187603) (lf 136347495530554) (lf 3557187603) (lf 3557187603)) (node (lf 16040911047) (lf 16844832794) (lf 16040911047) (lf 16040911047)) (lf 3383707) (lf 8486529180390187106332))) (node (node (node (lf 11544002701) (lf 1008900882987483180) (lf 11544002701) (lf 11544002701)) (node (lf 5033730115) (lf 1035933475868033088) (lf 5033730115) (lf 5033730115)) (node (lf 16712130743) (lf 882806691430170636) (lf 16712130743) (lf 16712130743)) (lf 6641602569237720039448)) (node (node (lf 12953297049) (lf 1008905279020679220) (lf 12953297049) (lf 12953297049)) (node (lf 5436465223) (lf 123152416637004) (lf 5436465223) (lf 5436465223)) (node (lf 3277079) (lf 12348801098) (lf 3277079) (lf 3277079)) (lf 963853891597418520)) (node (node (lf 1515697) (lf 1116992771199811638) (lf 1515697) (lf 1515697)) (node (lf 745501) (lf 1080987063388291168) (lf 745501) (lf 745501)) (lf 3342667) (lf 864776895462899740)) (node (node (lf 99517816152213) (lf 1117015860944044090) (lf 99517816152213) (lf 99517816152213)) (node (lf 1117024664420122824) (lf 137999849963558) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 819754091852234759) (lf 810742496966901804)))) (node (node (node (node (lf 1597603) (lf 94565114003500) (lf 1597603) (lf 1597603)) (node (lf 135252212596902) (lf 8265042170506912530496) (lf 135252212596902) (lf 135252212596902)) (node (lf 16108085478) (lf 138001997414462) (lf 16108085478) (lf 16108085478)) (lf 6040272907)) (node (node (lf 10182836931262867980292) (lf 8412535051706494795828) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 15369543813) (lf 963880278534307912) (lf 15369543813) (lf 15369543813)) (node (lf 1720444884563640382) (lf 130854232637462) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 819738698957897752)) (node (node (lf 55528894275619) (lf 1035927976698921014) (lf 55528894275619) (lf 55528894275619)) (node (lf 131956429430984) (lf 1080981565830021206) (lf 131956429430984) (lf 131956429430984)) (lf 3195179) (lf 7379472334386467536924)) (node (node (lf 1351104630041640972) (lf 1116992771602710582) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6913040483) (lf 1130500272620437512) (lf 6913040483) (lf 6913040483)) (lf 3359079) (lf 85767947386908))) (node (node (node (lf 10000375941) (lf 7896107278036934131756) (lf 10000375941) (lf 10000375941)) (node (lf 1414164371814629402) (lf 963875879414054976) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 9445818464107209818288) (lf 6272523563778688778248) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 123151745384459)) (node (node (lf 10256777044238822162438) (lf 7896071253637961613364) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 44535120437257) (lf 1008916276150272072) (lf 44535120437257) (lf 44535120437257)) (node (lf 3318163) (lf 882806693175001126) (lf 3318163) (lf 3318163)) (lf 83571339903000)) (node (node (lf 15369347237) (lf 900819986133090358) (lf 15369347237) (lf 15369347237)) (node (lf 52232641372183) (lf 9150666042126304673878) (lf 52232641372183) (lf 52232641372183)) (lf 3522871) (lf 8264952078723155656732)) (node (node (lf 1369129474381414416) (lf 1035937872303685690) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 195719848296484) (lf 138000520839190) (lf 195719848296484) (lf 195719848296484)) (lf 3252619) (lf 1026906483659063324))) (node (node (node (lf 106507) (lf 8486466138791496826924) (lf 106507) (lf 106507)) (node (lf 175926223028272) (lf 1008911876761583680) (lf 175926223028272) (lf 175926223028272)) (node (lf 1126035161941164210) (lf 891787497708175368) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 126452293746699)) (node (node (lf 1286173) (lf 963869282075770932) (lf 1286173) (lf 1286173)) (node (lf 1646729) (lf 1080981565829988428) (lf 1646729) (lf 1646729)) (node (lf 3326221) (lf 114361557975102) (lf 3326221) (lf 3326221)) (lf 963853888912982040)) (node (node (lf 11879637157) (lf 100064014467126) (lf 11879637157) (lf 11879637157)) (node (lf 1646745) (lf 126452293746778) (lf 1646745) (lf 1646745)) (lf 3178821) (lf 900805692213379100)) (node (node (lf 12148170915) (lf 117654858416186) (lf 12148170915) (lf 12148170915)) (node (lf 131407143297191) (lf 16845094938) (lf 131407143297191) (lf 131407143297191)) (lf 3539327) (lf 1035913683316555804))) (node (node (node (lf 1140957193) (lf 1026915281496997932) (lf 1140957193) (lf 1140957193)) (node (lf 6644392003) (lf 9150666030031676768320) (lf 6644392003) (lf 6644392003)) (node (lf 2039929) (lf 1071957875780075532) (lf 2039929) (lf 2039929)) (lf 774702704831594520)) (node (node (lf 1335331) (lf 1116991671688183860) (lf 1335331) (lf 1335331)) (node (lf 6375989323) (lf 125351439925324) (lf 6375989323) (lf 6375989323)) (node (lf 3195163) (lf 891820483057057854) (lf 3195163) (lf 3195163)) (lf 1116976278525394968)) (node (node (lf 1400875) (lf 1008906379203444790) (lf 1400875) (lf 1400875)) (node (lf 1567305452923486236) (lf 125352782151780) (lf 1567305452923486236) (lf 1567305452923486236)) (lf 3359063) (lf 8412580074508629049372)) (node (node (lf 846777897163571348) (lf 1080989262411497530) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1630363545428901930) (lf 138001058709546) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 900818886352863239) (lf 7084369473998944649260)))) (node (node (node (node (lf 1409359877) (lf 7379562415175108132908) (lf 1409359877) (lf 1409359877)) (node (lf 12416639129) (lf 8855337980866691924032) (lf 12416639129) (lf 12416639129)) (node (lf 1958118) (lf 138004682096702) (lf 1958118) (lf 1958118)) (lf 131948912001035)) (node (node (lf 99516339658901) (lf 864790088797077556) (lf 99516339658901) (lf 99516339658901)) (node (lf 98530627489893313900199942) (lf 1008916274136957000) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17249018081) (lf 936856480001851414) (lf 17249018081) (lf 17249018081)) (lf 819738702179123224)) (node (node (lf 55528894275589) (lf 100064014319670) (lf 55528894275589) (lf 55528894275589)) (node (lf 6107619411) (lf 8486511197877514797142) (lf 6107619411) (lf 6107619411)) (lf 3391789) (lf 8264916049926136627228)) (node (node (lf 130303739076749) (lf 105559156588602) (lf 130303739076749) (lf 130303739076749)) (node (lf 7181492323) (lf 137997836861448) (lf 7181492323) (lf 7181492323)) (lf 3441003) (lf 85769021128732))) (node (node (node (lf 13221798021) (lf 900814490588217388) (lf 13221798021) (lf 13221798021)) (node (lf 12953559213) (lf 8855401031261475225664) (lf 12953559213) (lf 12953559213)) (node (lf 811059) (lf 74770951618568) (lf 811059) (lf 811059)) (lf 8456339467)) (node (node (lf 153933305790472) (lf 8486367063997741006900) (lf 153933305790472) (lf 153933305790472)) (node (lf 114912455614661) (lf 8855473093253559795784) (lf 114912455614661) (lf 114912455614661)) (node (lf 3547567) (lf 101166210596902) (lf 3547567) (lf 3547567)) (lf 8486367048604578218008)) (node (node (lf 99517413499013) (lf 900819988146356278) (lf 99517413499013) (lf 99517413499013)) (node (lf 12618104422856248573974) (lf 1035951066443415642) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3473723) (lf 7084369465202851627036)) (node (node (lf 12953460909) (lf 109959619084346) (lf 12953460909) (lf 12953460909)) (node (lf 15369543845) (lf 138002668584982) (lf 15369543845) (lf 15369543845)) (lf 3449251) (lf 1116978477548650524))) (node (node (node (lf 1155085) (lf 1008900880974168108) (lf 1155085) (lf 1155085)) (node (lf 21475369008) (lf 8486529200181396406336) (lf 21475369008) (lf 21475369008)) (node (lf 8121147479) (lf 765688905285681164) (lf 8121147479) (lf 8121147479)) (lf 7379400274593406222360)) (node (node (lf 10537312397) (lf 1035926877187440692) (lf 10537312397) (lf 10537312397)) (node (lf 44535388921925) (lf 125351037190220) (lf 44535388921925) (lf 44535388921925)) (node (lf 3260687) (lf 107764488159300) (lf 3260687) (lf 3260687)) (lf 1035911484024651800)) (node (node (lf 11879637129) (lf 8855401025763917086774) (lf 11879637129) (lf 11879637129)) (node (lf 6376087627) (lf 1117024657037197402) (lf 6376087627) (lf 6376087627)) (lf 3162439) (lf 1008892084880883740)) (node (node (lf 819754100241744018) (lf 125351037190202) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 2040039) (lf 1130500274499485732) (lf 2040039) (lf 2040039)) (lf 1035913683047514123) (lf 1080949680932519964))) (node (node (node (lf 5435957257) (lf 1035922480751755308) (lf 5435957257) (lf 5435957257)) (node (lf 14161600707) (lf 109957203198024) (lf 14161600707) (lf 14161600707)) (node (lf 3080313) (lf 936849887495585812) (lf 3080313) (lf 3080313)) (lf 774702705905336344)) (node (node (lf 2886000675) (lf 8855446060660679245876) (lf 2886000675) (lf 2886000675)) (node (lf 7449862223) (lf 1080990361923141708) (lf 7449862223) (lf 7449862223)) (lf 3326235) (lf 1008889887871205400)) (node (node (lf 10994736873683535806474) (lf 8486529194683838267446) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 69825498701911) (lf 1117019159479009382) (lf 69825498701911) (lf 69825498701911)) (lf 3162463) (lf 864776898818342940)) (node (node (lf 1499191) (lf 1080990361923141690) (lf 1499191) (lf 1499191)) (node (lf 15906676909) (lf 1130517867088445482) (lf 15906676909) (lf 15906676909)) (lf 1026919677798285323) (lf 8264961094718503436332))))))
set_option maxRecDepth 524288 in
private def p20492 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x144c2c384e109e202dc60c82f706d201d44b8807f06fe306c1c98964800306ec0208489089e11142438203042e36fc5e2800b17ae01640728c0b00fa000405d8baf0336247c11980cd18021d540c4818501be040c0d5419b8336053c289858709c201d42098d8d1865066e1e1840f083e30ca072c16f1825018602c8041046603346008189030a066c07b818b175a052c03b801d00c236b4289400b978a080c6df8445089a0394005849304960e0c5ec890f083e0f3c1a0400b80821844005833707022f441a5807509ba16dc2878d78801718440208445089a258c1a08bd305ee0d2c03a8d8909ba002c2db8da4869701f403b807f17962e945ea819b07260b0c6c8831b085a2f62072cdbf088a113402c808906d203ac12580cd0eaa039407486a512fa0de41bd89631b120d0403f804b128a0b0c61440eb8112016448f838506fa0e0c6c48913121e03ac1a586970096242a0ddc44f088a2f1c10b8bed17e206ec6e28ba79b7e092412689e683772fc46c78bed089e111410b8bc700b201046e18bf3083610845d38be7030a062c5f78369124e070c5f4807d0375249e4938a51049e267a5d3cbf117da2f1c1198ba71b8a267a5d3cdc317e6106c2108bf11b1e039c5d38be904c62faa5d3cbc700b2010403e81bb0316063c0c68ba700d22f6a6e1cbf117da2f1c2498dc317ce08cc4f38dc586d22fba6e1cbf117da124c6c78bc700b201040c2818b17de0da45288beb04c62fa403e8d549b83137c03a4d5f8082357a00dc01b003a01ac5d54d9781ee03fc6cb4d5f804201321ebc3d7083d0f461e8841e8003010400085870a26052c00580031abd000602084cb09e2000225bc4b7029d36fe4b8824b122136f603a825109be15162d285449747066c5d14d6385ee2ef2602cc0504062eda6b0c00d00ea3584257451d8b0e14725efcbdf1ac62fd26ddcdbb17b1066608181989b7708cc601455b8b6e156a2b1c5490ac5066e0cd8184885710ac20d4db989b601d26dbcbf5046630126dacdab04bd06660cc81869b67131c268417d80b605f26d8c24b04b136be2e8853b8b9614ea28dc5a50a3536b62c384d4833b06740344dab8b7a153a6d4c51d001a369e2c384b49a7710b420d45399a7614e22dec5bf0b79368e27080749b43072c0f34d9f82e62e6a6cbc18917f12f1612a8da11b3e28224b5cbcf1b2e2f1424484851b462f1c6d38269043a25aa6d1cbcf091212140838da31b52205c441824b105a08741344da98912121c6d44da3979e12242438da31b53068c0ac8bcc9b47368c40b496b81da2ec45eb8203132225ac1be89769af301146ab814b1af22f226d3cbc7179e113c2228bb1042e080c6d089189b4b143c0a54da39106093c4014da19b4209241278a749b432644125892e8a9709642a585389b3f093448c4d9d82ae083a6a3cd4703c9366e232837f093136660e581e4978b2f140c5818517912f165e2816b17992f165e2818d1796365e0b78bcc9b2b116c6c24d9383a2093c11b45cd8b9e17346a544c1839608dc26085389b232f241f88bd29a3334645c84d8f85ee2fba6c6c41f07ba106a6c5c5b70a1d131e2db84c69b13010c03a8515016d14965348525081629d26c3c1e51b0b351c23d40c38062030a267c5c9099d360e687858a80d300e40344d7780b6011407f8d7702fe36062868d7f8b92145a25bc4b70a1d35f61c983189af7137403a45618a26161c2b04d7981ee06226bbc0ff029935d60bd89fe800f016c0c78079000d02ce17f8c008003013400080b2837706ec03a4a6b8b92148a292ca7914e2103c535451589da12de2db84dc837713840dd84ad896e1492003c1b71aaa14840038043095a2ed428a817f07e22ef26b9c05900b62f226b8c40f0fe1344606f8d109adf05945fb4d6d8b4a13ea083c107031135ae69081b69ad335542d68c329acf171c2854d658b9213da6b1c1030311157e2e3855e9ac3172426d4d5f81660134274c4e90b8e130a68ec02f1a39357625b85129ab717442cec5cb0b3935662898075096e13826abc0ff029535560db80750a42171c26c4d11806e01a22d6c2f7185912ee25d85ac8a6f04ec692452788b6344225fc4bf0a6d042e29385388213042408584569aa70a6c1ca83d89aa334f46a7c4c10b99353622e84789a97116c24c4d359a6a14e26a4c47d03ce351e2dd85298b9614a225cc5bd0972153c12c45778aee130626085b908f93516234829d0671350e0ea81f69a8302340f34d3f88b611f22a5c4c10a9534f623384989a7713042a5825a9a73152c298c5cf0a6114ae295825b0972153a293c5cf0a4d34de0e481e699fb102c14e8cfc909302bc104472190d20dc442444f586e61c8225ec4bd09e934d62e785b89a6712e429982089a63173c2bb4d2f8b7e14aa009c013002a0eaa696c0af067534ae0da825e8aaf0a3c00685570b8e12aa694c495084a349e2e685cf0b4d34961118d23847a07d2690c50b0b8e148268fc23f0921030e061805489df16942774d1d81920b4c02a4d1b81920b3e16780548aff171c2bf4d19973a0da45cf42bf857e09e415342cb8596015268bc2470921345623d83b31a2716ec2c6c5cb0b19344623d84970b72343e2e785cc9a1b117c23e4d0b88c211f2684c32706520062683c1b1085134160e882490469340e08381549a030c1c67fc29d0571) (ReplayFast.packedGroup 6 0x3a40818b9102c62f32081c0e90002040c0748167030208cc0af80e9020e00040cc814f02b22e620a7c001172e12242438b930346053a0ccc0011a31060607481071add057e074815f000205745cc41039736058c60640e981d22f340008173172103de01a82ca81d303a460680011b3d03a6000810301d2000407b8b9f02e6304a07bc44f088a0da410b807281d31214074848904d236340b9821d01ed053e0c68812829b01140a64103973a05cc60840e981d2113c2228217085605c407bc001172a2e3c5d08d19173e080c07b40e9800203a207bc49312e103a60b88b9a81ab169427340d188460c52065c55f098501d612e85530aaa16c46834073974e249a030c0750036136a025c4b700e9006e2e4856a801701d428a80b4800f0adc189400180c201f403f800117962f5469d80ca8003018403f807d0002002c06880e900e6006c60e8c2b186608cc003401b80e6034400d89e113ce012c24980f68097034400d89e70002018403e807f001603a4618804b13a60dfc1c989dc809700040838d7301a201cc030807d00fe002c07480d509f216dc2768bc3011230c46138041066a02d4161804b1361006e030807f001601cc1198c1b0036305a039c00100c201fc005810717f62ffc03982c307aa0aaa039c00100c201f403f800b01d2041c6018bf91802124c5da808917fe2fec068807300820cd41c682c30b062aac2db804b09da02d2074c41b07ae301c2168c2281a3002c030807f01a230a400d8c2081a3002c1b48c2500c201fc617801b858635f2005c001020e1114226829b0682002c00d80e9020608cc4f089d3029e0fc4068414f98660cdc5e14103889a111414d8341183a2ee460f833701ee2c52074c44d088a0a6c1a08bf9176a3004601833709262c6a00dc00b00c201f40008107003603a411980d106d2040c60540d1985a30ac24980d082070004083801b01d208cc0818089001635cc139836918660fc40a7815717c903a660e83691831006e0748c0080171134222829b0682018403f807d0002041c20d801b0302002c0cd842d1b6e0664605419b983630bc1198199866e274a005c06100fa106c0cc842d0016302a0ccc06100fe30bc1b48c2883032fd42168bfe829f010401080fb1b52060206acbc3183e022411980d482072f041b48bbc81ef0fc460c40eb8926094a068c44d088a0a6c1a089e713b60da419b8bbc81970004083896b1b222f62059c4c70ae5018600083d10002041c6b9804100c202cc5ec8dbb178630cc04485ad00ea136c2e484f701aa0da461640b3808200040838061019602cc1f880eb01ee03445e940f7892630aa075c2ff1855034611989e70002041c6b9804100ea136c2e484f7177a02241b780d0816735cc5e480b300ea2ed460084db09be17242d284f70b0a2ff4249808906d2034c1b9838a819725ac0658c0109262d74074c36917f9032e1198a09092630ac1b389e080c3041c6b98bcf183e2fe460e8061177201d404484db0b9213dc2b58c1907e20da4069837505b902de26c807480c30bdc60c400b86d23022003c3f113c10006000804117622ecc5e08059000e358c0058bb50312005c0308bc3016e01a403e807717462eda05bc3c3078a2eec16282a680c300045d88bc11766358c003805900820182034cd590299002e0008bc11ac62ecc0038bb100b201040058bc300c3107c20d83c3029a144c2c384e100ea006e03e807f176e10b45df400b80022f045d88bbd06d20fc45ae84931771001e07b80ff03122ed2000c44f088a06ec00080070406085c065801b00d201dc10180610112080c020800b046602dc0a7814b078603dc07c841f03122f7c5ee8c031752124c0ce80e7126902de289850f0b0e16dc2788543016e09441bf8383124e03b44b240698406032c04480590082018403480f90296144c28785870b6e1384278854300ea02dc1c3825080c3304c6058263124e0184484401b837600040038203089e111410b80cb008201f400d80e9186601640758c010466247c0cd891881d706140c58d5505f230aa074c041040601f400d80cb00b2002c074849305fe36f2074cd691b76062c0c2401b883e106c1e184210036053a065cbd71af2142c28785c70b6e14842a1825109262f6420d842108562f2c03e81bc80d3002c1198bdf00d2098c4938935019a0df439f80e9125101a65fb819917c1002e0758910800f2f3c0dd8d97089e111410b8c1d000201040058c0d000e01a460f842b180a01f40654069981a2f3c02c8d9705fe01a40b78c0480d3010403e807509b213742e385b70a42143c0de814d084210141e18524800f2f3c02c8d970082039c1318c0500fa032c60f82ff1aaa062c0c28bf9000e06345d5806917c5032e20f841b078610840a6801b9a4206f2000c001179e000460e81bb089e111410b8d970112016402080cb183601fc178807509b2136c26e85c70b9216dc26184af09ee143c0a683c3083e307c1e28c1718320da406980d7003609ac00282a7055e014200dc04100360032065c00b181a08141008d970112095402080cb029a144c2c38c1905ee0da408140cb889a0f0c20f8c1f078a305c15f80cb0726120c07a823104af02a4199410380b2010427084b509fa01d4069807d01ae006c12b800d0a9a09d413b80e58b9616d4221400b9b2e022402c80410296)) (q (ReplayFast.packedGroup 6 0x305e6da847c9823119c1268496981b0e7c22e8baa8217042c26d4c0b849634fc69a84da981336546d04bdf88ba2f7c32b4bf598022fd42e94c079a8e11fa602c45b17bd300e2d4842497df06fc5f74c0188c6102c24a4abf880e103c55f4b69880e103c5b44ba7974e16ea5ffc40f0a4d2ff614e83c697f7101c5e74bd997b22b0a5fcc4070a4d2fde1c685d5092d2fd62de8d3e97e7102c2c84bf188b634525f7c13703552fb620385b297d3093c6c98be79b5e125a263c07f098d15662338558976f118c5db42ed84de0bb2032c0451af5009e01380648b2f00842cb443380f610ca26fc07b09bd089611e822497cb093469e4541844615025e9c05900ba2f4a319c36b06e218ca5f1c61917c3016402d850297bf13e423e4bdd88d2117c2328b8497b72f64560840515892f66205840715792f5e1d48018979f116c5e742a7879e0a9a5d8c24709462ec22a9c3970aaa102c2a94bd585961432167c035059d247e22e8397123e11ea5e8c3c502992f3e6a78494979b35740a6459b82fa14742cd4bcb99ea33bc1f88cca97930cdc05a4bc786c2034a5e2c1b104bd15de07084908673117c2bb8338978711441994bc186b62efe19283328af315e42124065832601925dec5c108fd2eee07c814a977305ec6824bb788160f1a5dac40b049a16425d4cba905712ece61d8c7d056a31fa2dbc5b7076d16262c48d3e8a470b2c2914bb187fa12425d7c461175b361469b4bab88f20afc2dc4ba987a2170a5d3c52903d52e961598ce09747110421d83389743116c24a406180c20b6a5cfc24b1a952e7613982da973714a40f24b99872e0ec22dfc5bf08fd2e5e6268b95856a0adc66e4b9387fe1242292c5250aa92e4616e828e971f314464a80bb190129ae1268d3d13b7096429ac4430bad0f5e1eb85348ae734e412d456d81f20532263c313098e15ca017c02f00a90bb617682df05b60a3c2ad856c92d7010c6d149278a1611fa48fc5bb0b1a0ec2488c32508ea115a484c4a71a3d21261cc83b08e7f0a2c1d846a583b202740fd4657880a0e7c1f94655849a096a325c03b00e118ee13481ad084d188e6728c53056633aa30dcc45196e0acc65c44b3896616aa292c5250b29184609981a08bbf04cc0fe45cf832631aa2e6c3090849172e1f284008b93172463382df18c5172617182e7193d171e68784968b7f16ec2948da08b6f0dec29645b5839202440f345b3849e149a2d8c5bb0a5236622d7c17b07e911b623688488b5b0e640bd82d907f1169625d84248b430e3429f459f87320eca25fcd330ba5043e10484bf0b890436086810f08ad166e02d8da28b33011407c82528b2f03e4090459188c6125a2c7c03300a916262e685b88b0f0e6468a4585876e160e689847a8afb0e641da457b884e15e625d85c08aeb142c685456f872e0e7c4c0456b803a0b8c031404d809a1342005c043001515a601f80188acf032402a41bb836e06ec0be456581f606340bf456183aa09140fb455f9a5e153a2acc24f1aa115561cb83b28aa70f242a4c3770b150896051822503ed143e203849689f7143c27d83510ca9127624e84908a4b10ac0f245178b7634fa27dc4fb0c7508e612582388a0b015c02d850489f714942dd84fb0c9614ec1ba85df0a2e186a2a3c22503f9150e23a83408a8308f409d81fc8a67128c248452f8392093410445259a7e195a290c23d0921147e0ea81f88a3708f40fb43f7880e0fda28bc65700b2016c11c824b01e2188a28ac5bb08f9144e1d283a30031143e27d864a8a1736ac12d4509815207ea282c1b10329140e0e5823a89fb017402d84f089f70dc431d44f98b7a167a27bc1bf04d113c61cc83f8858309e416082a489db130c02844e9807601b2273c2d700a90b5616a80c284cf0a0413f845683eb09140fa426184ce098424844e583aa07d2270c2c700a9137e00e82b705d6013c6d98062842b03ec0bf821502491376136829e89b7072c11a443385d6018a217c433085e124226cc0170531131e2638050834b09c41d841a1834a123c0d044af8ae20c4a026c4c7009909f6274804c84f7110c12d419f84fa09ec22b40398072067c0364215895e1462102c03704090836106844b04290a862b082a082bf01140af4069808a01a2025c0450095130623084c0800f01fc003405180820142026c0410099014e0208052809f0104027414b808a052a032c05700c905fe02d817e81a7016406942a1808e0a8214fc047053d02d602180b485b7017416d406380ae018a25bc5bf0b3112d62df8532896716fc2c744b18b96147a131c5b704c512be2db8504895716dc27240b78b8e02da129c5c704a511162e38568888715542a9442d8aaa1502215c5550a5d0f5e2c4857887a316242b3438d8b5e16821c2c5af0b350e062d7856486f716bc2c842bf8b9e0afa1bbc5cf0b2d0d9e2a485748697161c28443158b4a161213ac5c904e909762e4825c85bb17242ac42cb8b92140a15fc5b3088509de2bd837684eb15f41bb400d896a0032135c4b30019098e258800c84bb12bc006425389560032128c0451aad08ce01a8d1a800300045cd420581be01aa100c03700d506f611f81a2837729ac28b419d805e01aa0cdc51b09f506662c385468303102c5a841638a9215ba0afcd5702f635aa0acc00d1b4e144a0a7c171020700045cc40e98002) (q (ReplayFast.packedGroup 6 0x1f2414d85c1047e06fc3e384071c71165614d85bb0b1a0fac1ee87870f8a0e5c39f87988537392c3e48d3f0f960f7c11783e507da1f143e18787072e102c2ca81ad02e2109c2d485ab0b1a12dc1d88bb7050a0a6c20e86228b2b34fc3e583df0f8a0f943e18397094208bc7278e511c9a0ecc11e85950ebe1cdc2158d989ca31c7c08d8737047a09a2725c3e91c95360e5f98d830aa9393e0df823f1a7e1f2c726c22f094209a2725cd3f0f95392610c8d429c8f08642724d5581020bc46aa4e3987320dec1c68e39076512fe23384bf1a79034604080d09c8b119425f8d9a9c8714d47094e41839238b271fc1cb046d13b61c8842486230c442764e3d83960afa2ccc5290396350415f44ed8042166427643b78b760a141db4e3b83a209241034e399baa044c0bb81a29c6f115c19781fa97df06b41344bc387fe2f0c1e04bd18102166a2a9c10d0311056607c815917750f1611f8bee813f118c2a94079848a027a013c079004d0a861e282a117a138d615b8023009d38ce0188054876f16341db4e3182260eda717c1cb1c5b02446a44e2b8e9e38a61ba89509c470df469e452b8396092c295415d82ba085a108c453088e084270ac2971c2938267118a7a86570cac1414bdd97ba3822672c18d04b1331666289dd06da2712662c36b06e2270a656c18d09b5209e4108371104d173e66285cf1959338e6698ce309263392713c24d04961fd2712c249113910ce0148432816b020c05a452b8a56079270dce1b111114be233852e9c47283c12489969c27092c12d410f88b6043c69f410b82f6042a48ec91d1c253886125890a9c3f09245044e1d84f2386270dcb8b02f6283a04cc099003138660eb81d90031385612282931c29385e0ed81dd003138560548c249c2726a41278932984b1a940fd81d70031230661288c09c2302a40fe4b6b863e0e0c6a2449b893616445aa837d16d5027e04f81fc9c1f11541074dd7861233fa375cdd70de20e0c37546ef8df20de4377491d849a092c48e4e0d896a174a4b0c45b12c1042e6cc824b021516c62d88d3e9c17092c5f94e0988ba2cba703c4071c0b093429345b78b6e0792701ca13124202bc35c4e01925e1b040578a3c9bff2a1c1b68aa49bfb232c1b688c69bf70e6439f4df9961637de1b68b609beb116c23089949737046c5cd48f386da238a37bc36d11e51b9637b836d0dc937ce13c82a89be30e641f94d2d870634b26f7cdb508f137b625384010a41301e08d8bbd980e10fc5de4deb849a0962696c31f1a5937a6142891e97fb10145fe4c038b1a300a4b0c46508ce25826f3c535092d376e1b58dda9bcb0dc44a44de388e2115c5ebc3a717ad2ef65de83b29bc312946314c2b98560cca6e0c12b027200625dec37b17792eae2308baa8b8f171c2d34c51849a101c62843159b820c541c449db8362276a6efc383159d2db64b2824d168d2da65b48b6d16e1374608d8dd09bbb0f442c94ddb86e221126ecc37d06fe2c5a6ebc37d06fe1ba25fbcbf71bab0e641fa4075836201d22afc25b0abe079a6e9c371150537460e48524855b099c1564dcf880212426dbc45f1b6d154625d85509b1b101c6c84c059b1a30126e6cdbf1b9700ec0714dc9880e30426e3c463152937160d884269b870ddc2d34b6d880a2db228cc0fb04c614640be4dbf80da038a6dec407084936ee0e48461040d36de1cf8405193d36d622d846108ba26326d9c3a5025a0f026d7c39f080a0fd2050c0a10665236e46d837106d623626d6c46108be24926d4c30f1a0d0b6637682d90dad369e1b8836b129136961b68b429b47101c5d04d9f86e22b326a0c31d088235026cbc3fb093916962e083090b4936561c18ba09b2315ec69f4d8f881610926c6cd3f0b72343c1af8d128af315e469f4d89831a109a6c2c383092935066a0833299fb0c2467e4d7990be211e1b688469ae725941b6894a9ae32c241ba87dc9a530c3c231840b06fe34a268ac11b08b62e6a64ac0af045e32525cdcd3f1a2a16ec21f8b9a96832d041b8836b15c52d065a0836d15dd35ae68c8d6a9adf0dc45434d1986e634626b5caef06ea1f1a5a2c37106d62b7a579c373107523be477836d06d62bca477cb4506e22b9a050c0a106b5236e46d836d11dd35a66ad836b1ac70dc45744d5b95ea0db45a34a299ab628a41b68a449ab70dac1b88a2695d72bac1b68b3c9ab30a141994c2b850a160a602cc051855355e1a986e69aa3073c0f34d4f88e2115a6a5c2851a8f02341994d3b9a761e8c1b887ca9a770dd41b98af29a6734cc1b883730f3534e669c8a2906ea1dd269cc37106e61dba699caeb06ea1f0a697cd2f15ea0dd43e64d2f86e20dcc3d24d2196ce0dc457d4d1f9a3e236c1ba87369a3f0dc41b987309a37103c6158d5b0b2112e625c847a8b07160c4244d1986d61eea689c40f08c612525d5c1c9175533be1bf8494993f0a7464f847c99bb0ddc2dc4c9f8b820e141e34c81872e117468a4c6b839211ac15f4c67873e103c5fe4c63838a09a2628c9db1821313623982129877046c60ecc1d1a15309661288c4986735c43f94c318602100c21b4c2f823630b60e481e498570e7c20783f2985307040d14c27835a068a612c40f117d308e22f8a4284f709ec2eb4c21826e068a60ec1c91a8d1e260668788974f2e9c23e4c1b849215d260cc24d0ae9) (ReplayFast.packedGroup 6 0xeea730c161020e068248ece61123938fe1258e3e9cdb112c22784550aa5366e1278d9a9abf0e646af496388c2116c4b14e5b86920d5c1524e55861e39b2677cb3d05162b725cec46519dd0bce11f8e5481a30bcc06844d385ea2e72031c0c700c5070e12184d2828b08a472d4105820a05120dec1c303792f7623b8bdc9cbb117c64f4d2d88ca34b25eec45b17b9377613c8e5c99cf2a3c555837f153d2e5e5cb8ce69b5736ac69f4d019bba340274bc3fd1a2d3a561248e909ceb02bc73a4e45815e093c0e88e449d27091c24e4e9183a211b22bdc57b08f523861588e8c8def1bdc4704e8f8816118c62e4d0d872e1cfa64ecc9d1a193a361cb83c698430ffc11f81bf18413a2e22e891f050a35342dd85990b71149608d85249d133a245c1840f170d3a26203840b16fd3a1e5c28b8d080a2e2a601c4071806212262fc4a70a4131762e3842487f7102c1fd405f80be317462f4e8586a2398a579caf30e2d3a0e1a8883a8dff074407243b38236163429486ff076501060218041017d361e69f8c9d8b8a110c7094c8b8496366a2dbc1cb0b6d321622e8d868b9f172464e405f80be317464281931915063e02f818f0b9d099e13382a49d03101c6ea4e7f8492093c5114e7d82f636ba2d0c3f50b4208d20a0c5130282382273dc24302823092154c267055139e64948371124501e611480789cef0c342124547847a151a739c45b1ce539d623f80bd097a170a739cb471ce3116c22f8343163539be121813309c939b61848adc9b3b08f40ea839d0432367413448858f6a0dd456e486d910a21b4186884e9cd7122c247826898ff324c63f80bb189d39a61bc8b389ccf2d0c6ec8b609ccb0dbc14d4cc782f60a746634e6390760dac41c43fb872e0fea718c405084938261ff83c08a1309142844569880e17320cdce4f1b2605fc0cd80d2821f093c0e880af021d13fe0bd8e4e89c30a1471844d3827e02ac0fd416385e202da031c03109c10016178807b05c60da406984ff1ada058c26982db000a018a277c023056e3822265c34b099510661e7841880a713bc264805288470bcc6bd41b9884606e20cfc19f0ad1382603f805089370dbc56f4497892e116c24d49a587fa070471a46799a9a337433c4917922e24744d2891f1c1126964d28a030492263248ec98514ce09244fd4917923a245c48f8e619cc224ac12789a29cc309341258914922f2694126824b122d397e71387f71016093c4194e279c4e2024124881c990f24747044c619252093c4d04679872e0f2a33bc67706d619e262ecc5d032206346304c5d98ba063c6434e5d84fe0cca283c0d50a0d1ffe44a87ff023625ca489c24b049a244a710c24d1c4139264a383750e89371e55b83711519353e2328dc698f71b1c1b886ca988f24dc1ba874098870c946a74c41888636c261cc1b10a952f966858d351a090f161ff83c4819702046b240779c922f9200ec01d019601da61bc17b0a9530d605d8c7a802f005c61b8c35031a30e261bc18f0322310a27bc23f09ed005e61b8c410326311a00ac017002a077a72dc13300f112761fe849c93bb117c2c1475f8ebe27741b9875c8ebf0dbc1b5875e9cb30dc41ba875e9c6b090c09981a29bcf092c3e6cde71c25040607c810103c91bfe21f81e485370a6c3e646ef80fe38d2375c6eb0dde1bfa72bc2231bc1395611784f6984f0924682825902ee309a729c39908f616ec2dc8d5f8b0613661428598801f003c26c4d4780fa357a0f4cd4703d1148e0e681e6836f01f407d8021031a06dc29181209ca30db43ca4e4f849e074411a4e4d880e0fd2725cd651ba9139610d84e49c1f07dc244845694df112470749a594de2694127892c80ef01dc028454b9a0a09242a5444188820cf2724c5350ca90a8617e82a08e3b0db438e4e47821a060a1ddc1d1046d05161dd81449acb03ec0c681ba97531d1c1b6874297431e4c3c3837d0f091f2e021804504151f1e0d087c3805e05d20dec3fd03791dd605181fc828b00fc0a2463b815215822e5c45d081e12521c4c38901a635942c04517881616ca259c5a90c750fee21284b307610a6e3ba829b07f61f2c1f487c90916123c28b81bf0842172a28bc22f04d10fee5d087c505360fec3e487c70a2e1e6238fcbef1b21145e69f85bb0b82167425d865705c2363a1fdc3fd07f61c7c3e187c7081e2ea428b4ba187ba2e825d4c59d1baa05ec3af4ba18f920f7c3e5845b07b61f0c69f85bb0b82167425d87c70f322e6e20385831be20b7c2124737828e083a2eec3091b1d176e5d48478873b08f4723429b8eea0a6c2dd85c10b1a12ec1ce83df045e12843e283e50f860fa43e4840b0aaa109c0d68269047e39421cec39d0ebd16561848798873b0e743e187cb0b2a149c1f185db0f9116561ce87c307c61f242ca85db88160f6c3e245958eea0e743e1829b0b7614a412787490b2a1cdc6cc83e30f92072c3e58c090b72343c2e084bb0bba176c5d08b9b178f10946aa8d90973714ec2128d9105e206cc0c68db9047635940428bc68b2b08f409d8e46873b1dd43e5845b053616e468785c1097616ec2c685dd0bb616543e48e4b0e3e2e6c39b8223047a39342128ba1084e0bc40d98db9099e1d7c2d987491c8e39240898d11076615542c2839d0f8a01a4219815318d139362ca87c9080e1f1a725c7750b2a)))) (q (q (ReplayFast.packedGroup 6 0x233622a83408f2702ac3c9465f8cbe294a447c3730f0520e61c18b9e8f370dbc37a4793813a00623c8c7b706da1e6a3c7c7770f130dbc52346c986da2bea34cc09b0031197e1b88a2a8a2b29842878a6689d32a1c1ba878c898335bc558429980ce0a621ebc0cb084906f62038e768337036c3c880db157203c407fc0ff01b7036c0cd83d70d32130469f85bb0a76145432f824f077603343c481bd044a1b240878a8f06860dcc274465f99c214563ab855917420d4c32f810f06861e0a260c69901b60f5c0cd879309821e4c23083530daa145429485b511aa1e1611e8e568d33066c62343d783360f5c75544e9819a2a7a1ebcc471c4234fc2dd853b07ae0eec60c8c6489830dcc55b43d7983226620cdc19b01b613046e38d3f0b72343c7598c17049e2ab41eb8e2309d206f61278d3f0b7614ec46585b11876136c08981bd107113a61278d3f0b72343c71185bb08b62a941cc84e90dfd0f5e69f845b0b762ac41cc86ff09d20f5c46644e9863a02a461544c181e2066a0dec1770379066e765819a897f339c1be838315210f5e294853b185e3664727883b022605dc1fe82471851066e4a2890b1b0e248206dc0db12862b2c55489bd03a2093c1b58ab506860d4c54d86d3015e0e0c25f40ff937a2b2c55480ff06d60d4c55a40ff9442250c36980ff15360d0c55a837d00ed03fe1278d2d07ae3a4206dc19b09d21e14260869903a2223c1278ea30b7614ec1dd878f049e3a8c2dd853b077614a40e880ff06de036c0f388ca911f11843c988d51a920dcc0488ab706a61b5234cc785128a223c3a08c091d7a02441a9869889832aec49d88cf049e1e2426047859216228423081c91a923aec353c3530d4d066e06b84e90f0a26cc4d88ec91d9a3ad407fc24f03a2118475185bb0b7214ec68785311c9e364c1048207011203fc0cd49b181e22ab23c2c0d709d238844da8ea30b7616e429d8d0f0a6226c473f846103a20eec11a8209040e022407f8ecf033615d450f419b8b120eec230850f06c2232c68a819a89d33b1c2748eb919be1e141278eab8f260dd45464785844a3b4423084790b1216ec29d83bb06c23aac3c24ed18f261b5475183730b722adc2988e9106862a7266fcec709d2337c75c478f8f1e03345534cdf9836337a767c57514453b1e62384e99d8e02a412280e31b7613a2766c0f11b8d3b1e7638ecb9d72388423084790b7614ec1dd8c1b144616241b08a149d8f3b1c764c0f11d653b1e7108e7e9d733ae44d889b381e2305a4d8c9bf121638844d989b09b77088c2ef49b39a7e16e468785891c460e0c4d98343135d31066bb8dba954306c462047898f122a82751c47b1a7e11844a24e7f928a250c3b789209c4338844908e211cfe2662710cea3049238844a24ec586ea29f23c0ceab0f013a2e1cb8e8a9d87197c1ba86c69d8305ec6ea4ebf9d2a341441b817b152d089605182249bc70c946f147818f0a0db43c047c784b2136c0d681770f8d0cee18f836106753af63a0837312713aee3ab837313651e1e0bd84f0827f04fc1ba8373150104fe3c383710f0104be12183331d4e0ca4193813f025e006275cc75719c30dd44d647918f220dbc5544cdf8eda31ce1ba8a1089d303c4077820506b613a45df4c6f99c20b8e63982e305be31ba639ccdf05d631ca670cc7519da0b9c6704eb795160db45544eb5954e0db45444ead850a2eae6a08baa95073ab45414eb392720dc449b4c17982e26ca758ca1106e2285a757c2490ae63a426e9ca8906e22aca542ca85155d2ae654583711569231e4668371118d26d64da8ab91432306c49d456181521582133c45108aa099a556cdd315593ab61b68aa09d570dd41b78a7e8b5316a46e24a8586e22a122a8cbc50aa2371204cc0a5013116962d2847897fb0e7c5fe4ea984da0a3a753ce8d03f53a6e0548e9a9d4b10146e24e9b8a123a3622a83329c930ffc68b4dcb82661422672c24919ca34122bdc45d080a15ea2a4c0a9048a151e199845503ed0ede1cb829d076215245db422d807a372a112c0ef06b20d4c69d822d01de0d2411e8d43044a117c2308e48844b151c09c80ef06a6044c1128d3308f20edc2e74c1786e226b2112c1d70449030660b807d01813a2620483050849328620283f387e61092632c76d019a28524b1c45f12c5173e68483328b9317242e78c6505d632821fac47b0b7616742bd818d07e933f62c6859d10920b9432b429b86e20dd414d417f81fe05fa61acc351891177e12185de8f931f243d0837315e11a061be837915390fce16f83f289f3353427c8dae8ceb18d418a46738d021a1433e867519fa19ca743ce891d0d158610d85609863115419383291b82142213dc27b17e5164e1b687be84cf099c1ec43d1853a11a4246848f0b16164c1bb83d11d1a30c467f47738ee60d0c74d4e9d849214e474c4dab8492096a3b9ce9d1b5616fc3b94ea186e63a82751ce21137d3a761a182470486347a6d5c3430486091c68f83491b563a741238ea186d60dc43cb4e9f86e21e7274ec3731b570d0c1238dab0de20dbc3324dab848e0d0c04887b506da1e62353c75701221a9a3b9c24706861d7a3b7cdab04b504d609a877306da1dba09ac36f06ea289a094c129026a006272cce590eb1389671288b08cf3117433c4e9b868e091c69d47c986e20dd43e44e998492) (q (ReplayFast.packedGroup 6 0x145437a8849123a149c5bd46f58faa263a28ac9630b4a18ac4248afb0a2a2532315c9631612272c1468950865311540f6833280f30f6c03c432788aa0ca41938dc103f115266148c650c560dd42a489228c571d143a78743051627722a4c375128e3274486451b9d8e2082270c77f06ea28d214acd2f0e92306469c407987ba01e20cacc4701bb24742ba4079821e0654112819501ba146c1a9890f045221cc23c85bb0b8a163429d8443052a1e4403c84e10a910a561b982948a370d240cac10f03290e563898a7916723a5450641958dea0e5406e8df508ee11e42dd853b0c56065404680a90de60dd44e68e7f0f360dbc6178e751671065611181950a3518ae31583730de63b2c1ad46f5872a088c06e8df5068611e42dd853b0c560dc41b986f30a920cec14281130b0a2be2379c7670fb21d4439284ff0fbd0e5606e8df508f616ec2c6839510e61bcc0548c3106660a1442486f5131d1bce6fa847b0b7614ec3c886f31262246c6c389948fab37d437acb89051a2812379ceab1d450e5606e8df508f616ec29d83430c560dac1ca462b90d62dbc4bc8b7109fe27b22c4c6f506d61bf21cacb59149a25b44f18abb10c50cee1228e1081bb043c06e41b385460f62087c1d508e6086c0a9821281bb0f8423b819b072a0374112810f03660d4c4b184790b72343c556891912ee24bc645895c821f08944b1835308f2170425d8229021e028c76e410f92fa20246d4893481bb0e541f083c3155211dc0cd896308f216ec29d80dd067608f411184a701e218ac2c4810f1c5516263b283751395043e1278d930b120d84379810f162918ae5f78d8c8677258c23c85c5088606cc4b9896308f21714221828d134e37ac40b428d88f216e469885bb0a76306c6c98a3d1c020cec52540dd92c60a3406e8991130a160c145895681bb03740788d7081bb088c11e84790b7614ec25880dd0b0e044c6928195889e37b206ec4a710ee27ec0e8817b047603c413487d5035a03740ca428d92c611e42e284431d9a0a344048bc512690a3623c85c5088616e429885bb0b3a20cc4f485830b0e0e6427e828d178a1b1431589ab1db6290a554c39507c22aa2556cc1914ae28f46cd89a693d329d42e284430b7214c46f58832836734fc2dd859d08b62fe42038d8d123a397c6ea81b30b0e06c40bd8d64872b0d0c1ca49739232387c40145159a7e16e4687845b123a14545fc8aac872b0e545f68245105302a476f439588ee088c254839501d209146e7439588fe16ec29d858d064a27a4414839501d2310a1cac395074e0ea41d887931ab120a64b98cd91d9a306c414403d827200f40fe4ee186e2294a76eca291dba091476fcdcd0a913b7660d875e9db7074437f832307413b663c98dc103f927a60f689e90665387e49781b11b6120ce419881d0d0a3a5442e4deb836209646f58e1e9daf092c5fc43d788c211e42e084bb0b7616742c3839917f2101c6c68e4d049e0f5a259c40709651106057844108d9145648e851497db1d24697875f17da35aa76ac49b10923b4e68c87bb06da1e7a68cc36f06ea2b8a4f4c28508fe16ec2c687491a6634e44248d19183627aa37dc6fb14a63a544f44ed192ea0dc44a74aeb968a2baa767c08f0741388e2038b9c99b31d841b989e8874314c4057820b01f20534286825d07420c8415f4cd586420392636c48b091a068a0a1ce2312f104c60548e9b0666050c0984c3b931e20140bd891a985f043c58b47918ea21f64392877d17721d9a24dc79106ea126a3ccc36b0f31309661d88dc922b0dcc3d8490f88be11844af429592f229646d589ec852302a40978295052204cc612400599ae335466c8ca5000a31b2215c90f0856171423e846108ba25fa487cd99185a2452452c9d5102230bc48747ed8dee22dc45287ed1772224a4adc45d12b53b2e1118eca9d9b2ddc4c24ecb815209142a481f71d930a541488e18995b0dc4486486f90a20dc443746e793e20dc44e840a58dce2b6c74a89d08133029409c812b013107d637b811b183a366448c40a5848a07d40fe80a51c31026612280991c3207da3a4ccad0e913b1e4cd84ff145d1d263a183710e9138160bd8914967f103c702495b88be11844ad4aa586da0dc459f4669954a19a275ec74d06ea253a06dc3e301b504c60988d089d77393c6b44eb988ee036a759ceb30f420db43de4eb386ea0dbc5724eab86ea30645854ea394620dd43be4e9f900a24c444d891b151e2652439cb75130621cc4fb8abb14c539fe4a983750ea139de09d80789caf0a4c0eb87929a6b11f469a8e4e9c470dc44a94d6f82761dd2670c73106da1cd266fc37506de2522656c37306ea252a632c95706ea1d524d1c82914cd259e4a6836d12cd20a64148a6109fe268a623c92b130a361c48a49738e960dcc4b94c3b86da23c24d8c9b113d130ae4b98371129930a63a5837512992e865b78a5912f221ac55d89ec96ef299c5bb887713f62aee0bd8be4955b306c4fa48bb91760dc445a4aa988ee0d6a47ec8fd06e2237a3d6cad306ea1eb2552c3750dbd2a7e09d84e492770dbc1ba8ae08f8b24ec3e247398e720dd446f4a8f9a7e171422185bb0a76092c2d88cad1b6126d61b68b5693630dc44e347c593621f124d9c37115a526c61ba8aec92770dcc74f4901864a0d02467c8e506e22402018c0310665) (ReplayFast.packedGroup 6 0xe2c2bf8276831b16343c587cf1bf61e72030c1af031a13c46ea82f900c1080e10184bb070a101407e8dc50e35080e23c85bb0a761e4205fc00912b611e42dd858d017e2874534832914c102fe4ad84790b76163405f895b08f216e469884771836066c4fe89f513ae247c14e80af1cea0a1419e808d063a0cca05fc7070d9e0bcc38140bd817a0f8c271800912b611e42dd858d08ee066c05f8203051a14541ba842b0d2e1a6c745869c8857256c717890c851b1ca43a6874b1d161cf2101c6f70e9e1a7c7178918817f11dc05e819b09c608c4004895b08f216e4298828d0a0a02fc0898587085622ac47588bd1d2a1a3a05fc0bf031e0f5c3568c1b0d7902fe23c83750382170c25e85c1070a148c1cf85bf028e05d4024802f034205dc45a8be50d0e249c10180be8b7f0f2c14e88d68a670ff40d58533005e040a282c50507ae16d633387ab0eee3a543b045058e661cb432e8e950e550a3623c85b90a6216ec294858d0dee17e45d78505051a0bca271c0bd08ee0666060835a8283297c6fd8a2c81830ff412180e90a6502f623b8141046216fc09b800912b611e42e184bd0b7234c42e0838509c616d475e839f0c0e2504498889b0ea2257c350860f053a327c4938e2f1c5a02445d1841101d602f4060819912d516d623c85b90a6216ec294860b0c1a18842da879a8c431ec43be866d1d2a1d9a306c8c3183622ba305c13708f216e42e083850c0e13ec2918c1d175e1eb418286688c0f0e7c27c84050af605dc1e481ad0342051c3e145238a4622fa271c95b08f217041c286f709c624fc3a78987131e1a7c4ae829d1c5a264421f8bb689c72ebc04684e30a0a2f0c14286070c161c340c787d88c1717041c08dd709d1181e370818f0f3d05062df813702820a4c14b83311cf5050612186a5028202ac75345f98fa21c0c2da86f68b7f11dc00483ee8a47306c45645058fae024438343af983a0a141d78baa89c71ebc04886ec88d3260c4bf898101fa25621d0c8491bf6254c1d0894e8877297c53180fd14710e8620288e11c610ca66868a2e85e7343437042cb88962332052c23d014904c670a813084a712841794159808a05620c7c4611c8105360d6818e81fb11a45fe400987c2002204bc58d180e0e6442487fd0fea0a1422f8598810f11fc2dc8531180e189441640698cde2ee4343400987ba0f6c23b819b00d2053404380970012260c4ac845f129a16942038984801301e4034847703360534043809708fe16e41e18461183a03f400486210d7a0c1451c4009878600242e284430b7216ec29d84b11772094c16586ad060b00ac29881c90f963b3a165c5050ca1094e5e28b26801319ec004885481fb307423084770336025c23f818b01fa1af40048a3881fb062c60e811308c211dc0cd809708fe171422185b90a6216ec29d823101fa38ec12481470f8d03f635689d5001300ac2dc853103921f2c04780af0742082c004856d17aa049204bc47f0b7614a42c685b9073221242cf8dfb07ae0a140f18d41057e117c4a34087829a11dc0cd806908fe171422185c3097a170425d85bb0a522ebc2df852303ce10fc21d8087130624ac34d8e890182025c5e28800812f181c23f85bb0b3a062c4c2859b1c99021e23f85bb0b7e2ebc2c68dfb1219010e04685b91a6216ec2ce858d01ae0e64424859f09fa0a1c142802d06660c7415f80fd010e025c27182530086011c19e85f8829b01e4034814d118622f4194888c829b11dc0cd814d00f211fc2dc8531112e1a3c47581b39d2a22aa0a6c47f0b7616340348dfb00f206cc034c3db08ee066c03c86f708fe171422185b90a62170425d85bb0a520f0c315860b14c22c9432789810e062dd422f81c9183a02bc6958093041604040a680690a1a0c141658d070249182e03c8477033618ac37b847f0b7616341e18bbd023e045c0f182870c161832312c67f1006216474a88168c1b11fc2dc85311b5a3804360892f0c4e1894105808f179a0032305c0790c161bda143c28707360ec2305c47f0b8a110c2dd858d0e4a1a7c4ae898f0c1a182c4a88d2b011e117c4c885a50e7e10341cd8d608e4b306c60c8a088deb0db45ae462b8dee11fc2dd85290b1a2ebc0f38981087e1cfc4a846118612341a28ac8971bf622421ebc47f0b7614a42c683991d5a2122194c3d711890a3604887af0ef63a543b2422586de23620d9c8e3116a224470388e4814b088c6b7822480f301e405281a98452090c0998774814b01e405283e100d706fc6dd822302660cec055832900d639820cac47108a606cc70c4189831206a2052c079014a39bc099833b0dea01e473780a50bbe02ac099833b07b60f8423b83dd0336065419481ad05190ca6099805502e9065603c80a50bbe04cc1028e60814b01e41ed8e6f02660654052429596822124575419586860a5423f8e9b0b760a142c68a29168221240ca41c39a321e7a052c0790266090c1ed8e6f07ba0f840b286a5065211dc0cd8dcb03862f5c28a811102ee3acc2a4896308f616e429885bb0b3a163476a849b051618ac74080a48a2b01e4121813307b639bc1ee83e102ca0ca40fd816f0312081430840a5814a28d2194c4770336112c2298329050a145420182c185820f62146c96308f215242e2844304be13847518d8d051a269a37ac3430529145623f85bb0b1a))) (q (ReplayFast.packedGroup 6 0x6cc347404388f216ec29d83d7008639d403443298b7614ec29482f910aa23ac5dc88a485f30f5c3f642a1810e02f41cf8073008200244ad84790b7614ec2c68c31015202c41998285109204c472e840f16ed04c642a8bb913a902f60438073008200244ad847902620a341f184fb08f2170425d85b905420be405e87090cfa341c18486de85f3170425d89050fe2341c18488de8543170425d8857165a341c1848ad2851b11e42dc85310b7614ec17981ab07ae01a474a88ac835713ec38080bd120504c62dc85310b76163461880a901620ccc14288490355021e03980410012256c23c85b90a6211dc06d82310dee021c17c813107c616e42988703164a3a544fa41318b8212ec098829d097a02bc33f86e10c221c32098c8591662184456a40db986202a41228dcd066502c609d813080e70104004895b08f216e429885c1070a11dc12380b101b6287450d8a131c061ae41cf828d046222cc0e48c6b04160c840a4832907fa07041f1807314320a8471c43299d72287c09b8606851b04cc0988eb881b702c4020800912b611e42dc8477051a036c12385c5088617041c285bb0a76256c23b8eb9026e0ffc0988c2704620c1430389ba860b13ec46886cd060a2a52146c5311a1e002423b8abd152e1b3c057828d03321bdc2978ac4851b2b0c5da8ac481630104004895b08f216ec2c685b908ee02c410a828d06520f8c19f839f07160a7464f8073081e1b121c5ca391bf6289219fc95b08f216e415ec4fb057a22fa194c4770012256c23c80410162085414682310b820e141ae81c90652303419f80fd063e293219fc43d147d0ca6004895b08f217041c280410162085423b828d06ba16e427d82bd8d7e02f451d428d8b820e142dd858d015204cc0cc812f02620a14424843a842b256c23c85b91a6214c43608e01147a10ac53440b18082091c004895b08f216e469885310b8212ec1c285bb0b1a11dc058821504620af40e083e3051a0e7c19f8329053a3974207869500e734c429880af067a110418f8072867f16ec2948c2d022614cc1ad432991d637ec46b428d87c60a341f1895b09f611e42dc853105e63a5418288ac85e723b41eb8b22857b11dc004895b08f216ec2c685c1070a12ec2dc85311a6201040588215046214a415e832905e630b4089860718321c4a194c2bd08ee00244ad84790b7616342e08385097616e42988d31008202c410a823112b60e7c0c584790b7234c429885c1070a132414e80af1d2a0cf41e5833f063e0524194839f1cba104420785c1070216ec2ce8371071616046bf817d07f20b841728cfe899310f460c8b38887b0e7c23c85c109760e142028e310c0e0f1c2d28113026e0ac42c28ad0857b002405882bd0e12381c38542bd857a002427d847712b611e42dd858d0b820e1425d85b90a6234c402080b1042a08c41828905087a237a182c5bb0a5216e461683051a6d10f64ad84790b7616346fd82470b7214c42e084bb061210a40d681ab026e0ffc06a42bd801202c45968e07165d085661880a9026606641998131050a21240d5821501fa0a744fb87050492110210acb2715a210142e641ab8e022c8c74a89f281630104123800912b611e42dd852908ee02c41fe81c1033208c437b8c2d022603560d181ab1a061f0a058c04101ae00244ad84790b7214c42e084bb070216ec29d85290b1a11dc21e82310dee30b469b802b05f2085414e84bd015e02c404a86e10e1a035418484c90852351c15e44bd8b7234c42dd8529067a35046f98c90842b062c56a8d0d042a34144eb443d8b7214c42e08381001230c40548133066604c414282f9123e2bdc5928dd716e90be659582f90e0d0d7645b88bf01fa230a179c69301fa1a2a146c69107ae1c02101c5bb0a5216e46a08c6a817b30741828bae8083002402080bd0406256c23c85c1070a38a41ba8937128e253c07e83e31cfd080e05e80090e8a1d343a78741073e39742078754817b0bcc02080bd0012256c23c8203051a31cc004895b07c611e42e0838506ea3a8c51680fd14490a362e084bb06ea0f8c146835d106a3a94544435d86ea17041c28c1b051a0ca64e680fd1381080e17980bd0012256c23c85bb0a76080c3b6871717721d5a179c32905e60d7450e432985e61e32146c5c508862bfc5e2884a84070bcc004895b04061de43b8839f0519080e05e804105e600244ad847906520f8c23c82030b810ca62dd853b0e462ee43b142f38012256c23c85b91a6214c419482f3147a1b04700842b853a110419f833d087a327c2498a7485e700244ad84790b720bcc1aec00912b611e42e2844306ea36ac4e5432996561c1c53482f99d2a27f2179cd310a621dec33587d70f5e0a74220824d0fb9010623b804106b502fe3cc87968083010405f418d925637ec49140bf8a923ae2030cd0d12a1010605e8009017e3ae4020818d0f12256c23c85bb0b1a37ec35d84790b76163442482851bf60e644cd86ff063a0ccc0468e751449010675c8041183630644fd404192b611e42dd85c3097a1714221818d06ea16742c6859f050e0dbc60d86a909fa249c12f804100c2397a146cc9f081e1dfa0c6c95b08f216ec0c68eb908f216ec2c6828d0cce37ec330428d88f216e469885310b7616341468d0d0b690a361cf838f0f2a0a740578e5d067e0cf4207841106ba) (q (ReplayFast.packedGroup 6 0x23469b87e7113e05ec72788c481b7002406d8141029211dc118817d07ba0d0c0cc83711836271a0cccb651c0e2d9a0bec47707de1dcc04b8113183a23741b8834311f5052623084790b7614a42c68849075e3ae46fd8c1b114505061a2800882630d0c69c40db80120d1406d846108f20f7475c8131116a0f5c51541318b8212ec2dd858d1bf6298c2e6840714cd036e23084790b76163406d81411435036e3b9846108f217041c285bb0b1a11dc11880db1456167c0898607012e28c206dc77308c211e42e083850b76163423b823101b6044c230858706863b8206dc607012e3ae46868a62812f07041fe80d48087340c0ba40419d4a210a004c00907ce0102004c043001201041a78096817b37a4075409792ee01ce1b88950801300240218041069e1d22024ccdf175100260248043008200244ad84790b7616341a780eb050a01a64248c2a809301041a7804880c3101432b82e1084901260248043008200244ad84790b8212ec2dd85b91856018404b88990fc60fac752889a80c3062c02180091da200244ad84790b76163442482850b3e00b41cc80430b3a14a403081171d16350460681cf195a13f4302894b05120b9400684f10a3a05f2030c043008200244ad84790b8212ec2dd859d11220fac650889a8093010c020800912b624b4497856f08f216ec2c6892b1092170425d859d125a248c65083eb1261010e02083e7009200244ad84790b761634021806900c201cc05e80ea80e701a4030804300e6197a05ec2851092197a039c3d711750186034804300920104004895b08f216e429885bb0a5229845348a3d00c220b405e80eb03e901861cb8627147a380452b82af0a6211dc03082310dee072463583eb05a20b5c642820b06460c845388c93062230f2034c04300920104004895b08f216ec29d858d00e6052409880db051a0b341cf85b90a6216ec29d820300d23a540c6c8a906d6229a098c13110920be414280ea829301cc0218049008200244ad8061059a052423c818d073e080c46d418d88f216e40d583d711f9052623c85bb0b1a0524142884915a20dc458e414988f20bcc1cf820311d20dc446b40eb9862095a05ec285123e2bdc1b886fa80e7010c5a04061848e0a42024c04100920d3c69c404980820024024895b08f216e4298834f00c201cc33283710cc101261a780490f520dc43ca407386ea0dcc36d40619d2a1d7a024c37506e62b3a021c34f00830104004895b08f2170425d838508ee010c0248921127a24fc75c80b1046201843fc8ea507c62502030c13707c6181c4a0404980860104004895b08f217041c2804900e6018405e80eb124a03f41f1893081d700240208043009201cc03080bd07c6010c03980610012256c23c85c1070a11dc25d8041009208c405e80eb029203f474f41498ffa3a941f1895e81d70e7c4ad813707c6181c4af8e5d081e265205ec95b08f202f40a480eb0fee301c49540eb873e256c23c85c1070a063414e83cb008a0e042dd85290b7239742088101029614446c58d5d0a8a025c304880101d60a1467f82bb00fe35ea075ce5d053a11e42dc8d310b7614a46a085991a8a0cf44b580eb035e12e20c6c959180e1ff20a4c39f0b820e142dd858d112617c42f788970fc60a742cf8287022a04741e5888b0296143412e832303a6039205ec4770462256c23c85c109760e142dd858d017a04640cc8149031906661428df31092256414e8c0f17620d6a0a4c39f0b7234c42e083850b7614a46a080e51c7a07340a4829d1cba35141e5814b0a2215140758926829316344ac8dfb128d04662c68514817b256c1d0846880c301cc02180410012256c23c85c109760e04497895d00c202f4401811907c6263a08ccdc50816264205ec08707c60a144c78dd712a101864ad806108f101ce021800912b611e42dd858d00e6261c4ad84790b8212ec1f18989129e1734203898c810f0ffc09b8e09178636cc1d180a70d3101ce4c3897f1bf6253a024c0410012256c23c85c1070a0e042dd859d0b1a11dc61880a901620ccc14280490ade0184424895908d233fc0cc8801129a0b8470283f880c316ec2c68061130101264bf8849130d010e020800912b611e42dd859d00e6010c02480871166287440f8a1b07ae28641f18a1f1cfa2662043c009008201cc021804912b611e404380bd1d7205241f185c1097604620a4c5b90a6216ec29d8abb1d7e19c208cc80d1d4a26ea05ec95b08f216e429885bb0a761b3c75f89b8810f0c1455e404981623ae2021c073008200244ad84790b72010c10a8049057a021c05e83e3073e11e42e08385053a0f2c0a48045193e104407e85b907020d74314882f18d6307408c820306460c84131828500ca33fc1858a30817b08541cf895b193e23041cf895b08f216e4635831f07ae291a043c5bb0b3a14ec41182f9147226741f18e7d147d012623c85bb0b1a30c405480b106660a144248a5f14720e7c64f840f14cd010e02183e3010e02f41cf80730012256c23c85b90a6217041c2804901fa397420783948093256c23c85c1097616ec29d8049080a16946e288428093216c5dc89d8808711dc1508231010e02f41cf8073008200244ad84790b8a110c2dc85310b820e141c085bb0a520ca414e83cb028e010c0d98c2d0406044c14282bb009205d40d6825e8367) (ReplayFast.packedGroup 6 0x37bc2e084bb0f9210a41878e651ca9075e1118155032a1e1401c823d02d20fbc0fe8d23052202ac229832b1c3106561118039047a06541518305188607640eb8ed8832b05540b4823d04461e1418b81fd06620f6c16641558f0a088c01c81550a820fbc11e81fd0272056c11e81f7083606520aac78504460b8c0eb81ef02ea05543c282e3044602ac70c8039062e0f6c151819b06620a82171c09d015600e429b8de307dd0af62388bd707b100f601e8e1c844f0a8409f406b80d60b8c15982b719f501ae67c8c55056a33da01cc06b057a1284113823d01520cec0fb844f0a4200e407142bd80d603c415e4111830a0442185cac715160c3455a406b844601aa17cc6d10d8e0c3436542e398ae0ac462c406b814a08f418e806a84af0e9c37e83090db501ae11e806b04ae129c1d48d2303fa113c62f82e31cae318c20042e387ae0f2c1d4817504ae348c2278c5f086208f403581fd0156344422a81d705f2061c2298283080210641ed8ed305e62f2c171839506162f74194847887af0e4c12b43cb84ae08f4253816104d10cf619e8c44877f02ec64843bd8b921e8c4e7884f15ce05ec0668c82875f31bc583432382a60c8a1d4c257047a129c0b48268859b0a840cd427798de255212bc0a506b60fa412b406b814a01aa12bc0a506b611dc13b8256844b0b3411242f99c320be21d3c307061e1b8a1d0c2bb1caa0c3c6ef430b8616095a1caca8d14fe0e0c53e438b95822a541c18aa286bb32bc0c88cca867f132c2cb433d99720ad465e43298b820e140be432383aa313218fc4bf19ce1a0455b42cd97b60b32185c27704460c2a18ec58f00aa02ac0fe430b847a0c2c0b680c303f90c2e15e839306150c462038c5c86170af425381030a420294035830b054210041ed82aa86170ef420042a1972e0a845d28c4e85e733cc67683f119910af6052835a84ef0d4415e835107be105c052827705e62f6c185888f15210c2e1138c9719ea0aac19b8cea85e72acc56486d112822a6472289ba857b0bcc1ef8417044e0f7c250823d04d20aac113823d02d205c40fe83310c46101c69742bb85760af2179c2f3122a2c82179c0a500d60f7c11382ab030a09dc1798588860b114c1d383a905f31e4c0fb42f385f202bc6468c91053a0bca17cc91b1312331c40242f39aea21ea170c46518cd0b3655f8ac8857b2c845b883831ccd0aee6ec8e691ccd0a865ca82b118950a461df8e571a45095e12b828d8fb60dbc5ad427788de12846ce425786a235aa112cbd9158908562898e17122106a666e847a82fb1e040be81f5039a082c0d48c6706de1e92105cacd06de1e52101caa515c20dac57641f586da0dd43e087a718ce1ee20e6c93b0f3906ce0a480bf817e0dcc1b78adc8357053c07e8ace83532ba453f8c6715c106660cc83750e39066638c836f1089036e0cc837501b506664e1836f0eb105f622f8e7106de39420a2c45b080e0fd20a0c277088a0b6a098c113032d002609880088057044c5de4009828600241a9802b1681046627e851909e100ae00483530055036e1b6875c8057002401580db1cee00ac08c80790281036e08c802b0012028c06d81450352336455d84f510d10516230847b0b760e642c1828506661d7c18e86fe81b7118408c802b01b605f400481450055036e2c180db0b0d05261ba836d06e21ed2092c19919c100ae09888db00120d4c08c8149001202e4092846108f61714221802b06e60dd46d589c480570eb40158e58824b052408c800901720eb406b8cc500573074230847b0b7614a469b802b039216e4298853b1576092474c8be50412022407d81250a0e02520ccc37504490526004835302922baa0bec9b115761c820a4c3d711b504c61a98008823300241a98a2881b7044c1428e9a81ab3b143c1409786da1a22039c0a70136144a034c3db026e0ffc1f380d48013002406d806900e60d0c4bb40698262036c3a480090686036c04b80eb050a02c423f85bb0b1a01a204bc1310232025c06d8e7908fe17142218149113a361c44541498292249c5e28e26829330ec48d8c0b1329050e6d38d72823300241a183e30231025e04b81318686002204bc0090ee6036c04b847f0b8212ec23b8231023204dc1ff83db07ce03540d681430af610a449e8975060e253a08cc00901b630ac192847f0b7614a42c68849050a0ccc1a2808d1d7237ec08c894b1b4232b204bc3dd08ee0f8c23f85bb0b1a1dcc04b81130b3e311a06ec4071b1a368c6aa842481b7002406d83431836306437340db81b600241a18a5706e228ba06dc0db00120d0c07a40db81b602c406e8131001205241a1846108f216ec29d817d1c0e21bc5dc86e682fb2e8460c83711615037606d80b101b9053e1878e3081bb00241a181310292118423c85bb0a76036c004834507b6118406e837114b22da42d28a16829311dc11880090ee6036c1ff813707ce0f6c06a814f0262345c1a184a882630f8c06d40dd8a3628d204bc23107d6025a06dc0090686036c03c813101ba05066978b3f0f8903760988d0b0b761634075828510920372098c461001204c41a1865e826311e42dd858d0012212414280eb0261036e06d80090282118423c85c50886052448e825a82930f5c4938c191c49050623084790b7614ec4d1846108f216ec2c68849050a0c9429d85290666))))) (q (q (q (ReplayFast.packedGroup 6 0xe48e8c470aea1e3a000c0350456051c0008009000629dc4c98b8d08ce282c1ed8e871bcd000e00083e7000202c40a38035045600240f781e100020eb40a3813b006a08ac0048c8702e6105c7438cb300d6062c00185011ace0ffc01080f917e6174429d859d02de059471a8cc302ee36bc5dd8d05140d008600489331442119c010406b8012321c035813302422fcc2eb844304b206c403a417387b60002099c00914e624cc075840708ce2f9a090c00913160bcc43e824d13b503e600482f30a6a19544c5407590fa102c07c40519cbe249a010cc5d061228ca000c147006a08ac0c380091d0e321c0008b871706264c5c68a0b073e346c23185910ba21bfc1b18b5e8003051c01a822b0012321c0c38e87082e0004157822903c201d40c58133196601440108a7a80a3061c0a38009006a08ac7438c87082e08a40008075026632cc0c582af03c20484010c16f02ca05cc6688cc318b606d4010833f00a10486115814703c229cc5368a6508c62fdc0b7817319a206dc62d4075801201d207cc0f90aa2201a07cc24d04f501d615781e100ea1c4453b899314160d147578b3680eb321c07c8a0f170a196c5be88890cb229ec4cb8397036201d4235854b04b205e42a6858d0a761bfc2aa8b99077609c408e82e90116155a07ccc87032a06440ec81ed08c6102c5f983971b0617442e985d518ba163425b84bb17320f241e38dc5005a0ba407c8ea902420d2c2ae41ed931621f40e881b11b6229ac2a6853b046e0d845aa41d99402206c2058bf31a4e37120c8c30513f2064443a419594da299449988311352102c5f98d8303a217442ea853b0976362411a41919542175a0c3c3e1000103ae0048a73126620c427f89a880d700244448a0f171a29ec4cb8e1b1871017e1a78d3a802f1da41ba89ce800300d411583ef006a05cc00b805f000204cc122806b03f6112c01a845302ca07ca035c0a90001017e00b80010152065200bc0eb0001003e02f80bb002d00060c88035045208ac0a3816f02d605940f681f1083600041a18c8701fe003c03582430c96061c0fb805f033101ae0fd844b08a60b02000cc8700020d0c07f8333051a08f41e7806b03fa0c040ec896104ed08f6224826683e3051c00441ed806a05ac0c88147045608a40f681f106860cc407f8009190e0004124806b060207f40ec823d12c20c44146427783b20c4411e4249879a0f4c71b423d85c61c420fecc99187e0acc64d41f98ea60dd44aa41f783321b940248eb3026a02bc03a83090415076659d8715015e265a0c8c035045606441f74195848a37320c8c0350456051c0ca803502ca05ac0c881d901523a6c284844b08a607ce0f98e1d00ce038a0f9c41b07b1076601a822b028e08f20c8c03502d6051c115823d0152373474d40998dce0dc451a824912ad01c620f8436806b00d404c8245028e0d4c1ac823c806b0764142819100e200d40a383e907c6245c11981f2833f067c0fc41f3807a07f20ecc31d03230cc40c8807106a2051c01a834f07c603fc0558009190e01541a182ab061906460a38099048a03d2038c3dd006b00d41aa814700e20b320c2c009111200245c58a0f14f62ee44cb407187c200d60fb8351030a00d40b681f707be00d41a98343013207cc09c812b0b9e0a1409d8113048a051c0c8403583ee0f7c0a3807103b200d42b341d98012321c198835304ed01c604c81f707be051c0388e8d03f101c6121824501560e4c004807103b10c761938332861b0e4c035430b8616093c126899a86172434125892283ef051c04c824503ee0d6407a41f7828e02640cac245047902261a480f4800b323c65280890009061620b814703ed049e0048c868247112422382828007048c001812682ab27c452e824912f902660c2809902aa00440c280a91b7d010e0ce8042830b06141a98194860b27e45bc8a6516fa382c5b942f380123a1c5c28a6d1822262a0cac185032a0d6469d4195830a028c3ba813b02260d244b18547050a16146994185830a0fac0c28355069e0652171c993015e2cda0c2c31d03090b3620b81f78012321c7438cda830b06142ef814703ee0d441988393040a00240ec41fd80121b920c2c1f7028e0d0c1a8818503fa151c089813b050a06460c88c8704ef00f4372419192c6161424d418583ee0d441a1814706620e4c6888185001209dc3728191075d0a461a38d3a847b002469d422387d20d6a0fbc14701e907be58683750fc1076663781d78f460dbc5734147828e0d3c01c4191877a31bc0578ad8828f088c0a38039047a07dc22a8ec90665051e01c83eb0152088c0c8832303ae04ec089820d028e1f246978d33013e080a0c8c03907d607bc0ec803906aa06420f7cecb0071075e01c83eb00723b2c01c83ed03ad07661f0803883af0e7401c819587c206463e48d3b028634bc3af8517040502966b587c91a7636346974039844600e2037c553034100e60528039047a0c7201cc06f0072088c0aac133067501be01c8223047a20a201ecc35191d00e601e8343007100f6111810300720d1c01e823d153e1e1408783ee807b00f41a38038807b05540b48039064a06540eb8155037e01bc0d68785062e088c11e82551a46112c01e84191c8e06446e98225084e16ac2de8def061633ca0c8c1d9075e3a1c1798cb1199a31dc0c8886c83b3) (ReplayFast.packedGroup 6 0x20e4538401780d60f8c03a838f01ae00041a18bdd08f616ec2e0859d070a12ec090801717ba11ec2dc8d310b8212ec1c285bb0b3a03e45fd8407084a0bc403080a10ad20e2a030c061073e2f7c1e3827301470d7c0a040178146005c091c061136903e66ff80f90b9a0db40c041219bf204441b68aa7162e2d4c6338b5882232b5c5858b051512319c57f40a593b227fc4dd8b6b13c501ae1f3806b00ea0f8c23f85c109760e1408880a5027e1f246b581ab0f89029623b847f0b72343c2e084bb066a04fc3e48d391ad634bc05287c5029e300474481b5180a18dc33a411180d60f8c23f85c1097604fc69787c90ad235aa035c34f00d5043e56d8b0301fa2a3207fc9c910722b8207ccafd15c62dac56a40a19096272446f8a8f145901ce2288073066501d61f38075037e02841ed847f0b7616746b48b4104063314207839f0b5e02c2060c0a701c5028607883db0181027613280e91c9101d61ed80c108ee01d4078809d0916121407c83c108a20e8c19980a1014e026c10a40f981de121414b82931c2e0ee4488835a813b0274060824104d103ae5a08d6917fe080a060c0c1000201ac1f1847f0b8212ec68f87c91ad604fc697875f080e116c212809f1c5e03e2035c34317ba0f8c0358eb281830f8c12a835306922f7423c85c10b720e1425d8d0f0f9235ac09f8d2f0536101c0d58ad3173a2bb2038c31900e1027610e807480d3091c0df80ef00d101d603a809d028502f64488371112901d604e8075001230840bb846108f616ec29d8ebb198901d604e807500120904000846111b6072423d8bad0b762d0404685291b9a0f6c6a08c0d040502c66ed8d788157239430888d481471bd4584409d80ea03c400440999c1201cc5e14075813a002403a83e301321f2204ec00900ea0f6c610809902ee35ac27c87c481330ffc074890880eb0f8c03a87c917da01d600080750132238c4a987a1031e0d4c371409980ea37d423c85bb0a760dd4379407587b60d3c6da834300d71e0403581c3039a36dc105406b86ea0db42d287b9080a1eea02fc30f156e0c2457a40358ece0dd44e6401790a228d45818ea51611004e5138d951449000e1288d8102fd0006000810f0006004c2b080348027004c03a83430521004e0018035002e11bc0ea821302b6000c01a801708de004c0ea821307d2139424483ed055a059c1988351062e089a00bc07500be005c0098003006a02746e081d5066202c41558122802f01ac1f5801301460d6c001803500d6139400b8393091e107c04c401780260cbc001803503aa39bc10984470222005c3c9406b8006004c03a80ab00d623ba055c03509ca123c055809d0a2603aa009c003006a075428f801308de02c60ad820e8027000c01a851f1a8603fc03a813b027204ac24481d50b9e004c142845907d6126c3c081130182162c1bb80bd02d202c41e881f5160103fe0a38003006a147c09d83ef069e0d5c07a40f9861e1652075c331078103360eb83750b2503061da857d072e2dfa05ecad906da2c62058cb7f16660f445cc407580ea39bc000409f84ae0be203ac0750276000410d8a9f091e027c6d983c10a3e0e8c3c9409f80ea04ec000821b0662147a03ac07507ba0004001809f068618ec0a380ad9a5e34e46c3875e813f051c001800117ba027c23c85c1070a16ec2c6863b00ea0fac24d817d09d202c40568a2e81630dd468687d6815b2c2456a8c9d1395027e31d8d2f1ad6027c2078202813f2f7423b84790b72343c3af8d69026a092c24b4099891a058421b40798e6e027a03ac0790002000c31d814708ee01d47598135033206c41a180a480eb11dc5ee84790b823acc09a8199070a12ec0d88d07014a0d3c3c0817d0612070a035c34f07dd004e19385cf1c1e004c0cf401786620aac14140038436000600083e3028e000c01a822b024d000e0018001018202640a380350456005c5078b7d111206145c58b0d0a7e0e342d68b62802f00d41158099002e2554115836d12dd005e001801701ae02c403a838f00d60744233825b1d3a01dc6f3854f06c20bfc25a8e91041202b41c4406b806a08ac04c89cf06da279200bc035045602640fc80b100ea00d4115809900060e3c00b80bd0fb617842f1872700d61f4a05ec25b1d3a153c06684b51d220d0c58c40b180ea026401a822904561ad434186a30e1e14e427f4099800201d41ee80990aea26342858d4c81331dbc03ac003000203040a38035045607c449989a914f608a4361800301d614f425a8e9106862902035c1d108ce13fc0bd853d0a7e10b42a58bf7096a0e342eb81af082611b42788d3d06be0c52001c14700ea000400189a502ee00d4115814700d602644f7897b0162296a04cc06b0002000c4d28177028e026405e89f117ca25f205ec1470002000c4d2817700d61dbc04cca5d134224a422d8d3480d700d4115809900d502c629c8d048133051c4938a288007051c001807580ea05544898c6080eb02641b8830a800700d4115800311dd01ae1b8836b15cd000e00183eb0001000e01a822b028e01ac6da800301fe01d4493847d0b7616340a380b106e2343452a40b1828e02f451640759b6a11f42e2844304b6197a035c3dd000100865b68a44800700d4115814700020f7469d8db5000611ec2dd85c51a72036c3a48203033214ec2218ce51901)) (q (ReplayFast.packedGroup 6 0x7465e801100da32e40318c4519760adc01186ef05be09bc05d406d866232dc00e8cbd0562031403640bb97221312036c01117d61b1c1ad809f05d631a401b82011d2601b200ec01d0631009e16c86e8803b0d5c1a280110dd632fa008c02718d202ec6228011197a32fc64480d1055e0b0c1648cb902aa32dc19b801c81a300446be8cbc8177004465e80b901ee0b4c16a8393178200ce1c983e9062d009e019802701c2004465e8beb017610bc18b40bb80220b4465e4033802200a61c98cbc804f06740144011804e00440ce8032804f004406f8c79004e004405c82d7005d00ce0088029804e081463c4027988a02ec64440118172004465b8c89059e05ca008cc6900f602e41758029055e0ac415b8cb9188a05b402a81711956004465a8193004e0a9c26a8cc1095a06e2014cc6900663114175802902ee13bc26384c5099e0dcc219403398d205e4008803319560bac01482d702e232d401384d109ae156c1b380d119820a9c7548cb882f302e4273417785e232fa00ec26d003a0a7a0b9cc45017605ca0bac331196d05ce1988c7882df05ec20382350b4210b421c85d70a1d05a620384ed1b4505860b184ae825f02a4097414d96aa0db4580414788ca101c6c2406980021bda021c3db18420f140df813700d2010a09dc1c9049a157a09ace4319150186030813a81ab04e460e4061828e2a4c1f1814715260f9406a8a99153a2a6c0308a951a7e16e468785c109760534509813501e22a420a6c14d1539057609b8012829b26bc0308d4f04961f340308a95081e2a5a0a3c061152a2a744d7814702a2053454c4151849609ea0a6ca9d135e051c6c383e91535051e03083ad153a353c54a862f0c5a284c0a38a9b033611ec68a85c1106e087425d823f029a378454c414d97ea102c5e34147829a0fa454c822f028e2a5a0a6c9af00c22a5411f88370293046c6cc852d06f615520a3c061152a2a7425084b319fa29f20a0c3b30b5104ee00088c88273044c009406187be2a6c030813907b62a4a09cca9707322fc454e406187be2a6c54b811300262a4c1cc8a9d08b634fc2dd85c10b06167425d83dd1532018453e406f88f634fc22e8ac080bf111c229815d0421003e05e8008800b0834111800501da0d6c0b3816102b603d4007846f02a2029c684820500dd003e18b800f18fe2e3c18f82bb0276017a002c15307de11bc0b3800508aa0aa418b8153065a0a840a4400f862e027c3758cf0800b054c1f780ed036605440c1815b02c2059c0028331028100160a483ef062e0ccc6f984811766105c20080d7062e15dc09c8005001e28a4437824b198904e618b809f0272333c0a68c748283105c06f831b0556051a076c141069e03b20b2cc07119d055e04c8d3a82ab32e417d8cbe81db03b41ad814f86a205020a4c417044a0c7c67a403180aa0b3c018414785423a14112831f06ba31da0a0c0e7036504fe0ab81a682770aec18483a0825304a40d041398ce619c209acd8f07223002099c0a7045a0cca095c28b1a023432093c5c71b89048e420811b11a9048622d8c2280cf019c06041198346041c0ba40a384de028a05ec0010179043e2528e9681bb0bb46f840bd824235a408c810f031602f41b8836b129203744e1410f817a0dc444888a30246156206ecd3f0b7214c42dd853b08b6093c7298132817b048405e8d3f0b7214c468785c1097616ec29d811903160954087812b024e252c31b863501ba04d44e24127817a048408c810f0256049c69f85b90a6216ec29d818b12ee27ac09ac24f02673a2c62084da82573694578410f824202f469f85b91a1e170425d81190316095447f85fb0bfa037447f88951a7e16e429885bb0a76116c454824f03a2043a093cd3f0b8212ec2dd859d08b62e6a091c37d06e2236208cc1210163236c60380b0817b02b425280bd022303a474b40bd824202f40888461119e04646038e5310390446088889c817b0fac1d681211d72049c05e83dd0b6634fc2dd853b08b6048c68a8e531d1621e2091c6f709fe30ca05ecd3f0b7614a405e81231b31049e69f85bb0b1a063468a88171bf6203a091c3ad017a1ffc1b88d150ff5048607880ac8233301c4414111980e2022087ce4f0a2e35dc10340eb805602660568098817f054c1d540ad800202fc05680eb021e23943d289d10396044422f834315b504466a480911aad043e07580bf1a7e171422185bb0b72116c088836f021e384c4e141118f3e1cc46af8758821f22d44cd8c0901220d4c35d40ff9b0e228a07cc1cf023103ae07c837501b603ac07f858308be116c69783430f6503fe6c387dc81f302fc1ba84e10ef6116c2c180eb851605241a78780817f03b412a829b017d0296184873f014311cc0a984031aa60ae204cc013093501d62058e5c80d700040924061880e0fca009c3db0025005e1ea82ca802701d40098cc501d628a41258d6880270d3c03583e300ea005c04c828506862f7423d85bb0b8216e42ce8381070a12ec6878d3100c2004c0508123021d028659a8ac51702375c584401380ea2f7423d85c1070a16e46878d3100c22f7423d85b91a1e170425d806b048e0ffc03a80a11b46363420381ad034605dc27c838b0b9a004c07f8ad2814311ec2dc8d310b8212ec07c406197ba04446fb80a500c20db45538b5318ce2c5a030cb3116b2) (q (ReplayFast.packedGroup 6 0x17b472785e880af015c000808880af16ec258805b00ae065c089853b17c2010c05e80130c31022602180bd0b7612c402b805b0bfe04c40098042810f01c42dd80870112026e2ce84fd0a76026a04ec01701d9026e04d86f68113016402e8219194d021e00085bb010e022437b85bb0a76026e5f0861c8113010c02d84f907b613ea043c53b00022f8c2ff4071810e16ec29d800100e1021e23f804280e317d45f0861280bf19341b8863e8087010c1a8864706da18f2021c6330c820db431b403f800205940008d1511b500de05c83dd07d607142528e6b01da0d0c0384019818e00561a280170ee60c941a48347002a0ccc0718233007e11c407380b502060d0401b8279003100fe1a2834700be00fc132809d01d23a5c1f7403f80be005c0218015064a0d1402f833304660d1c081803e80bf0d0c1a38017010d00561988773068a0c9409980e90152026c1a38089021e06fc06f805f002e0c942388de303be0054086812881130cc41a183450692030c054808d068e005c05a8009190e334c6248089056e0c6466b408994422b2c4a1813b11a5021e00488ee80bf021c1f74037868e0d0c01b8e48807f043c1f7403b82d6163c081401985320cca00bc019002e11d419280e9122200ec01f8109017d00fe23a8017042d00ee00b80e9122211d41408900803303a41a1877300320d1c5c9821d006f0f8c254401987ce005c0748911074a0ffc3b98325026e006414b8333006e062200cc01701d224443b9834900aa017c1ff81370231005e00b8773003200ec0608017003200fc1a1834702ad006600b8343064a0ccc05381b2802f0d0c1a3808907fa0d141ff841b07de076c0ee80190546005c15e408981c2113c06c8d170111038602980d98686385c227848b01b2098407b820d020e056c63640d9869203dc245877301ea038406c80df1cda04fc10640d9864a0362070c1db09161dcc19280e081ef122c0ee81db0ee60c9400c816b01c3062410280d99bba150a063c343036502de06388da808b011405b40d188be2172064c001003d031e6cc8cc4818b167c37b40bb876615345e240b5800208c2059c0c50d5a02d42dc8d0f0b8212ec2dd859d0b1a02ec35980b30d561adc35a85d90d620e642038da30b3e3a042138425070e051407d8bd0818b0f9c01480bb0d6602d42e084bb0d521adc2ee83db0d5d02ee1f186ad0d6202d42dd858d07d600a46fd86a8816b1adc69f86b481670d0c662409784420d1c1aa8004812b0fa475a407d87ca2a0a014c6cf00520d4463d4029805201f475a83e31d861b4c54186d51a7e301c2e08671048e0ff40e083dd1c72103c366407d8da601f454186d51a7e0e6422d84070b7617042c1859d09760fcc363407d9d861b4c1d686d51a7e17042dc84bb1a1e05a436580f10d72372403640639a7e101c6c685c106e62f3c1ba84bb00c61092033c24700cd01b6541806d07ca01fc75b809507c6057403e40959d6e34fc2dd8529012a004c08985b10d4e07aa04ac3e302ba025c1ed83e31d6a0254037409782ba3ad412084a7043a01f41ed82250e3d02562dd8529010626fc4cc880d036201341ed89b6810704e46cc407f95720f8c0ae807d07b634fc2e084bb0b76167475a8225179e10941c88cc5155e2ac473e883a80fb3ad44df8841158a0f6c0bd84f9158101b6541894500da250c00981130b62242a036c93706e20d4449c406381020bc40b04053843a13da027c46b08160934093404d88163642023c355069e23ba019c113013100a60008027812e1a32012c84d081e212a011c5830ded007e47988f4803b101c2bc401188ba06a41e4400b8496149a003c007058a00a2003c025188a32ec02e800718f200440118cb7004e0cd465f82f7003a0adc65e839319120c6c0418435001601f465a401d804e001c63c8025188a007c00880530039009e01482a504fe008c0038332804700a413c8023066a0a92011c00718f20094622801f002235f465e807f004609f400e4023804e00a46f983df0045009e65d801106a60d0c0134025806600a40038c79058e03240178c69004a03646514033800e08cc5df8032805300a465d8cb9008e13ac00d84d3197e0da46514047997232240038c79010600445e48cbe8053001c63c8c89010632ec65c82f50022011c65e804d196e0b9c6348d1d0c3600a465f404d808e32f41648d7c808f32ec16f8cb7008e01fc1198c44808f0c040038c79197632e417a804700ba00441198c45067a007c02780b7098500ce1c980c905a600cc1ad402997920cdc279856309b9009665e807b000e31e401280110052311465d804d0ad500a61198cbd000e31e40128011196e10cc26884ab012a001c63c80831911008e13c8e5b06b500760038c7900220cd405a8c88800f05d400e8029003a018c622817700da00741c7801100461bbc059800680db01b406f8c6880db05d400e80d70022018c62284df0051018e1a780c280470bac1008c68803b01b400e8cbd018a007465e8331196e018c00880bb018e008a05dc01d197a0cc465b8063002238cc011cc4500461bbc26282dd051e09bc65d406385620adc65c8063188901b60368331196e007465e801106ae0d1417486d680db0cc465b801d197a004419a806d055e0b1465c826d018a0b5c622802301761bba062c33105d232da036c331196e) (ReplayFast.packedGroup 6 0x13e02783db029a00a457388ef002a0d3c02d8b19002e03f46e185dc809f00a443283e316be279402d8b5b000223dc0e5816f0496293c07888ee8053013c014806106a6198a030c3750052013c1a986d88053013c014802b869e005a014c061019a00a40358091009e0e3c7398033174d00a601480610f7e000439a83db01d61eda014c06100c61e9c3df87b9005207fc14e804f071e39cc23e85c1070a16ec294858d00021cd401587b7072e1cfc33c8101029609d4286402b87c61ef407e87ba8053000439a802b0051018e1a1804e80c30d44027405d8732136202bc07113c5013e7508884805703543a34029815a017200bc0d9002e0f7c5428111005600a400b804f101a015c1a88af280af398c0a880f1103d013e20584210786018c00b804f0f02091c2488417183e3054110801704a63882027c0170942127c60b81511d6100a6027807d1d6a00a400b806d0a4a046c0e381cb121611bc1108078809f00046fe404586a2236a014c04f00de2a0c1cb800108c6005c0148eb5081637442fb804511420d1c2c88d831d1e074402b80610ba2047408a80e501160c842c68b9905d2031a014c001002e0d6401480651ba222ca027c017009e0252031c0d90002231c031810d091e005c243807f1506365c75a848b1726037c0858371023220fc41d834d06a601b403080dd0051046606f848f090e01fc54180171b2e3ad40d8806d18a20d44260410b81be123c245848700fe2a0c5c980171b2e3ad454388350362314403640df891e005c243807f1506365c75a848b1726210456281b101be30dc4df40df80da01fe00b809501be01fc42080630176288a03fc06300fe284403f80df106a046c543810b135901fe00b809502320dc406f801707be048c03f840b028101fe03f801682473a0c00b411986e2018c00b8351142d037e06c84c101b2371c06c80df02322a042478017090e127475a834700c2388c2eb84431c26305a08cc0df075a03641b8848f002e121c24e8eb5068e01841ac802901ba24e4110800481bb02bc06e40df80c6043206ecdc91c1a14ba06cc351002d01fe1a88aae80c7018c015407d87d2005a037c3e5002d018e00b807d075a108400b8253080100b6040815e8057025400bceb70002005c0318a8308fe16ec2c6802b018a235437b8849005a11fc2dd858d0b72343c2e084bb0b3a0d0c03080dd00de3ad2015ceb700c62a0c23f85b91a1e170425d85bb0b3a163400b8bbd023e01fc07580d9002a0184037802b1d6a037450e8d871371037642484071b7a051c06e40d99d6e018c541807f08b6301c23f85bb0b1a16e441f884907320a142cc80d880ff2a0c5de811301322a0c23f85bb0b1a2b144248285073200045de81230a5216e400a8d4100c2117c71e89be80c73adc00b8063075a0354036406387c63ad400085f70dee01fc397806311a901fe078800102ba1fa437b83e31d6a22cc0d88d8d11a9005e00b807f1505005e75b800f0002130446380171d6a0f745428e8b182d005e75b847f0b76163442482850732000446385c1097616e41d6803f01be005c030845f0b32305a06fc0df107606f441a4111951a0db402d410d94220db450a4049824a3074024410988fe16ec29481078066366207bc1eb1b321d8c04886ae81e72b4c1b68b1281cf0d444d98b1e80cb08bc01b404d88160e5c0ff847f0022013464085c117760e1425d8d8b176e363c177808100c9038e22a81c703d103860d88d8d0ded02ae05588c481bf2a0c01f884081b3203400089bd150626fc68a88a0808b235412788a08087010c02240638086018a063c0430aad03060218162817f010c21140b98086056205ac0431ac1019602180648153010c13540a78086097204dc0431b710036021800c8127010c131404b8086012a015c02b011303c404c406f87ba01bc2dc8d0f0002022446a86f711a2344c1a180610706232a044c0890126128c08d8099022220f4745880c81132ef400088d51a7e02242dd40938002044c1ee80890b7601ba044c58d0a5203142cf8d99137101c61f189de80bf23d44318c07169501763db837515bd016e02d8aab069e017a02dc05b16c60d64038405b80b62d8402e83dd16ad017602d8b6108fe16ec2c683e3169e3434574405b80e201740ff800111f202241ed8b4f00b60a2c574408996ae000447c847f0b8a110c0448a51178a219c0ae8b4f1d16279a02ec00111f211dc4b8805d183a04e45a7408980e203cc6b4407180be01c45b180011ce211f42dd852911f202245a78013022636644f340898086000447c86f90112023c049807116c639c423e85bb0b1a19245748bbd1a1a0a2c6fd8287022e2d5c13183dd0b462d8418485a50bb60bf420a408980e22d8c0008e7108fa16ec2c688f9174e3524089843f00262d3c39f8ae8810f0c5c649407186a2017e6b18b4680bb003c5b1405b92e20d645b18c0710ce005c58d89dd16b9015e2338be88087010c02b80598b7611fa02bc05d0a76015c02c805b000217cc11c860280bb14ec5f0861506da185a02bc04308fe015c02e85bb0002026c321836d0c71017602e83e30c3d017600085bb0a762f841f1801e80af01c404385bb00ae017402180bd0c9e010c0ae805680bb08fc02180bd0b3a017402d83f70ca60224253805e81132f4c5c9405780ae17942dd853b00b6)))) (q (q (ReplayFast.packedGroup 6 0x2c011803908fe1714221800b004a221c695800b08fe16ec012881d004614a46d080510b1a00ac5de811f022e17ac44380930b8212ec05a8059001a10941818850801b002c056847f0b7614a440e8da100a217ac5de811f022e1634015800d0a3a02a46b688870a76035c17f840905fa159428180d306ca0ce41a1885c80b3109c05f842880570a1c0154051811e0d4c342404b8736069471e402588fe1714221825f08ee002c011805108fe16ec29485b91a1e2ef46c381171032179c026881502a6116c08f858d03fe06d402c8495081a012c04d83e1000e005c10f8287016602d40128d5080b311fc2e2844304b6002c23b8023071e014423f85bb0a522ef46c38819036a013440a81530bce116c08b811f0b8212ec2c681ff0926109406082f10ae2012c04d8007043e02cc01281e7087e073c1d880a705d20a1c18940258bce045c08f81e3011e029c1a1839b19aa2042011c06910dd002e1ee802300160082011c059007e0ecc011400b80b60db402e8851101e0094005405d8046301c40583dd1d1620aa011c00107ba018401188b500ba22fa030c8e5120e0176027891e804703fc1a7845b002e0a2c0114039800211fc2e084bb003e00e43f9834f015500e601c847f0b76007c2e084bb0702163422d804d069e005c02e8d87116a22fc2d2804f0149017e18480a080bb1f9444f8611114500ce000847f0b7614a401980b680730eb41a7803880b70dac423404986c20082008c39f08fe170425d81ff09f21014718857b01f60044040804880af21e44408871009a220a024c15f03750026000800900ae044c02440098012016c00080f111b5016e01c80d5001203c40a14057802600e2029c36d004100e601c8008808f0e0c0104039817a00843648039008e02f469f8053004216e4698834306da2b4469686dc80a702f44b34047817a2baa01cc0ef007202f404c8113183a30a201cc039017a3092014c36b0043008402383470052015c030804700ba014c00b805b12ca2c3c057805f061201945a1405f80ae01740238061045e0194043405b80b6017402b805300c2005c023830700be019c1bf822f00ca0c5c6784067808e0f94588405f80a6018400b830700b6015c023828b00be0f7c03280e707f62c5a02fc05300c2005c023805b00520dfc095805f07be25a202fc057192a011a02bc04706b201ba029c04706a2014a02ac2a1002d014e023834706b200a44a489c315ba1b645668e4500b500a602383df005201741014029808e00841f483e5000200a45a588f513c6094c0a488628053011c1a38021008e0f9425080010052239c4e98b110396149402988528053016c02383e500c2005c694802906a233bc1db4029808e00841f2806d005100860108071146e011c1f48a4d00aa2924030801706a22914694805a80ab0f7c023404585260a5c70b4021800200840228046804300841ac804680430084035805b023614ac02a805713c5015601080bb00d5008603c8029002a0174014807900be011c02a80211b3e008402d837f00ee3792010c05d00de0954587806712ca00840e4857308d9019e02f805d005201e4023805584420d5404b810300ce015203cc05d00b6217c0388853026a204a038c347008d01be36c804706e20d44378406b80ba017c575406186aa011a02fc3e5008d01761a8804680af0fa4023c05b00be1084030805700c2011c23f85bb0a5201740358d990226004c6c38a4680d70184000805f07c623c2030c00100c2011c23f85bb0b1a01ac03888d91bf601ba038c061008e11fc2dd858d10920a141cc85b908b61662035c061008e11fc2dd858d138637ec00b834f1989018603083e300bd01865a4804700be0f7423f85bb0b1a01845718b511a1a00aa030c061008e01a66c38cc480c30174525405f808e017c0ae806100d200044784069808e016c22d806108fe170425d85bb0b3a01a400088f517362362034c06900c3017c0c5804700ba11fc2dd859d0a5216342dc805b08b60184526864516b22d2c5de83991092047c1428ae51a82361c14482e501f20afa030c06113c20174023805b00c2267c6c681b513be017c023805b08b611fc2dc8d0f0b8212ec6de8da305e2062c2dd859d177a045c5cd8e810c62166a030c04700b6116c02e847f0b8212ec2dd859d1b0e291c5258b9b144d017e023805d00be01c4030806b104a218402d84070016204a035c04700ba301c523806b1691018603c805b00be011c23f85bb0a5201c46cc89e11b1a011c23f85bb0a5201c46cc81e100be204c0d8806080f304e4023407180be011c02e800111721bdc3f7806b8362363402d405f80be000447a405f808e078402f8139008e11fc2dd852900d501be00b834f11b501ae6cc89e280c3017445c8d99133d0176030805d005201ac036c0f1167901ae0308b4500bb00a4078800111b63314030804708fe16ec2c685b900b6116c5a0805d0529018e077809c80c3011c02d800100c2004c0898cc50b62236a030c0f10051013e145802a808f016c0308047002e018c1bb806b009e0532035c029002a2c641708b5a809f011c573804f169a005c14583dd16be0c246018b5a80c7005c573804f169a162c2d38d0d029a0f745af856916b50186030802b11dd0186573804f169a0a2c00088f710ca046c2db89e4809f2d6c02783e316bd) (q (ReplayFast.packedGroup 5 0x18c001400d815a003c008847f0b761634294801508aa071c0ea8019001a21241428333011a368445a8ed711c9006645189cb03ce352c4244015802a004423f8019071e16ec2ce858d01ae00344248407003a2fec6f882f1014500662dc8d0f0b7616740018019002200ac00d8a2e802b2c2423f85bb0b1a167c089850911ca11fc2dd858d10920a141cc89d108fe16ec2dc80030032166422f8ada802300440018025002a00b41ee8037146a28945168d3f0b72343c51780210706172a01bc0e9021d00b60018025002228c403180bc804b000406d810902490046012801113a10096008802516160f747458b02804b004400088e4802334fc2dc8d0f0b76163400180190022006c1cc88490b3e0a140898099025e331422d859911b5006e56a8aef1916272a008cd3f0b8a110c0088e131395004669f85b91a1e16ec29d85290b1a000c424859f050a044c04c812f00222ec41ee8021089a0ccc602808d1392368446f4011939a008c00f400d939628bc6c38b08801727246cc88de8007002c0018001001a02c4000847f0b7614a407886f7020e205a006c001000611fc2dd83b30ded000e00580bd08fe16ec2c6859f0226000c10e8037001a00fc04c80ef0ced0036005847f0b7616342cf81130111000e006847f0b7616342dc80010006007c443845b00220e6442482850b322062008c00d1102000e00680111106000c40b4011801a11fc2e084bb00220094212801b0b7614a42c685b9073221242038285103a36840468599177e0342008c00b001a02f423f85bb0b1a09541d683c30aaa004402b40258036002c05e821d001a11fc2dd85290b1a00946d0808d000621fc441815310920a1453783328007006c00580bd08fe16ec2948d99023e00346d0821d0a7616342dc81ff075a116c025802d0006015a016c47f0b761674015c40717f637c41af8020804b002c006847f0b7616742c68255103a205c2cf8e8101963632001c153000e000c28180850171006e00580bd043a000400687f3009a1fc40a980070fca1bdc05e847f0b8212ec2dd859d03fe09546de8e81005a3632006c00b017a11fc2dd859d0a7616341d9800d004a000410e86f7018a21242038409080a047408a8601120e054c00388b10ada1e1c0bd850d05ca09bc00d80a705b6074c067823a804b11fc2dd83b30191003623f85bb07660324005800108fe170425d8427084a02042dd83b30b3a163412a86f7018a3b04725400b801a00fc0058c070071008e71f8049173d00360068827001a2084005800d00021f9c405800f08fe16ec2e083810b1a20bc7458343009e0d3c41581210762005c02f85a4801b) (ReplayFast.packedGroup 4 0x74676400986da002200eccf106d232a200dceaf1405005e1588016802b0ad400b4013861e005a008c29d002d003e16b803080030004477400d80022b62005c001146500260008b0c8007273c000c009004a000c04c800b022611fc2dd852900020d0c1a7835307b6005c007800d0106004407b81eb03ca024421f875b00ea1daa006c47f0b72343c001801d0002005400f400b8066000e001800987c60092001c021004a008c009813d025a3424089815d0006002423f85bb0a5200041b6801b06a6003401384730056020c00589cb180a2742015c01d0002007c45a87eb01c22392013c03b08ad0036009811302ba000c004847f0b7614a400e8001008a038c1a1801f0dee003445a402380260574000810500e5003623f85c109760e1400b83db001a03f4020400d88fe16ec29480010015000e00e847f0b72343c2dd853b07ce000c000834f1362003452988db00463482006c01d00190096010801d08fe16e468785bb0a76000c000836d1456271c46e802315f5007600c801d00062baa00ec019003711fc2dd85290002004c08980b680330d0c1a980ec802b005439c83750e761cb4705872a802b237c47288a31c1622d2008c47f0b7614a46cc8034801f11dc0598d99004d003600183711a4226c46c38a2a8007014c00680bd015a))) (q (ReplayFast.packedGroup 3 0x8c00bc003002d004619a8011015e0aac648401b80360024012870a803700a4004898d0036007c0794013802600aa014c023005100ae18b801c805300a40154017804a006418b809f0039001e00b8c7119d201ec21982f102ce13340218006805b0de41c18d5a8017002c07a400189060002015c00b14b9009e594837d163900961ac800080470d44000401987da0002006c3e50001002e0a7800080130f7c000400387d20006000800900410006000800300a6002a001c0210006007c1b6800d04960062001c053000500662328e43008e1262000c0190001007600e8020802b00541df8c7c803f0d1c1a18000803b) (q (ReplayFast.packedGroup 2 0x14609802d004d000e01180170032007c008800900460aac00980030662030c02a4003803a007c00c80250556002c06b80150006107400d802f0466001c671401b971e00f42498c528027008c00c83188023006400d8009004600a401580110006356c00989948057008c00c8003003e356c0098b388053) (ReplayFast.packedGroup 1 0x8023003e009400c8009000e0eb40028002801311340078102800f003400c80030042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20492 : (runProg 6 (evenMask 217) (s20492,get4 s20492 0) p20492).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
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
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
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
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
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
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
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
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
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
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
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
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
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
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  intro h23 h28 h30 h46 h64 h79 h80 h84 h93 h102 h106 h108 h109 h116 h117 h127
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u101 := (R (R (R (R (R Z1921 u69 69) u102 102) u103 103) u109 109) u117 117)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s20492 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5216,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1355,(R Z5579 u93 93),Z1355,Z1355⟩,⟨(R (R Z2821 u102 102) u117 117),(R Z6484 u111 111),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,(R Z4309 u127 127)⟩,⟨⟨(R u7 Z344 7),(R Z5307 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1701 65),(R Z5656 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u108 Z3114 108) 116),(R (R Z7134 u28 28) u111 111),(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩,Z4781⟩,⟨⟨(R u1 Z825 1),(R Z5402 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2030,(R Z5745 u102 102),Z2030,Z2030⟩,Z3488,Z4889⟩,⟨⟨(R Z1049 u23 23),(R Z5495 u117 117),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2412,(R (R Z5865 u117 117) u127 127),Z2412,Z2412⟩,Z3752,(R Z4991 u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5236 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1429 84),Z5596,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2878,(R Z6632 u101 101),Z2878,Z2878⟩,Z4447⟩,⟨⟨(R u106 Z479 106),(R Z5328 u93 93),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1788,(R Z5681 u109 109),Z1788,Z1788⟩,⟨(R u126 Z3303 126),(R (R Z7278 u75 75) u101 101),(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4810⟩,⟨⟨(R Z885 u20 20),Z5431,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u57 Z2097 57),Z5799,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3545,Z4931⟩,⟨⟨Z1123,(R Z5514 u93 93),Z1123,Z1123⟩,⟨(R u57 Z2524 57),Z6028,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3806,(R Z5009 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5257 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u126 Z1542 126),Z5623,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2947 57),Z6794,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4623 u109 109)⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R Z5348 u117 117),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R u108 Z1846 108),(R Z5701 u127 127),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z3341,(R Z7596 u28 28),Z3341,Z3341⟩,(R Z4834 u117 117)⟩,⟨⟨Z908,Z5451,Z908,Z908⟩,⟨(R (R Z2241 u75 75) u111 111),(R (R Z5819 u109 109) u117 117),(R (R Z2241 u75 75) u111 111),(R (R Z2241 u75 75) u111 111)⟩,Z3596,Z4954⟩,⟨⟨(R u84 Z1221 84),(R (R Z5533 u93 93) u102 102),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2611 u122 122),(R (R Z6224 u75 75) u111 111),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3862,(R (R Z5035 u109 109) u127 127)⟩⟩,⟨⟨⟨Z268,(R (R Z5288 u109 109) u117 117),Z268,Z268⟩,⟨(R u80 Z1646 80),(R Z5639 u117 117),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u57 Z3022 57),(R Z6906 u75 75),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4740 u102 102)⟩,⟨⟨(R u80 Z692 80),(R (R Z5369 u102 102) u117 117),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u46 Z1926 46),(R (R Z5727 u102 102) u109 109),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z3388,(R Z7743 u28 28),Z3388,Z3388⟩,(R (R Z4855 u102 102) u117 117)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z5479,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u46 Z2299 46),(R (R Z5836 u109 109) u127 127),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3649,(R Z4973 u93 93)⟩,⟨⟨Z1288,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1288,Z1288⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6364 u28 28),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,Z4113,(R Z5056 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5221 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1364 u28 28),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2828,(R Z6512 u101 101),Z2828,Z2828⟩,Z4347⟩,⟨⟨(R u1 Z398 1),(R Z5312 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1718,(R Z5660 u102 102),Z1718,Z1718⟩,⟨(R u126 Z3199 126),(R (R Z7217 u28 28) u75 75),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4788 u102 102)⟩,⟨⟨(R u65 Z851 65),(R Z5418 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2042,(R (R (R Z5749 u102 102) u117 117) u127 127),Z2042,Z2042⟩,Z3495,Z4895⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z5500,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R Z2423 u15 15),(R (R Z5870 u117 117) u127 127),(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3763,Z4996⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5241,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1434 84),(R Z5601 u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6656 u101 101),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4459⟩,⟨⟨(R u106 Z485 106),(R Z5333 u93 93),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R Z1815 u67 67),(R Z5685 u109 109),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R Z3315 u127 127),(R (R Z7357 u28 28) u77 77),(R Z3315 u127 127),(R Z3315 u127 127)⟩,(R (R Z4815 u93 93) u102 102)⟩,⟨⟨(R u84 Z891 84),Z5436,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5806 u127 127),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3564,Z4937⟩,⟨⟨Z1127,(R Z5519 u93 93),Z1127,Z1127⟩,⟨(R u121 Z2548 121),Z6056,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3827,Z5022⟩⟩,⟨⟨⟨Z141,(R Z5262 u102 102),Z141,Z141⟩,⟨Z1554,(R Z5627 u109 109),Z1554,Z1554⟩,⟨(R u121 Z2956 121),(R (R Z6839 u28 28) u95 95),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4645 u109 109) u127 127)⟩,⟨⟨(R u108 (R u80 Z590 80) 108),Z5354,(R u108 (R u80 Z590 80) 108),(R u108 (R u80 Z590 80) 108)⟩,⟨(R u108 Z1855 108),(R Z5706 u127 127),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z3355,(R Z7647 u28 28),Z3355,Z3355⟩,(R Z4841 u109 109)⟩,⟨⟨Z932,(R (R Z5456 u102 102) u109 109),Z932,Z932⟩,⟨(R u108 (R u106 Z2272 106) 108),(R (R Z5824 u109 109) u117 117),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3613,Z4959⟩,⟨⟨(R u57 Z1239 57),(R (R Z5537 u93 93) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2635 u52 52),(R Z6248 u77 77),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3868,Z5039⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5292,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R Z1654 u95 95),(R Z5643 u117 117),(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨(R u57 Z3032 57),(R Z6961 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4746⟩,⟨⟨(R u80 (R u79 Z788 79) 80),Z5383,(R u80 (R u79 Z788 79) 80),(R u80 (R u79 Z788 79) 80)⟩,⟨(R u46 Z1935 46),(R (R (R Z5731 u102 102) u109 109) u127 127),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨Z3422,(R (R Z7751 u28 28) u111 111),Z3422,Z3422⟩,(R Z4868 u109 109)⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z5483 u109 109),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z2310,Z5844,Z2310,Z2310⟩,Z3661,(R Z4977 u93 93)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),(R Z5566 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6408,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,(R Z4199 u93 93),Z5196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5226 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1390 u75 75) u95 95),(R Z5587 u102 102),(R (R Z1390 u75 75) u95 95),(R (R Z1390 u75 75) u95 95)⟩,⟨Z2837,(R (R Z6548 u28 28) u101 101),Z2837,Z2837⟩,(R Z4367 u127 127)⟩,⟨⟨Z452,(R Z5316 u102 102),Z452,Z452⟩,⟨(R u106 Z1740 106),Z5673,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R (R Z7250 u28 28) u75 75),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩,Z4794⟩,⟨⟨Z859,(R (R Z5423 u93 93) u109 109),Z859,Z859⟩,⟨Z2050,(R Z5790 u109 109),Z2050,Z2050⟩,Z3503,Z4901⟩,⟨⟨Z1082,(R (R Z5505 u117 117) u127 127),Z1082,Z1082⟩,⟨(R u46 Z2456 46),(R Z5968 u77 77),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3780,Z5000⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5245,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1443,(R Z5605 u102 102),Z1443,Z1443⟩,⟨(R u116 Z2917 116),Z6688,(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R (R Z4521 u102 102) u109 109)⟩,⟨⟨Z509,(R (R Z5339 u93 93) u127 127),Z509,Z509⟩,⟨Z1819,(R Z5689 u117 117),Z1819,Z1819⟩,⟨Z3321,(R Z7530 u28 28),Z3321,Z3321⟩,(R (R Z4822 u93 93) u117 117)⟩,⟨⟨Z899,Z5440,Z899,Z899⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5811 u117 117),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3572,(R Z4941 u102 102)⟩,⟨⟨Z1197,(R (R Z5524 u93 93) u109 109),Z1197,Z1197⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z6172 u75 75) u77 77),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3832,Z5026⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5267 u102 102) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R Z1578 u15 15) u23 23),(R (R Z5631 u109 109) u127 127),(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨(R u121 Z2961 121),(R (R Z6845 u28 28) u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4683⟩,⟨⟨(R Z620 u15 15),Z5358,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u116 (R u108 Z1861 108) 116),(R Z5719 u102 102),(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z3375,(R Z7704 u95 95),Z3375,Z3375⟩,Z4846⟩,⟨⟨(R u84 Z945 84),(R (R Z5460 u102 102) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R (R Z5828 u109 109) u117 117),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3617,Z4963⟩,⟨⟨(R u57 Z1248 57),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u116 Z2646 116),(R Z6268 u77 77),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3882,(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z5299 u117 117),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u1 Z1668 1),(R Z5647 u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z3058 121),(R Z6994 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4772⟩,⟨⟨(R u80 Z800 80),(R Z5391 u109 109),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u7 Z1986 7),(R Z5735 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3428,(R (R Z7760 u28 28) u111 111),Z3428,Z3428⟩,(R Z4876 u109 109)⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5487 u109 109) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5851 u127 127),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3689,Z4982⟩,⟨⟨Z1326,(R (R Z5571 u93 93) u127 127),Z1326,Z1326⟩,⟨Z2735,(R Z6440 u111 111),Z2735,Z2735⟩,Z4255,Z5203⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z5232 u93 93),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1421,Z5592,Z1421,Z1421⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R Z6580 u95 95) u101 101),(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,(R Z4399 u93 93)⟩,⟨⟨Z472,Z5322,Z472,Z472⟩,⟨(R Z1761 u102 102),Z5677,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7257 u75 75) u95 95),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,Z4801⟩,⟨⟨Z881,(R (R Z5427 u93 93) u117 117),Z881,Z881⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),(R Z5794 u109 109),(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,Z3521,(R Z4926 u102 102)⟩,⟨⟨Z1103,(R Z5509 u93 93),Z1103,Z1103⟩,⟨(R u57 Z2512 57),(R Z5992 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3787,(R Z5005 u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5250 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5619,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2939 57),Z6720,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4531 u102 102)⟩,⟨⟨Z546,(R Z5344 u109 109),Z546,Z546⟩,⟨(R (R Z1839 u44 44) u52 52),Z5696,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z3333,(R Z7590 u28 28),Z3333,Z3333⟩,Z4826⟩,⟨⟨(R u84 Z904 84),Z5447,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z2210 u44 44),(R Z5815 u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3589,Z4947⟩,⟨⟨(R (R Z1205 u20 20) u23 23),(R (R Z5528 u93 93) u117 117),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨(R u116 Z2589 116),(R (R Z6200 u75 75) u95 95),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3858,(R Z5031 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5281 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5635,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z3018,(R Z6851 u95 95),Z3018,Z3018⟩,(R Z4729 u127 127)⟩,⟨⟨Z657,(R (R Z5365 u102 102) u109 109),Z657,Z657⟩,⟨Z1879,(R Z5723 u102 102),Z1879,Z1879⟩,⟨Z3382,(R (R (R Z7738 u28 28) u95 95) u111 111),Z3382,Z3382⟩,(R (R Z4851 u102 102) u109 109)⟩,⟨⟨(R u84 Z998 84),Z5475,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R (R Z5832 u109 109) u117 117),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3633,(R (R Z4968 u93 93) u102 102)⟩,⟨⟨(R u121 Z1271 121),(R Z5556 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2665,(R Z6292 u77 77),Z2665,Z2665⟩,(R Z3993 u93 93),(R Z5051 u117 117)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z5303 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1689 65),(R Z5651 u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7097 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,Z4777⟩,⟨⟨(R u1 Z814 1),(R (R Z5396 u109 109) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1993 7),(R Z5740 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3445,(R Z7771 u95 95),Z3445,Z3445⟩,(R (R Z4882 u109 109) u127 127)⟩,⟨⟨Z1028,Z5491,Z1028,Z1028⟩,⟨Z2402,Z5860,Z2402,Z2402⟩,Z3722,Z4986⟩,⟨⟨(R Z1338 u122 122),(R Z5575 u93 93),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6460 u95 95),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4277,Z5210⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5218 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1358,(R (R Z5580 u93 93) u127 127),Z1358,Z1358⟩,⟨Z2825,Z6492,Z2825,Z2825⟩,(R Z4311 u127 127)⟩,⟨⟨(R u1 Z389 1),(R (R Z5309 u117 117) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1706 u101 101),(R Z5657 u102 102),(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨(R u116 (R u108 Z3117 108) 116),(R (R Z7176 u75 75) u77 77),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩,Z4782⟩,⟨⟨(R u65 Z843 65),Z5403,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2033,(R (R Z5746 u102 102) u127 127),Z2033,Z2033⟩,Z3489,(R Z4890 u117 117)⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5496,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2413,Z5866,Z2413,Z2413⟩,Z3753,Z4993⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5238,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1431 84),(R Z5597 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2888,Z6636,Z2888,Z2888⟩,Z4451⟩,⟨⟨(R u106 Z482 106),(R (R Z5329 u93 93) u102 102),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1805,(R Z5682 u109 109),Z1805,Z1805⟩,⟨(R u126 Z3304 126),(R (R Z7322 u28 28) u77 77),(R u126 Z3304 126),(R u126 Z3304 126)⟩,Z4811⟩,⟨⟨(R Z886 u20 20),(R Z5432 u102 102),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u57 Z2099 57),Z5802,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3546,Z4932⟩,⟨⟨Z1124,(R Z5515 u93 93),Z1124,Z1124⟩,⟨(R u121 Z2541 121),(R Z6036 u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3821,(R Z5010 u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5259 u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u126 Z1544 126),(R Z5624 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6795,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4627 u109 109)⟩,⟨⟨(R u80 Z583 80),Z5349,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R u108 Z1849 108),(R Z5702 u117 117),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z3351,(R Z7604 u95 95),Z3351,Z3351⟩,Z4836⟩,⟨⟨Z910,Z5452,Z910,Z910⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5820 u109 109),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3609,(R Z4955 u102 102)⟩,⟨⟨Z1223,(R (R (R Z5534 u93 93) u102 102) u109 109),Z1223,Z1223⟩,⟨Z2613,(R Z6232 u75 75),Z2613,Z2613⟩,Z3863,Z5036⟩⟩,⟨⟨⟨Z269,(R Z5289 u109 109),Z269,Z269⟩,⟨(R u80 Z1649 80),Z5640,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u57 Z3029 57),(R Z6909 u75 75),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4743 u109 109)⟩,⟨⟨(R (R Z703 u77 77) u110 110),(R Z5370 u102 102),(R (R Z703 u77 77) u110 110),(R (R Z703 u77 77) u110 110)⟩,⟨Z1928,(R (R (R Z5728 u102 102) u109 109) u117 117),Z1928,Z1928⟩,⟨Z3412,(R (R Z7745 u28 28) u111 111),Z3412,Z3412⟩,(R Z4856 u102 102)⟩,⟨⟨(R u84 Z1004 84),(R Z5480 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u46 Z2300 46),(R (R Z5837 u109 109) u127 127),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3651,(R Z4974 u93 93)⟩,⟨⟨Z1296,(R (R Z5563 u93 93) u109 109),Z1296,Z1296⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6368 u95 95),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z4115,Z5193⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5222 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1365 u28 28),(R Z5584 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2830,(R Z6524 u111 111),Z2830,Z2830⟩,(R Z4353 u117 117)⟩,⟨⟨(R u1 Z405 1),(R Z5313 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1724,(R Z5661 u102 102),Z1724,Z1724⟩,⟨(R u126 Z3201 126),(R Z7227 u75 75),(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4790⟩,⟨⟨(R u65 Z853 65),(R Z5419 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2043,(R (R Z5751 u102 102) u127 127),Z2043,Z2043⟩,Z3498,(R Z4897 u127 127)⟩,⟨⟨Z1076,Z5501,Z1076,Z1076⟩,⟨(R Z2425 u15 15),(R (R Z5871 u117 117) u127 127),(R Z2425 u15 15),(R Z2425 u15 15)⟩,Z3775,Z4997⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5242,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1435 84),(R Z5602 u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u116 Z2911 116),(R (R Z6664 u101 101) u111 111),(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4465 u127 127)⟩,⟨⟨(R u106 Z486 106),(R Z5334 u93 93),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R (R Z1816 u67 67) u103 103),(R (R Z5686 u109 109) u127 127),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨Z3317,(R Z7491 u28 28),Z3317,Z3317⟩,(R Z4817 u93 93)⟩,⟨⟨(R u84 Z892 84),Z5437,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u121 Z2123 121),(R Z5807 u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3566,(R Z4938 u93 93)⟩,⟨⟨Z1128,(R (R Z5520 u93 93) u127 127),Z1128,Z1128⟩,⟨(R Z2556 u117 117),(R Z6068 u95 95),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3828,Z5023⟩⟩,⟨⟨⟨Z159,(R Z5263 u102 102),Z159,Z159⟩,⟨Z1557,(R (R Z5628 u109 109) u117 117),Z1557,Z1557⟩,⟨(R u121 Z2957 121),(R Z6840 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4655⟩,⟨⟨(R u108 (R u80 Z591 80) 108),(R Z5355 u109 109),(R u108 (R u80 Z591 80) 108),(R u108 (R u80 Z591 80) 108)⟩,⟨Z1857,(R Z5707 u127 127),Z1857,Z1857⟩,⟨Z3357,(R (R Z7649 u28 28) u111 111),Z3357,Z3357⟩,Z4842⟩,⟨⟨(R (R Z938 u20 20) u23 23),(R Z5457 u102 102),(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨(R u108 Z2273 108),(R Z5825 u109 109),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3614,Z4960⟩,⟨⟨(R u57 Z1242 57),(R (R (R Z5538 u93 93) u102 102) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2637 u52 52),(R Z6252 u77 77),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3875,Z5040⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z5295,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1659,Z5644,Z1659,Z1659⟩,⟨(R u57 Z3033 57),(R Z6972 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4747 u117 117)⟩,⟨⟨(R u80 (R u79 Z791 79) 80),Z5384,(R u80 (R u79 Z791 79) 80),(R u80 (R u79 Z791 79) 80)⟩,⟨Z1937,(R Z5732 u102 102),Z1937,Z1937⟩,⟨Z3424,(R Z7753 u28 28),Z3424,Z3424⟩,Z4869⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5484 u109 109) u117 117),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5845,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3663,(R (R Z4978 u93 93) u127 127)⟩,⟨⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5568 u93 93) u117 117),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6412 u28 28),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,(R Z4249 u127 127),(R Z5197 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5227 u93 93) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1391 u75 75),Z5589,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2839,(R (R Z6560 u28 28) u111 111),Z2839,Z2839⟩,(R Z4371 u93 93)⟩,⟨⟨Z454,Z5318,Z454,Z454⟩,⟨(R u106 Z1746 106),Z5674,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z3231,(R (R Z7252 u28 28) u75 75),Z3231,Z3231⟩,Z4796⟩,⟨⟨Z864,(R Z5424 u93 93),Z864,Z864⟩,⟨Z2052,(R Z5791 u109 109),Z2052,Z2052⟩,Z3505,(R Z4902 u127 127)⟩,⟨⟨Z1088,Z5506,Z1088,Z1088⟩,⟨(R u108 (R u80 Z2498 80) 108),Z5976,(R u108 (R u80 Z2498 80) 108),(R u108 (R u80 Z2498 80) 108)⟩,Z3782,(R Z5001 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5246 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1461,(R Z5606 u102 102),Z1461,Z1461⟩,⟨(R u116 Z2921 116),(R Z6708 u111 111),(R u116 Z2921 116),(R u116 Z2921 116)⟩,(R (R Z4523 u102 102) u109 109)⟩,⟨⟨(R Z514 u15 15),Z5340,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1822,Z5690,Z1822,Z1822⟩,⟨Z3323,(R Z7538 u95 95),Z3323,Z3323⟩,(R Z4823 u93 93)⟩,⟨⟨(R u84 Z901 84),Z5441,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5812 u117 117),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3575,Z4943⟩,⟨⟨Z1198,(R Z5525 u93 93),Z1198,Z1198⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6184 u75 75),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3833,(R Z5028 u127 127)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z5277 u109 109),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1579 u15 15) u23 23),Z5632,(R (R Z1579 u15 15) u23 23),(R (R Z1579 u15 15) u23 23)⟩,⟨(R u121 Z2962 121),(R Z6847 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4691 u127 127)⟩,⟨⟨(R Z621 u15 15),Z5361,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u108 Z1862 108),(R Z5720 u102 102),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z3376,(R (R Z7733 u28 28) u95 95),Z3376,Z3376⟩,Z4847⟩,⟨⟨(R u84 Z952 84),(R Z5461 u102 102),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5829 u109 109),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3619,Z4964⟩,⟨⟨(R u57 Z1254 57),(R (R Z5551 u93 93) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u116 Z2647 116),(R (R Z6272 u77 77) u101 101),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3883,Z5045⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5300,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u1 Z1672 1),(R Z5648 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z3059 121),(R (R Z6995 u28 28) u101 101),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4773 u102 102)⟩,⟨⟨(R u80 Z803 80),(R (R Z5393 u109 109) u117 117),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u7 Z1987 7),(R Z5736 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3430,(R Z7762 u28 28),Z3430,Z3430⟩,(R (R Z4879 u109 109) u117 117)⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z5488,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5855,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3691,(R Z4983 u109 109)⟩,⟨⟨Z1331,(R Z5572 u93 93),Z1331,Z1331⟩,⟨(R (R Z2740 u54 54) u61 61),Z6448,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4259 u93 93),(R Z5207 u127 127)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5233 u93 93),Z35,Z35⟩,⟨(R u84 Z1422 84),Z5593,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R Z6584 u95 95),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,(R Z4403 u93 93)⟩,⟨⟨(R u106 Z473 106),Z5324,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1765,Z5678,Z1765,Z1765⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7258 u75 75) u95 95),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,Z4807⟩,⟨⟨Z882,(R Z5428 u93 93),Z882,Z882⟩,⟨(R (R Z2081 u72 72) u103 103),(R (R Z5795 u109 109) u127 127),(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,Z3522,Z4928⟩,⟨⟨Z1105,(R (R Z5510 u93 93) u102 102),Z1105,Z1105⟩,⟨(R u57 Z2515 57),(R Z5996 u95 95),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3789,(R Z5006 u102 102)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5251,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5620,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2941 57),(R Z6738 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4535 u102 102)⟩,⟨⟨Z548,Z5345,Z548,Z548⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5697 u127 127),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z3335,(R (R Z7591 u28 28) u101 101),Z3335,Z3335⟩,(R Z4827 u102 102)⟩,⟨⟨(R u84 Z905 84),Z5448,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R Z2212 u44 44),(R Z5816 u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3591,(R Z4951 u127 127)⟩,⟨⟨(R Z1206 u23 23),(R Z5529 u93 93),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2596,(R Z6208 u75 75),Z2596,Z2596⟩,Z3859,(R (R Z5032 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5282,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z5636,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z3019 57),(R Z6855 u95 95),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4731 u127 127)⟩,⟨⟨(R u46 Z659 46),(R Z5366 u102 102),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1893,(R (R Z5724 u102 102) u127 127),Z1893,Z1893⟩,⟨Z3384,(R (R Z7740 u28 28) u95 95),Z3384,Z3384⟩,(R Z4852 u102 102)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),Z5476,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u108 Z2293 108),(R (R Z5833 u109 109) u117 117),(R u108 Z2293 108),(R u108 Z2293 108)⟩,Z3635,(R Z4970 u93 93)⟩,⟨⟨(R u121 Z1276 121),(R (R Z5558 u93 93) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6352,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z4093,(R Z5052 u117 117)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5304,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u65 Z1694 65),(R Z5652 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z7128 u28 28) u95 95),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4778⟩,⟨⟨(R u1 Z817 1),Z5397,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1995 7),(R (R Z5742 u102 102) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3446,(R Z7777 u95 95),Z3446,Z3446⟩,Z4883⟩,⟨⟨Z1032,Z5492,Z1032,Z1032⟩,⟨Z2403,(R Z5861 u127 127),Z2403,Z2403⟩,Z3742,(R Z4987 u117 117)⟩,⟨⟨(R Z1339 u122 122),(R (R Z5576 u93 93) u127 127),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u126 Z2809 126),Z6468,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4285,(R Z5211 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5219,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1361,(R (R Z5581 u93 93) u117 117),Z1361,Z1361⟩,⟨Z2826,(R Z6500 u95 95),Z2826,Z2826⟩,Z4341⟩,⟨⟨(R u1 Z392 1),Z5310,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1712,(R Z5658 u102 102),Z1712,Z1712⟩,⟨(R u126 Z3195 126),(R Z7203 u75 75),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R Z4783 u127 127)⟩,⟨⟨(R u65 Z847 65),Z5409,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2036,(R (R Z5747 u102 102) u117 117),Z2036,Z2036⟩,Z3491,Z4891⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z5498 u127 127),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2415,(R Z5868 u127 127),Z2415,Z2415⟩,Z3754,(R Z4994 u109 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5239 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1432,(R Z5599 u102 102),Z1432,Z1432⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6644 u111 111),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4453 u117 117)⟩,⟨⟨Z483,(R Z5331 u93 93),Z483,Z483⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R Z5683 u109 109) u117 117),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R u126 Z3305 126),(R (R (R Z7353 u28 28) u77 77) u95 95),(R u126 Z3305 126),(R u126 Z3305 126)⟩,(R Z4812 u127 127)⟩,⟨⟨(R Z887 u20 20),Z5434,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5803 u117 117),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3550,Z4934⟩,⟨⟨Z1125,(R Z5516 u93 93),Z1125,Z1125⟩,⟨(R u121 Z2542 121),(R Z6040 u77 77),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3823,(R (R Z5011 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5260 u102 102) u109 109),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u126 Z1545 126),(R Z5625 u109 109),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2954 121),(R Z6808 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4637 u109 109)⟩,⟨⟨(R u108 (R u80 Z585 80) 108),(R Z5351 u127 127),(R u108 (R u80 Z585 80) 108),(R u108 (R u80 Z585 80) 108)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z5704 u117 117) u127 127),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z3352,(R Z7633 u28 28),Z3352,Z3352⟩,(R Z4837 u127 127)⟩,⟨⟨Z915,(R Z5453 u127 127),Z915,Z915⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5821 u109 109),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3610,Z4957⟩,⟨⟨(R u84 Z1226 84),(R (R Z5535 u93 93) u102 102),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2632,(R Z6240 u77 77),Z2632,Z2632⟩,Z3864,Z5037⟩⟩,⟨⟨⟨Z270,(R Z5290 u109 109),Z270,Z270⟩,⟨(R u80 Z1651 80),Z5641,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u57 Z3030 57),(R (R Z6911 u75 75) u101 101),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4744⟩,⟨⟨(R u80 (R u79 Z785 79) 80),(R (R Z5372 u102 102) u127 127),(R u80 (R u79 Z785 79) 80),(R u80 (R u79 Z785 79) 80)⟩,⟨(R u46 Z1929 46),(R (R Z5729 u102 102) u109 109),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨Z3415,(R Z7747 u28 28),Z3415,Z3415⟩,(R Z4857 u102 102)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R Z5481 u109 109),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u46 Z2302 46),Z5840,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3656,(R (R Z4975 u93 93) u117 117)⟩,⟨⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5564 u93 93) u109 109),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6392 u111 111),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z4195,(R Z5194 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5223 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1388 u75 75) u95 95),(R (R Z5585 u93 93) u127 127),(R (R Z1388 u75 75) u95 95),(R (R Z1388 u75 75) u95 95)⟩,⟨Z2833,(R (R Z6536 u28 28) u95 95),Z2833,Z2833⟩,(R Z4355 u117 117)⟩,⟨⟨Z440,Z5314,Z440,Z440⟩,⟨Z1728,(R (R Z5662 u102 102) u127 127),Z1728,Z1728⟩,⟨(R u126 Z3203 126),(R (R Z7228 u28 28) u75 75),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4791 u109 109)⟩,⟨⟨(R u65 Z854 65),(R (R Z5420 u93 93) u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2044,(R (R Z5752 u102 102) u127 127),Z2044,Z2044⟩,Z3500,(R Z4898 u117 117)⟩,⟨⟨Z1077,(R Z5502 u127 127),Z1077,Z1077⟩,⟨(R Z2427 u15 15),(R Z5872 u127 127),(R Z2427 u15 15),(R Z2427 u15 15)⟩,Z3776,(R Z4998 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5243 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1437 84),(R Z5603 u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2914,(R Z6672 u101 101),Z2914,Z2914⟩,Z4477⟩,⟨⟨Z496,(R Z5335 u93 93),Z496,Z496⟩,⟨(R (R Z1817 u67 67) u103 103),Z5687,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨Z3318,(R Z7502 u28 28),Z3318,Z3318⟩,(R Z4820 u93 93)⟩,⟨⟨(R u84 Z894 84),Z5438,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5808,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,Z3568,Z4939⟩,⟨⟨Z1182,(R (R Z5521 u93 93) u102 102),Z1182,Z1182⟩,⟨Z2560,(R Z6092 u111 111),Z2560,Z2560⟩,Z3829,Z5024⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5264 u102 102) u117 117),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1560,(R Z5629 u109 109),Z1560,Z1560⟩,⟨(R u121 Z2959 121),(R Z6841 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4671 u127 127)⟩,⟨⟨Z609,Z5356,Z609,Z609⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z5717 u102 102) u109 109),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z3372,(R Z7651 u28 28),Z3372,Z3372⟩,Z4844⟩,⟨⟨(R (R Z940 u20 20) u23 23),(R Z5458 u102 102),(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨(R u108 Z2274 108),(R Z5826 u109 109),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3615,Z4961⟩,⟨⟨(R u57 Z1244 57),(R (R Z5539 u93 93) u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u116 Z2642 116),(R (R Z6256 u28 28) u77 77),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3880,(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),Z5296,(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨(R u1 Z1663 1),Z5645,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z3034 57),(R (R Z6992 u28 28) u95 95),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4748⟩,⟨⟨(R u80 (R u79 Z794 79) 80),Z5385,(R u80 (R u79 Z794 79) 80),(R u80 (R u79 Z794 79) 80)⟩,⟨(R u7 Z1981 7),(R Z5733 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3425,(R (R Z7754 u28 28) u101 101),Z3425,Z3425⟩,(R Z4872 u117 117)⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R Z5485 u109 109),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R Z5846 u127 127),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3665,Z4979⟩,⟨⟨Z1317,(R Z5569 u93 93),Z1317,Z1317⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6416 u95 95),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,(R Z4251 u127 127),Z5199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5230 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1392 u75 75) u95 95),(R Z5590 u109 109),(R (R Z1392 u75 75) u95 95),(R (R Z1392 u75 75) u95 95)⟩,⟨(R Z2851 u23 23),(R Z6568 u28 28),(R Z2851 u23 23),(R Z2851 u23 23)⟩,(R (R Z4379 u93 93) u102 102)⟩,⟨⟨(R Z462 u42 42),Z5320,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u106 Z1753 106),Z5675,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R (R Z7254 u28 28) u75 75) u111 111),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4798 u127 127)⟩,⟨⟨Z871,(R Z5425 u93 93),Z871,Z871⟩,⟨Z2053,(R (R Z5792 u109 109) u117 117),Z2053,Z2053⟩,Z3517,(R Z4903 u127 127)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5507 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2507,Z5980,Z2507,Z2507⟩,Z3783,(R Z5003 u102 102)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5247 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5607 u102 102) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u116 Z2923 116),Z6717,(R u116 Z2923 116),(R u116 Z2923 116)⟩,(R Z4525 u102 102)⟩,⟨⟨(R Z515 u15 15),(R Z5341 u102 102),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1825,Z5691,Z1825,Z1825⟩,⟨Z3325,(R Z7578 u28 28),Z3325,Z3325⟩,(R Z4824 u93 93)⟩,⟨⟨(R u84 Z902 84),(R Z5442 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z2189,(R (R Z5813 u117 117) u127 127),Z2189,Z2189⟩,Z3578,(R Z4944 u109 109)⟩,⟨⟨Z1202,(R Z5526 u93 93),Z1202,Z1202⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6188 u75 75),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3835,(R Z5029 u109 109)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z5279,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,⟨Z1606,Z5633,Z1606,Z1606⟩,⟨(R u121 Z2963 121),(R Z6848 u95 95),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4703⟩,⟨⟨(R Z625 u15 15),(R Z5362 u127 127),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u116 Z1863 116),(R (R Z5721 u102 102) u117 117),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z3378,(R (R (R Z7735 u28 28) u95 95) u101 101),Z3378,Z3378⟩,(R Z4848 u127 127)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5462 u102 102),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5830 u109 109),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3620,(R Z4965 u127 127)⟩,⟨⟨(R u121 Z1265 121),(R Z5553 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u116 Z2649 116),(R Z6276 u77 77),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3884,(R Z5046 u127 127)⟩⟩,⟨⟨⟨(R (R (R u7 Z317 7) u15 15) u23 23),Z5301,(R (R (R u7 Z317 7) u15 15) u23 23),(R (R (R u7 Z317 7) u15 15) u23 23)⟩,⟨(R u1 Z1677 1),(R (R Z5649 u117 117) u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z3060 121),(R Z6996 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4775⟩,⟨⟨(R u80 (R Z810 u72 72) 80),(R Z5394 u109 109),(R u80 (R Z810 u72 72) 80),(R u80 (R Z810 u72 72) 80)⟩,⟨(R u7 Z1990 7),(R (R Z5737 u102 102) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3437,(R (R Z7767 u28 28) u111 111),Z3437,Z3437⟩,(R Z4880 u109 109)⟩,⟨⟨(R u84 Z1017 84),Z5489,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5857 u117 117),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3696,Z4984⟩,⟨⟨(R Z1336 u122 122),(R (R Z5573 u93 93) u117 117),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6452,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4263,(R Z5208 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5234 u93 93) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1425 84),(R Z5594 u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R Z6592 u95 95) u111 111),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R u106 Z476 106),(R Z5326 u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1773,(R Z5679 u127 127),Z1773,Z1773⟩,⟨(R u126 Z3301 126),(R (R Z7266 u75 75) u101 101),(R u126 Z3301 126),(R u126 Z3301 126)⟩,Z4808⟩,⟨⟨Z883,(R Z5429 u93 93),Z883,Z883⟩,⟨Z2083,Z5796,Z2083,Z2083⟩,Z3524,(R Z4929 u109 109)⟩,⟨⟨Z1114,(R Z5512 u93 93),Z1114,Z1114⟩,⟨(R u57 Z2516 57),(R Z6008 u101 101),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3803,(R Z5007 u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5253,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u126 Z1539 126),(R Z5621 u117 117),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2945 57),(R (R Z6754 u28 28) u75 75),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4547 u102 102)⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z5346,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5698 u117 117),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z3337,(R Z7592 u28 28),Z3337,Z3337⟩,Z4832⟩,⟨⟨(R u84 Z906 84),Z5449,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z2213 u44 44),(R Z5817 u109 109),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3593,(R Z4952 u93 93)⟩,⟨⟨(R (R Z1207 u20 20) u23 23),(R Z5530 u93 93),(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,⟨(R u116 Z2598 116),(R (R Z6212 u75 75) u101 101),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3860,(R Z5033 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5284 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5637 u127 127),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u57 Z3020 57),(R Z6903 u75 75),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4735⟩,⟨⟨(R u46 Z661 46),(R Z5367 u102 102),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1895,(R (R Z5725 u102 102) u109 109),Z1895,Z1895⟩,⟨Z3385,(R Z7741 u28 28),Z3385,Z3385⟩,(R Z4853 u102 102)⟩,⟨⟨(R u84 Z1001 84),(R Z5477 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u46 Z2296 46),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3639,(R (R Z4971 u93 93) u109 109)⟩,⟨⟨(R u121 Z1277 121),(R (R Z5559 u93 93) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u116 (R u84 Z2699 84) 116),Z6356,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z4095,(R (R Z5053 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5305,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1695 65),(R Z5654 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7130 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,Z4779⟩,⟨⟨(R u1 Z819 1),Z5398,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u7 Z1996 7),(R (R Z5743 u102 102) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3447,Z7826,Z3447,Z3447⟩,Z4886⟩,⟨⟨(R Z1044 u23 23),(R Z5493 u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2404,(R Z5862 u127 127),Z2404,Z2404⟩,Z3743,Z4988⟩,⟨⟨(R Z1340 u122 122),(R (R Z5577 u93 93) u117 117),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u126 Z2813 126),(R Z6472 u101 101),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4287,Z5213⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z5220,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1363 u28 28),(R (R Z5582 u93 93) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2827,Z6508,Z2827,Z2827⟩,Z4345⟩,⟨⟨(R u1 Z395 1),(R Z5311 u127 127),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1715,(R (R Z5659 u102 102) u117 117),Z1715,Z1715⟩,⟨(R u126 Z3197 126),(R Z7204 u75 75),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4785 u93 93)⟩,⟨⟨(R u65 Z849 65),(R Z5411 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2041,(R (R Z5748 u102 102) u117 117),Z2041,Z2041⟩,Z3493,(R Z4894 u117 117)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5499 u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2418,(R Z5869 u117 117),Z2418,Z2418⟩,Z3756,Z4995⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5240,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1433,(R (R Z5600 u102 102) u109 109),Z1433,Z1433⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6652,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4455 u117 117)⟩,⟨⟨(R u106 Z484 106),(R (R Z5332 u93 93) u109 109),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z5684 u109 109),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u126 Z3306 126),(R (R (R Z7356 u28 28) u77 77) u101 101),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4814 u93 93)⟩,⟨⟨(R Z890 u20 20),(R Z5435 u109 109),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5804,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3563,Z4935⟩,⟨⟨Z1126,(R (R Z5517 u93 93) u117 117),Z1126,Z1126⟩,⟨(R u121 Z2547 121),Z6052,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3826,(R Z5021 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5261 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u126 Z1546 126),(R Z5626 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2955 121),Z6818,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4643 u109 109)⟩,⟨⟨(R u108 Z587 108),(R Z5352 u102 102),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u108 Z1853 108),Z5705,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z3353,(R Z7645 u28 28),Z3353,Z3353⟩,(R Z4838 u102 102)⟩,⟨⟨Z917,(R Z5455 u102 102),Z917,Z917⟩,⟨(R u108 (R u106 Z2271 106) 108),(R (R Z5822 u109 109) u127 127),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3611,(R Z4958 u109 109)⟩,⟨⟨Z1235,(R (R Z5536 u93 93) u102 102),Z1235,Z1235⟩,⟨(R Z2634 u52 52),(R Z6244 u77 77),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3866,(R Z5038 u117 117)⟩⟩,⟨⟨⟨Z290,(R (R Z5291 u109 109) u127 127),Z290,Z290⟩,⟨(R u80 Z1652 80),(R Z5642 u127 127),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u57 Z3031 57),(R Z6912 u75 75),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4745⟩,⟨⟨(R u80 (R u79 Z787 79) 80),(R Z5382 u109 109),(R u80 (R u79 Z787 79) 80),(R u80 (R u79 Z787 79) 80)⟩,⟨Z1931,(R (R Z5730 u102 102) u109 109),Z1931,Z1931⟩,⟨Z3417,(R Z7749 u28 28),Z3417,Z3417⟩,(R (R Z4858 u102 102) u127 127)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R Z5482 u109 109),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u46 Z2304 46),(R Z5842 u127 127),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3658,(R Z4976 u93 93)⟩,⟨⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5565 u93 93) u109 109) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6404,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,(R Z4197 u93 93),Z5195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5224 u93 93) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1389 u95 95),(R (R Z5586 u93 93) u127 127),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2836,(R Z6544 u28 28),Z2836,Z2836⟩,Z4359⟩,⟨⟨Z443,Z5315,Z443,Z443⟩,⟨(R Z1734 u42 42),(R Z5672 u109 109),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u126 Z3208 126),(R (R (R Z7248 u28 28) u75 75) u95 95),(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4793⟩,⟨⟨(R u65 Z856 65),(R Z5422 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2047,(R Z5789 u109 109),Z2047,Z2047⟩,Z3501,(R Z4899 u117 117)⟩,⟨⟨Z1079,(R Z5503 u117 117),Z1079,Z1079⟩,⟨Z2454,(R Z5964 u75 75),Z2454,Z2454⟩,Z3778,Z4999⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5244,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1438 84),(R (R Z5604 u102 102) u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u116 Z2916 116),(R Z6680 u111 111),(R u116 Z2916 116),(R u116 Z2916 116)⟩,Z4479⟩,⟨⟨Z503,(R Z5337 u93 93),Z503,Z503⟩,⟨Z1818,Z5688,Z1818,Z1818⟩,⟨Z3319,(R (R Z7528 u28 28) u111 111),Z3319,Z3319⟩,(R Z4821 u93 93)⟩,⟨⟨Z895,(R Z5439 u117 117),Z895,Z895⟩,⟨(R u108 (R u106 Z2166 106) 108),(R Z5810 u127 127),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,Z3570,Z4940⟩,⟨⟨Z1196,(R Z5523 u93 93),Z1196,Z1196⟩,⟨Z2570,(R Z6160 u111 111),Z2570,Z2570⟩,Z3830,(R Z5025 u117 117)⟩⟩,⟨⟨⟨Z163,(R Z5266 u102 102),Z163,Z163⟩,⟨Z1566,(R Z5630 u109 109),Z1566,Z1566⟩,⟨(R u121 Z2960 121),(R Z6843 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4679 u117 117)⟩,⟨⟨Z618,Z5357,Z618,Z618⟩,⟨(R u108 Z1859 108),(R Z5718 u102 102),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z3373,(R Z7692 u28 28),Z3373,Z3373⟩,(R Z4845 u117 117)⟩,⟨⟨(R (R Z942 u20 20) u23 23),(R Z5459 u102 102),(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,⟨(R u108 (R u106 Z2279 106) 108),(R (R Z5827 u109 109) u127 127),(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3616,(R Z4962 u117 117)⟩,⟨⟨(R u57 Z1245 57),(R (R Z5540 u93 93) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u116 Z2645 116),(R (R Z6260 u77 77) u95 95),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3881,Z5042⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z5297 u127 127),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨(R u1 Z1666 1),(R Z5646 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z3048 121),(R Z6993 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4768⟩,⟨⟨(R u80 Z796 80),(R Z5390 u109 109),(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u7 Z1984 7),(R (R Z5734 u102 102) u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3427,(R (R (R Z7756 u28 28) u101 101) u111 111),Z3427,Z3427⟩,(R Z4875 u127 127)⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R Z5486 u109 109),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5847 u117 117),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3670,(R Z4980 u102 102)⟩,⟨⟨Z1322,(R Z5570 u93 93),Z1322,Z1322⟩,⟨(R u116 Z2713 116),(R Z6428 u101 101),(R u116 Z2713 116),(R u116 Z2713 116)⟩,Z4253,(R Z5200 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5231 u93 93) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1393 u75 75) u95 95),Z5591,(R (R Z1393 u75 75) u95 95),(R (R Z1393 u75 75) u95 95)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6576 u95 95),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,(R (R Z4391 u93 93) u109 109)⟩,⟨⟨(R Z465 u42 42),Z5321,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u106 Z1758 106),(R Z5676 u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7256 u28 28) u75 75),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R Z4799 u93 93)⟩,⟨⟨Z873,(R Z5426 u93 93),Z873,Z873⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z5793 u109 109),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,Z3519,Z4925⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z5508 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u57 Z2509 57),Z5988,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3784,(R (R Z5004 u102 102) u109 109)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5249,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5617 u109 109),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2928,Z6719,Z2928,Z2928⟩,(R Z4527 u102 102)⟩,⟨⟨(R Z519 u15 15),Z5343,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1831,(R Z5692 u127 127),Z1831,Z1831⟩,⟨Z3326,(R Z7589 u28 28),Z3326,Z3326⟩,(R (R Z4825 u93 93) u127 127)⟩,⟨⟨(R u84 Z903 84),(R Z5443 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z2207,Z5814,Z2207,Z2207⟩,Z3579,Z4945⟩,⟨⟨(R (R Z1203 u20 20) u23 23),(R Z5527 u93 93),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6192 u75 75),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3854,(R Z5030 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5280,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),(R Z5634 u117 117),(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6849 u95 95),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R Z4707 u127 127)⟩,⟨⟨Z652,(R Z5364 u102 102),Z652,Z652⟩,⟨(R u116 (R u108 Z1864 108) 116),(R Z5722 u102 102),(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨Z3380,(R (R Z7736 u28 28) u95 95),Z3380,Z3380⟩,(R Z4850 u102 102)⟩,⟨⟨(R u84 Z997 84),(R (R Z5463 u102 102) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u108 (R u106 Z2283 106) 108),(R (R Z5831 u109 109) u127 127),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3632,(R Z4967 u93 93)⟩,⟨⟨(R u121 Z1270 121),(R (R Z5555 u93 93) u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2658,(R (R Z6284 u77 77) u111 111),Z2658,Z2658⟩,Z3886,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z5302 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u1 Z1678 1),Z5650,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z3071,(R Z7000 u28 28),Z3071,Z3071⟩,(R Z4776 u109 109)⟩,⟨⟨Z811,(R Z5395 u109 109),Z811,Z811⟩,⟨(R u7 Z1992 7),(R (R Z5739 u102 102) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3443,(R Z7769 u95 95),Z3443,Z3443⟩,(R Z4881 u109 109)⟩,⟨⟨Z1023,(R Z5490 u117 117),Z1023,Z1023⟩,⟨(R u46 (R Z2370 u42 42) 46),(R (R Z5859 u117 117) u127 127),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,Z3716,Z4985⟩,⟨⟨(R Z1337 u122 122),(R Z5574 u93 93),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6456 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4265,Z5209⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5235,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1428 84),Z5595,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z6600 u95 95),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,(R Z4411 u93 93)⟩,⟨⟨Z478,(R Z5327 u93 93),Z478,Z478⟩,⟨Z1787,(R Z5680 u109 109),Z1787,Z1787⟩,⟨(R u126 Z3302 126),(R Z7267 u75 75),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4809 u117 117)⟩,⟨⟨Z884,(R (R Z5430 u93 93) u127 127),Z884,Z884⟩,⟨(R u57 Z2095 57),Z5797,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3528,Z4930⟩,⟨⟨Z1121,(R (R Z5513 u93 93) u109 109),Z1121,Z1121⟩,⟨(R u57 Z2518 57),(R Z6020 u111 111),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3805,(R (R Z5008 u102 102) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5254 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u126 Z1541 126),Z5622,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2946 57),(R (R Z6755 u75 75) u95 95),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4551 u102 102) u127 127)⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z5347,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1845,Z5699,Z1845,Z1845⟩,⟨Z3339,(R (R Z7594 u28 28) u111 111),Z3339,Z3339⟩,Z4833⟩,⟨⟨Z907,(R Z5450 u117 117),Z907,Z907⟩,⟨(R Z2214 u44 44),(R Z5818 u109 109),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3594,Z4953⟩,⟨⟨(R u84 Z1219 84),(R (R Z5531 u93 93) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u116 Z2602 116),(R Z6216 u75 75),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3861,(R Z5034 u109 109)⟩⟩,⟨⟨⟨Z247,(R Z5285 u109 109),Z247,Z247⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5638,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z3021 57),(R Z6905 u75 75),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4739⟩,⟨⟨(R u80 Z689 80),(R Z5368 u102 102),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1925,(R (R Z5726 u102 102) u109 109),Z1925,Z1925⟩,⟨Z3386,(R (R Z7742 u28 28) u101 101),Z3386,Z3386⟩,(R Z4854 u102 102)⟩,⟨⟨(R u84 Z1002 84),Z5478,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u46 Z2297 46),(R Z5835 u109 109),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3642,(R Z4972 u93 93)⟩,⟨⟨(R Z1282 u93 93),(R (R Z5560 u93 93) u109 109),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6360,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z4103,(R Z5055 u127 127)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z5306 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u65 Z1700 65),(R (R Z5655 u102 102) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7132 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,(R Z4780 u117 117)⟩,⟨⟨(R u1 Z823 1),Z5400,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1997 7),(R Z5744 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3449,(R Z4888 u127 127)⟩,⟨⟨(R Z1046 u23 23),Z5494,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2407,(R Z5864 u117 117),Z2407,Z2407⟩,Z3750,(R Z4990 u127 127)⟩,⟨⟨Z1341,(R Z5578 u93 93),Z1341,Z1341⟩,⟨(R u126 Z2816 126),Z6476,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4291,Z5215⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20492 ok20492)
