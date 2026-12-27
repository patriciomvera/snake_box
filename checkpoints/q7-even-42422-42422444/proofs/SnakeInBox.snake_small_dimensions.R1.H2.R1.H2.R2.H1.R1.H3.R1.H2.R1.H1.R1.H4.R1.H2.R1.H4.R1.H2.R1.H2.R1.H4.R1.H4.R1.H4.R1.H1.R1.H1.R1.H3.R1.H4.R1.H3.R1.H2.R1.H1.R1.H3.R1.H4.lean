import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1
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
private def s31917 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83569594793995) (lf 57349) (lf 57349)) (node (lf 10805813401) (lf 1080949679992668188) (lf 10805813401) (lf 10805813401)) (node (lf 106115288670369) (lf 8191029983444245594120) (lf 106115288670369) (lf 106115288670369)) (node (lf 132507057660081) (lf 999900283486847014) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 385035) (lf 1116991671687872523) (lf 385035) (lf 385035)) (node (lf 12416491657) (lf 1053936877919043628) (lf 12416491657) (lf 12416491657)) (node (lf 6375989319) (lf 5903624713299868942348) (lf 6375989319) (lf 6375989319)) (node (lf 3195139) (lf 127556100227134) (lf 3195139) (lf 3195139))) (node (node (lf 29138736029701) (lf 1053962166686400523) (lf 29138736029701) (lf 29138736029701)) (node (lf 16040583343) (lf 1035927976699035702) (lf 16040583343) (lf 16040583343)) (node (lf 745501) (lf 720657310145576980) (lf 745501) (lf 745501)) (lf 3162411)) (node (node (lf 10537361555) (lf 8486367048604578218008) (lf 10537361555) (lf 10537361555)) (node (lf 105015642841239) (lf 136347495727176) (lf 105015642841239) (lf 105015642841239)) (node (lf 136905372803303) (lf 7453250302382673575962) (lf 136905372803303) (lf 136905372803303)) (lf 3539301))) (node (node (node (lf 1335443) (lf 85767678558219) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 1116978477548732444) (lf 11476983971) (lf 11476983971)) (node (lf 56629748359235) (lf 7674584199774221926408) (lf 56629748359235) (lf 56629748359235)) (node (lf 2023635) (lf 1044931881982099498) (lf 2023635) (lf 2023635))) (node (node (lf 1695879) (lf 105562176553024) (lf 1695879) (lf 1695879)) (node (lf 96218878664867) (lf 8855256909476329340980) (lf 96218878664867) (lf 96218878664867)) (node (lf 1513254010252492816) (lf 6125012663782550487052) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3260681) (lf 999910174259609674) (lf 3260681) (lf 3260681))) (node (node (lf 84022336846697872777953286) (lf 1117019159478976523) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879686289) (lf 1053942375477182518) (lf 11879686289) (lf 11879686289)) (node (lf 17181688016) (lf 127553281654804) (lf 17181688016) (lf 17181688016)) (lf 3522869)) (node (node (lf 1946329101) (lf 9150566928849641881624) (lf 1946329101) (lf 1946329101)) (node (lf 106115288719513) (lf 1080990361923141718) (lf 106115288719513) (lf 106115288719513)) (node (lf 1071986469458690250) (lf 828753601639006240) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3539313))) (node (node (node (lf 1630343) (lf 94567060389932) (lf 1630343) (lf 1630343)) (node (lf 10773348927598900822020) (lf 819749695953223724) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 48933166964745) (lf 8781442887394336833544) (lf 48933166964745) (lf 48933166964745)) (node (lf 7986667575) (lf 999895880608448560) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731940489) (lf 1116998268757737483) (lf 9731940489) (lf 9731940489)) (node (lf 1351106279510458380) (lf 1116991671688036404) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1728661) (lf 828755799320117260) (lf 1728661) (lf 1728661)) (lf 3178773)) (node (node (lf 18143619768329) (lf 8855139800492854706200) (lf 18143619768329) (lf 18143619768329)) (node (lf 1499315) (lf 1035933474257289280) (lf 1499315) (lf 1499315)) (node (lf 195719848542244) (lf 7305703369191469744150) (lf 195719848542244) (lf 195719848542244)) (lf 3293511)) (node (node (lf 2080595991) (lf 774704904525938716) (lf 2080595991) (lf 2080595991)) (node (lf 12819194011) (lf 1117021358502264932) (lf 12819194011) (lf 12819194011)) (node (lf 7584211047) (lf 1044943975939096608) (lf 7584211047) (lf 7584211047)) (lf 3416479))) (node (node (node (lf 1269899) (lf 98961818288139) (lf 1269899) (lf 1269899)) (node (lf 15503515811) (lf 94564711465004) (lf 15503515811) (lf 15503515811)) (node (lf 1941707) (lf 8191246156226359771144) (lf 1941707) (lf 1941707)) (node (lf 140754200363192) (lf 114361558040656) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 5570224147) (lf 131950724382792) (lf 5570224147) (lf 5570224147)) (node (lf 7449485359) (lf 8634112153373526245428) (lf 7449485359) (lf 7449485359)) (node (lf 1549287205854838808) (lf 1044943974596919308) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3326235)) (node (node (lf 101715094462601) (lf 8043591147639215128600) (lf 101715094462601) (lf 101715094462601)) (node (lf 828761849185206420) (lf 8855491103254022799424) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 131407277777063) (lf 8191246163922941165590) (lf 131407277777063) (lf 131407277777063)) (lf 3342681)) (node (node (lf 1318945) (lf 819740898920677404) (lf 1318945) (lf 1318945)) (node (lf 12953575599) (lf 828743704423596040) (lf 12953575599) (lf 12953575599)) (node (lf 1080995317913796814) (lf 7674737337554715590692) (lf 1080995317913796814) (lf 1080995317913796814)) (lf 702645113813434392)))) (node (node (node (node (lf 548869) (lf 1080947480969019403) (lf 548869) (lf 548869)) (node (lf 10805780625) (lf 1035913683047989276) (lf 10805780625) (lf 10805780625)) (node (lf 869299194036617376) (lf 828747002958528520) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9445818464107210014896) (lf 7453376409769309945894) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 647215) (lf 100060390408203) (lf 647215) (lf 647215)) (node (lf 15637881009) (lf 8855473077860397006892) (lf 15637881009) (lf 15637881009)) (node (lf 14027448519) (lf 6493920523659648335884) (lf 14027448519) (lf 14027448519)) (node (lf 3318163) (lf 1044946177512521798) (lf 3318163) (lf 3318163))) (node (node (lf 12147925139) (lf 1117012563684425818) (lf 12147925139) (lf 12147925139)) (node (lf 35737416605713) (lf 981884780365398070) (lf 35737416605713) (lf 35737416605713)) (node (lf 6376087631) (lf 1044928581970771988) (lf 6376087631) (lf 6376087631)) (lf 3375405)) (node (node (lf 14698143899) (lf 83569595187224) (lf 14698143899) (lf 14698143899)) (node (lf 135801968320663) (lf 1080992560946430024) (lf 135801968320663) (lf 135801968320663)) (node (lf 136355549880550) (lf 891813891624452122) (lf 136355549880550) (lf 136355549880550)) (lf 3359083))) (node (node (node (lf 2483101701) (lf 1053928081825431559) (lf 2483101701) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 8855491083462813499420) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687883331) (lf 7305658325498614562824) (lf 56630687883331) (lf 56630687883331)) (node (lf 1728691) (lf 7674737340853250474026) (lf 1728691) (lf 1728691))) (node (node (lf 7600842271574581133446) (lf 105562445103168) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 15772000427) (lf 8043645206227906461748) (lf 15772000427) (lf 15772000427)) (node (lf 1712335) (lf 7453178237092054122508) (lf 1712335) (lf 1712335)) (node (lf 3195149) (lf 1071971067906162768) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546408279781031942) (lf 1117021358502264843) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953460881) (lf 9150620988537844842550) (lf 12953460881) (lf 12953460881)) (node (lf 17181573280) (lf 828750302432985110) (lf 17181573280) (lf 17181573280)) (lf 3350935)) (node (node (lf 86322065875085) (lf 1116976278525476888) (lf 86322065875085) (lf 86322065875085)) (node (lf 136901614297241) (lf 1035947767908565082) (lf 136901614297241) (lf 136901614297241)) (node (lf 1071985919098699946) (lf 1044928582776078368) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3473779))) (node (node (node (lf 9739988966106397196292) (lf 1035922479140667403) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12148121765) (lf 8633895976193365557292) (lf 12148121765) (lf 12148121765)) (node (lf 58829174300739) (lf 101164197281800) (lf 58829174300739) (lf 58829174300739)) (node (lf 136356019617974) (lf 891817192172601406) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 11879456905) (lf 119852807815175) (lf 11879456905) (lf 11879456905)) (node (lf 97318390292621) (lf 1053941275965440052) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106488855) (lf 7305703363693911605260) (lf 48934106488855) (lf 48934106488855)) (lf 3162391)) (node (node (lf 48930482233365) (lf 774702703623634968) (lf 48930482233365) (lf 48930482233365)) (node (lf 1466515) (lf 981890278594658368) (lf 1466515) (lf 1466515)) (node (lf 1892455) (lf 891813891356016662) (lf 1892455) (lf 1892455)) (lf 3244363)) (node (node (lf 6375596055) (lf 9150359765465805717532) (lf 6375596055) (lf 6375596055)) (node (lf 12752076954) (lf 9150666050922397696102) (lf 12752076954) (lf 12752076954)) (node (lf 7584210991) (lf 828753601907441700) (lf 7584210991) (lf 7584210991)) (lf 3441023))) (node (node (node (lf 80999653353768227677749252) (lf 98962757812235) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8486322024707295297670) (lf 1116987273641525292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1712269) (lf 1044946173351772168) (lf 1712269) (lf 1712269)) (node (lf 210014640652382) (lf 122058139484248) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12013707411) (lf 119855827861590) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 9150639001836842729524) (lf 4228243495) (lf 4228243495)) (node (lf 6376087579) (lf 127552744783884) (lf 6376087579) (lf 6376087579)) (lf 3211553)) (node (node (lf 720660063086346376) (lf 8855247886883911794712) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638307581975) (lf 126450683002952) (lf 34638307581975) (lf 34638307581975)) (node (lf 131407143526567) (lf 936831191771381782) (lf 131407143526567) (lf 131407143526567)) (lf 3473755)) (node (node (lf 35736342732825) (lf 8855256896282189807644) (lf 35736342732825) (lf 35736342732825)) (node (lf 864796144030826654) (lf 666607517547266056) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1080995317645164718) (lf 999889283538681892) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 810731499300257803)))) (node (node (node (node (lf 286739) (lf 774704900767711243) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 981870487385358364) (lf 1335331) (lf 1335331)) (node (lf 1153027619828400288) (lf 1044919785072312328) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 9445818463007429755056) (lf 1044943976341749798) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1302673) (lf 100062269456391) (lf 1302673) (lf 1302673)) (node (lf 1044936280432230564) (lf 9150666019036560490540) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14966972619) (lf 7453151215494289850380) (lf 14966972619) (lf 14966972619)) (node (lf 3449251) (lf 8781587036667273412678) (lf 3449251) (lf 3449251))) (node (node (lf 12147990677) (lf 128649974808587) (lf 12147990677) (lf 12147990677)) (node (lf 11216124826914795126800) (lf 1080963973643943990) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12913148743045081579550) (lf 855765298966937620) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3522861)) (node (node (lf 18143888236565) (lf 1116976278525247512) (lf 18143888236565) (lf 18143888236565)) (node (lf 9076626847213796245654) (lf 1035947767908483158) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1630363545429098538) (lf 7674737332057157451802) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3539307))) (node (node (node (lf 1105927) (lf 1116978477548142603) (lf 1105927) (lf 1105927)) (node (lf 55528894275619) (lf 810742495758942252) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217821735768226848774) (lf 7674611221371986198536) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8121147495) (lf 101166881636400) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473613) (lf 105562445217856) (lf 3288473613) (lf 3288473613)) (node (lf 15771984035) (lf 8855301945472603127860) (lf 15771984035) (lf 15771984035)) (node (lf 1728595) (lf 7305631306099873546252) (lf 1728595) (lf 1728595)) (lf 3326221)) (node (node (lf 711652314142883974) (lf 1117024657037197323) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1466419) (lf 105558888218688) (lf 1466419) (lf 1466419)) (node (lf 6778806339) (lf 7305649325995941199894) (lf 6778806339) (lf 6778806339)) (lf 3473729)) (node (node (lf 87971467575436) (lf 9150638986443679940632) (lf 87971467575436) (lf 87971467575436)) (node (lf 12416622745) (lf 9150621008329054142554) (lf 12416622745) (lf 12416622745)) (node (lf 1974509) (lf 891813892027105312) (lf 1974509) (lf 1974509)) (lf 3408249))) (node (node (node (lf 10268844169) (lf 1116987274648551468) (lf 10268844169) (lf 10268844169)) (node (lf 56628540137507) (lf 864785692227010604) (lf 56628540137507) (lf 56628540137507)) (node (lf 99740291233317385788735498) (lf 7305766411889671651336) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 206716307161176) (lf 936857586492899398) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 14027202705) (lf 9328951368) (lf 14027202705) (lf 14027202705)) (node (lf 1062946280693907620) (lf 8486484157588052852788) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038939215151126) (lf 936849886958714892) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3293463)) (node (node (lf 10330573011789929414664) (lf 8486276976612030644248) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 169328347856916) (lf 9150566950839874437184) (lf 169328347856916) (lf 169328347856916)) (node (lf 13208400242012121219142) (lf 127555698081814) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3244369)) (node (node (lf 12819112095) (lf 810733700605444124) (lf 12819112095) (lf 12819112095)) (node (lf 35738356211759) (lf 5903588682303826657288) (lf 35738356211759) (lf 35738356211759)) (node (lf 7449927759) (lf 7453250307880231714852) (lf 7449927759) (lf 7449927759)) (lf 83571943604235))) (node (node (node (lf 95118293082253) (lf 1035926879670681652) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879637129) (lf 1080958476085805100) (lf 11879637129) (lf 11879637129)) (node (lf 1695823) (lf 8781587002582412951560) (lf 1695823) (lf 1695823)) (node (lf 17249018097) (lf 130857454469230) (lf 17249018097) (lf 17249018097))) (node (node (lf 14161207443) (lf 128649974693899) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 8043645207327418089526) (lf 11879702695) (lf 11879702695)) (node (lf 12765570287405265141786) (lf 828744804740546580) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3195173)) (node (node (lf 828750302635262088) (lf 8043600154838469885976) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 11437512784544503578646) (lf 119853479051336) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 131407143297191) (lf 7305631313796454940698) (lf 131407143297191) (lf 131407143297191)) (lf 3277151)) (node (node (lf 10625473221738958618640) (lf 864776897073512476) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 175926223028256) (lf 5903633718300100444168) (lf 175926223028256) (lf 175926223028256)) (node (lf 202317723713616) (lf 828759099599880230) (lf 202317723713616) (lf 202317723713616)) (lf 864774700399067160)))) (node (node (node (node (lf 1204359) (lf 864776894657298443) (lf 1204359) (lf 1204359)) (node (lf 3422871587) (lf 9150566931048665137180) (lf 3422871587) (lf 3422871587)) (node (lf 5570650179) (lf 720650713075810312) (lf 5570650179) (lf 5570650179)) (node (lf 811059) (lf 127554489614374) (lf 811059) (lf 811059))) (node (node (lf 1433739) (lf 1035927976698888203) (lf 1433739) (lf 1433739)) (node (lf 1400875) (lf 8043600170231632674868) (lf 1400875) (lf 1400875)) (node (lf 16040845519) (lf 1044916486805815308) (lf 16040845519) (lf 16040845519)) (node (lf 3383707) (lf 1044957172628963398) (lf 3383707) (lf 3383707))) (node (node (lf 47830433718291) (lf 136347495727115) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030849709) (lf 8634058111277509328950) (lf 132503030849709) (lf 132503030849709)) (node (lf 17248805073) (lf 1044943975133790228) (lf 17248805073) (lf 17248805073)) (lf 3375413)) (node (node (lf 1946378253) (lf 1116976278525362200) (lf 1946378253) (lf 1946378253)) (node (lf 12416639157) (lf 128649974808662) (lf 12416639157) (lf 12416639157)) (node (lf 130307900137643) (lf 1071941381092212762) (lf 130307900137643) (lf 130307900137643)) (lf 3408241))) (node (node (node (lf 581639) (lf 819749699509993516) (lf 581639) (lf 581639)) (node (lf 55528894275589) (lf 8633886968994110799916) (lf 55528894275589) (lf 55528894275589)) (node (lf 15436669062) (lf 7674638242969750470664) (lf 15436669062) (lf 15436669062)) (node (lf 974935) (lf 8191246178216592326704) (lf 974935) (lf 974935))) (node (node (lf 5435957257) (lf 1053947875249963072) (lf 5435957257) (lf 5435957257)) (node (lf 26941055131661) (lf 98962757976116) (lf 26941055131661) (lf 26941055131661)) (node (lf 12470404365078690807826) (lf 828753600296828940) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 3260687)) (node (node (lf 1253401) (lf 8043483061248158040088) (lf 1253401) (lf 1253401)) (node (lf 12282405043) (lf 1053947873035092032) (lf 12282405043) (lf 12282405043)) (node (lf 15772475619) (lf 7305658333195195957270) (lf 15772475619) (lf 15772475619)) (lf 3162439)) (node (node (lf 2214846491) (lf 7084324429206577840156) (lf 2214846491) (lf 2214846491)) (node (lf 136902151184537) (lf 1053968763756265572) (lf 136902151184537) (lf 136902151184537)) (node (lf 62129856929895) (lf 1071957877122252832) (lf 62129856929895) (lf 62129856929895)) (lf 3506553))) (node (node (node (lf 221195) (lf 864790088797028363) (lf 221195) (lf 221195)) (node (lf 10847144912193109417990) (lf 8633941012189639344172) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129207314800843) (lf 8781505937789120135176) (lf 129207314800843) (lf 129207314800843)) (node (lf 140754200477928) (lf 1071965575314260038) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1812111379) (lf 128652189450312) (lf 1812111379) (lf 1812111379)) (node (lf 1433647) (lf 1035926877187637300) (lf 1433647) (lf 1433647)) (node (lf 66526426882121) (lf 7453376395475658784780) (lf 66526426882121) (lf 66526426882121)) (lf 3162395)) (node (node (lf 84122774184073) (lf 6715425574329711493144) (lf 84122774184073) (lf 84122774184073)) (node (lf 99517816152213) (lf 1116998268758032448) (lf 99517816152213) (lf 99517816152213)) (node (lf 131407277777123) (lf 1044939577221431318) (lf 131407277777123) (lf 131407277777123)) (lf 3408215)) (node (node (lf 14966579355) (lf 8633886960198017777692) (lf 14966579355) (lf 14966579355)) (node (lf 4362592287) (lf 5534689829625983565832) (lf 4362592287) (lf 4362592287)) (node (lf 132507192090831) (lf 936849888569327652) (lf 132507192090831) (lf 132507192090831)) (lf 9060401163))) (node (node (node (lf 774704907479523466) (lf 1053941278180196404) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 15637733513) (lf 8634058105779951190060) (lf 15637733513) (lf 15637733513)) (node (lf 7449747535) (lf 1044957168468213768) (lf 7449747535) (lf 7449747535)) (node (lf 17248952513) (lf 8191246185913173721150) (lf 17248952513) (lf 17248952513))) (node (node (lf 1220629) (lf 136347495612427) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 9150449851752004452406) (lf 12819226795) (lf 12819226795)) (node (lf 122060489244826) (lf 7305604288900155785236) (lf 122060489244826) (lf 122060489244826)) (lf 3227943)) (node (node (lf 10404368998033136959498) (lf 9150404799263056248856) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015777091735) (lf 1117012562409111624) (lf 105015777091735) (lf 105015777091735)) (node (lf 8781695141208057757862) (lf 738675007189975066) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375461)) (node (node (lf 10805829789) (lf 9150449837458353291292) (lf 10805829789) (lf 10805829789)) (node (lf 106115691389089) (lf 7305586267904576503816) (lf 106115691389089) (lf 106115691389089)) (node (lf 141303419363561) (lf 891813892429758502) (lf 141303419363561) (lf 141303419363561)) (lf 83567715745803))))) (node (node (node (node (node (lf 90117) (lf 1035911486239457304) (lf 90117) (lf 90117)) (node (lf 106113677893777) (lf 1116978477548503068) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197695665) (lf 1044917586049024008) (lf 141300197695665) (lf 141300197695665)) (node (lf 141303419314385) (lf 127555698212902) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 385031) (lf 864791193341919286) (lf 385031) (lf 385031)) (node (lf 15637880997) (lf 1080958476085919788) (lf 15637880997) (lf 15637880997)) (node (lf 7449731143) (lf 6051198665889813790732) (lf 7449731143) (lf 7449731143)) (node (lf 3227907) (lf 1071984267414585406) (lf 3227907) (lf 3227907))) (node (node (lf 10182728842672787832836) (lf 1080983766665396314) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1450033) (lf 1053942375476953142) (lf 1450033) (lf 1450033)) (node (lf 23354621980) (lf 1044925283435839508) (lf 23354621980) (lf 23354621980)) (lf 3195179)) (node (node (lf 120407060603027) (lf 8633941001194523066392) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015642742935) (lf 1053968763756265544) (lf 105015642742935) (lf 105015642742935)) (node (lf 16175145191) (lf 7305703371390492999706) (lf 16175145191) (lf 16175145191)) (lf 3359079))) (node (node (node (lf 89070240874630) (lf 981870486713761803) (lf 89070240874630) (lf 89070240874630)) (node (lf 12013854883) (lf 8634112140179386712092) (lf 12013854883) (lf 12013854883)) (node (lf 47834058006599) (lf 738665111585325064) (lf 47834058006599) (lf 47834058006599)) (node (lf 2023603) (lf 936849888971980842) (lf 2023603) (lf 2023603))) (node (node (lf 1433759) (lf 105557948629003) (lf 1433759) (lf 1433759)) (node (lf 11745468587) (lf 9150404814656219037748) (lf 11745468587) (lf 11745468587)) (node (lf 12396716465226540187664) (lf 6272586616372495335436) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3293449) (lf 127556905533514) (lf 3293449) (lf 3293449))) (node (node (lf 84023517438318590189256710) (lf 1117019160754192486) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16174686381) (lf 1080963973644058678) (lf 16174686381) (lf 16174686381)) (node (lf 14899871904) (lf 7305604289999667413014) (lf 14899871904) (lf 14899871904)) (lf 3359031)) (node (node (lf 10477894764999764770828) (lf 1035911484024848408) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 136902151184567) (lf 1117019159478976598) (lf 136902151184567) (lf 136902151184567)) (node (lf 1071986469458690218) (lf 7305658338692754096160) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3359091))) (node (node (node (lf 1122313) (lf 981879282806915079) (lf 1122313) (lf 1122313)) (node (lf 10773348927599370608644) (lf 8043600165833586163756) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 48933703852041) (lf 891813890416492552) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712130791) (lf 127555160703024) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 5771952135) (lf 10805715085) (lf 10805715085)) (node (lf 1351104630041640972) (lf 981883680853770292) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1720468) (lf 7305676342096147333132) (lf 1720468) (lf 1720468)) (lf 3195157)) (node (node (lf 48930482233367) (lf 9150287705672744402968) (lf 48930482233367) (lf 48930482233367)) (node (lf 12282388643) (lf 1053947873035206720) (lf 12282388643) (lf 12282388643)) (node (lf 195719848542244) (lf 792716003695263766) (lf 195719848542244) (lf 195719848542244)) (lf 3342663)) (node (node (lf 4228112411) (lf 8486276978811053899804) (lf 4228112411) (lf 4228112411)) (node (lf 12013887643) (lf 1117024657037197412) (lf 12013887643) (lf 12013887643)) (node (lf 62129856897103) (lf 936836689329520672) (lf 62129856897103) (lf 62129856897103)) (lf 3359103))) (node (node (node (lf 1400971) (lf 98965375336500) (lf 1400971) (lf 1400971)) (node (lf 15503581351) (lf 1035922479140896812) (lf 15503581351) (lf 15503581351)) (node (lf 1663117) (lf 1044943974328483848) (lf 1663117) (lf 1663117)) (node (lf 2105581) (lf 999913478834339920) (lf 2105581) (lf 2105581))) (node (node (lf 82814444134824463330082835) (lf 136347495497735) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3154468903) (lf 8855473082258443518004) (lf 3154468903) (lf 3154468903)) (node (lf 1794139) (lf 909804096448970764) (lf 1794139) (lf 1794139)) (lf 3391773)) (node (node (lf 88520954912905) (lf 810731502521712664) (lf 88520954912905) (lf 88520954912905)) (node (lf 99517749035156) (lf 9150639008433912496192) (lf 99517749035156) (lf 99517749035156)) (node (lf 135805324288199) (lf 1044943975268007958) (lf 135805324288199) (lf 135805324288199)) (lf 3359067)) (node (node (lf 35736342749213) (lf 8043600157037493141532) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575583) (lf 7010429355525432049672) (lf 12953575583) (lf 12953575583)) (node (lf 1080995317913796782) (lf 891802892078989348) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 774702707851493400)))) (node (node (node (node (lf 155659) (lf 1116976278524854279) (lf 155659) (lf 155659)) (node (lf 12953329817) (lf 1053928081825906716) (lf 12953329817) (lf 12953329817)) (node (lf 1153027620231119024) (lf 7305604282303086018568) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8892402629997261095088) (lf 7674737338654227218470) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 81605370723245044590002182) (lf 100064886849590) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15637815433) (lf 9150620983040286703660) (lf 15637815433) (lf 15637815433)) (node (lf 14966989007) (lf 828743704692031500) (lf 14966989007) (lf 14966989007)) (node (lf 3326211) (lf 8781560015069509140550) (lf 3326211) (lf 3326211))) (node (node (lf 99516339658901) (lf 126452897726564) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446957) (lf 100062269718582) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376087583) (lf 1044931880505704468) (lf 6376087583) (lf 6376087583)) (lf 3391789)) (node (node (lf 14698111123) (lf 1035911484024619032) (lf 14698111123) (lf 14698111123)) (node (lf 7010591510958326464662) (lf 1117021358502264904) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925227) (lf 936849887898239002) (lf 1925227) (lf 1925227)) (lf 3391851))) (node (node (node (lf 1409392645) (lf 1053928081825431563) (lf 1409392645) (lf 1409392645)) (node (lf 1351717) (lf 9150638988642703196188) (lf 1351717) (lf 1351717)) (node (lf 56630687948871) (lf 7674593206973476683784) (lf 56630687948871) (lf 56630687948871)) (node (lf 135255098540210) (lf 1044943976610185258) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1187857) (lf 981890281211904064) (lf 1187857) (lf 1187857)) (node (lf 11745452195) (lf 864790091213045812) (lf 11745452195) (lf 11745452195)) (node (lf 1974481) (lf 693631314334793740) (lf 1974481) (lf 1974481)) (node (lf 3244301) (lf 1071984268622544976) (lf 3244301) (lf 3244301))) (node (node (lf 100615582834835) (lf 1117021359777448042) (lf 100615582834835) (lf 100615582834835)) (node (lf 16174817457) (lf 8855491097756464660534) (lf 16174817457) (lf 16174817457)) (node (lf 1859683) (lf 7305631311597431685142) (lf 1859683) (lf 1859683)) (lf 3375425)) (node (node (lf 88521223348365) (lf 8634112137980363456536) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526453) (lf 1053962166686482522) (lf 12953526453) (lf 12953526453)) (node (lf 16175177963) (lf 7305703374689027883040) (lf 16175177963) (lf 16175177963)) (lf 3539315))) (node (node (node (lf 79791760533807327459983364) (lf 1053936877918584843) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 98967590576290) (lf 8855256905078282829868) (lf 98967590576290) (lf 98967590576290)) (node (lf 12175256455500754599946) (lf 999900281473581064) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2039929) (lf 936853188446388286) (lf 2039929) (lf 2039929))) (node (node (lf 14026940553) (lf 6711476231) (lf 14026940553) (lf 14026940553)) (node (lf 95119232770189) (lf 1080962874132316212) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232641470487) (lf 792710506137124876) (lf 52232641470487) (lf 52232641470487)) (lf 3211543)) (node (node (lf 48929945329673) (lf 774702704563159064) (lf 48929945329673) (lf 48929945329673)) (node (lf 1482805) (lf 8486484164185122619456) (lf 1482805) (lf 1482805)) (node (lf 56631493189671) (lf 936849887629803542) (lf 56631493189671) (lf 56631493189671)) (lf 3342667)) (node (node (lf 6375858207) (lf 6715425576528734748700) (lf 6375858207) (lf 6375858207)) (node (lf 11946770586) (lf 9150666053121420951658) (lf 11946770586) (lf 11946770586)) (node (lf 7449960551) (lf 7305658340891777351716) (lf 7449960551) (lf 7449960551)) (lf 3473791))) (node (node (node (lf 9887580933094851559428) (lf 98965375451188) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12416508069) (lf 94564711579692) (lf 12416508069) (lf 12416508069)) (node (lf 15906513037) (lf 936823495189987336) (lf 15906513037) (lf 15906513037)) (node (lf 210014640652350) (lf 15570763864) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14161191059) (lf 6711590923) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 9150666023434607001652) (lf 7449468967) (lf 7449468967)) (node (lf 6107586635) (lf 1071933684510818316) (lf 6107586635) (lf 6107586635)) (lf 3244321)) (node (node (lf 828750302635278484) (lf 9150395792063801491480) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 65424633159703) (lf 128649974693960) (lf 65424633159703) (lf 65424633159703)) (node (lf 127008828350631) (lf 999881586957287446) (lf 127008828350631) (lf 127008828350631)) (lf 3490139)) (node (node (lf 35736342732817) (lf 864776895194464284) (lf 35736342732817) (lf 35736342732817)) (node (lf 1581121) (lf 8191020976244990836744) (lf 1581121) (lf 1581121)) (node (lf 1076488969238724782) (lf 127554355396644) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 810731505138958360)))) (node (node (node (node (lf 548883) (lf 810733698323546123) (lf 548883) (lf 548883)) (node (lf 2617548835) (lf 8486484144393913319452) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 828750301493461000) (lf 5033746499) (lf 5033746499)) (node (lf 974947) (lf 909818390100131878) (lf 974947) (lf 974947))) (node (node (lf 1433745) (lf 100064618643510) (lf 1433745) (lf 1433745)) (node (lf 1044931881714614408) (lf 7084369478396991160372) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 16040714443) (lf 7674512144379207122956) (lf 16040714443) (lf 16040714443)) (node (lf 3482023) (lf 999907975236354118) (lf 3482023) (lf 3482023))) (node (node (lf 810733705035423890) (lf 131948912345095) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 11216124835161333678096) (lf 1116992771199778870) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14967070927) (lf 7674737328758622568468) (lf 14967070927) (lf 14967070927)) (lf 3178801)) (node (node (lf 18143888236557) (lf 83569595301912) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361651826838) (lf 1053962166686400598) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1630363545428901930) (lf 891797394520850458) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3285391))) (node (node (node (lf 73735) (lf 810742494416699403) (lf 73735) (lf 73735)) (node (lf 29140078338053) (lf 8043591158634331406380) (lf 29140078338053) (lf 29140078338053)) (node (lf 98531217821735768159698950) (lf 1044928581165465608) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121147479) (lf 7305766433879904206896) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957261) (lf 1035933474257109003) (lf 5435957261) (lf 5435957261)) (node (lf 8633859947400709554314) (lf 9150449850652492824628) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107619411) (lf 720652912099065868) (lf 6107619411) (lf 6107619411)) (lf 3162383)) (node (node (lf 819738705199775878) (lf 1117024658312331376) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3691421747) (lf 981890277923422272) (lf 3691421747) (lf 3691421747)) (node (lf 6778806307) (lf 738672808166719510) (lf 6778806307) (lf 6778806307)) (lf 3522881)) (node (node (lf 86321998758028) (lf 9150666008041444212760) (lf 86321998758028) (lf 86321998758028)) (node (lf 16711622837) (lf 8855491117547673960538) (lf 16711622837) (lf 16711622837)) (node (lf 16175177901) (lf 936849888300892192) (lf 16175177901) (lf 16175177901)) (lf 3424633))) (node (node (node (lf 83572548509830) (lf 1116987273641295883) (lf 83572548509830) (lf 83572548509830)) (node (lf 56628540203047) (lf 8043645201829859950636) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698537163) (lf 7674701293364533772296) (lf 14698537163) (lf 14698537163)) (node (lf 25233924184) (lf 108863999901766) (lf 25233924184) (lf 25233924184))) (node (node (lf 7674638256168252833928) (lf 126452897726536) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1062946280693907596) (lf 8634058110177997701172) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 103367511405016791359471638) (lf 101164465717260) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3326231)) (node (node (lf 10330573015638421454856) (lf 8633850929201975492632) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1387137825643986964) (lf 1035933474257403968) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 13208400242012121219110) (lf 1071957876451164182) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342673)) (node (node (lf 14966595743) (lf 8043591149838238384156) (lf 14966595743) (lf 14966595743)) (node (lf 35738356211743) (lf 7305541231908302716936) (lf 35738356211743) (lf 35738356211743)) (node (lf 7449927727) (lf 1044928583044513828) (lf 7449927727) (lf 7449927727)) (lf 100064618266635))) (node (node (node (lf 10537279629) (lf 1053941275965161479) (lf 10537279629) (lf 10537279629)) (node (lf 15637815463) (lf 1116987273641639980) (lf 15637815463) (lf 15637815463)) (node (lf 5436465227) (lf 999873890375893000) (lf 5436465227) (lf 5436465227)) (node (lf 2105593) (lf 7453376422963449479230) (lf 2105593) (lf 2105593))) (node (node (lf 12013756563) (lf 128652189450326) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 864791190724673590) (lf 12819243183) (lf 12819243183)) (node (lf 122610245066907) (lf 7010438369321756573716) (lf 122610245066907) (lf 122610245066907)) (lf 3227941)) (node (node (lf 1269787) (lf 819738701776470040) (lf 1269787) (lf 1269787)) (node (lf 11437512780695877238806) (lf 1035947767908483144) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 135805189808295) (lf 7453205266386399789082) (lf 135805189808295) (lf 135805189808295)) (lf 3318163)) (node (node (lf 10625612834976808796184) (lf 8486367050803601473564) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 1441187619047604256) (lf 6493929528659879837704) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 202317723713584) (lf 7305703377987562766374) (lf 202317723713584) (lf 202317723713584)) (lf 864774695634010123)))) (node (node (node (node (lf 1335431) (lf 85770967253020) (lf 1335431) (lf 1335431)) (node (lf 11476967587) (lf 1035913683048103964) (lf 11476967587) (lf 11476967587)) (node (lf 11880144581317376917571) (lf 1044923083607244808) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 679987) (lf 1044957170481479718) (lf 679987) (lf 679987))) (node (node (lf 1695883) (lf 1053942377423388726) (lf 1695883) (lf 1695883)) (node (lf 10994466657705893576714) (lf 819754094939258932) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1712209) (lf 8781316788803793485836) (lf 1712209) (lf 1712209)) (node (lf 3178761) (lf 8781650087062056714310) (lf 3178761) (lf 3178761))) (node (node (lf 30238650343447) (lf 136348770959460) (lf 30238650343447) (lf 30238650343447)) (node (lf 12953460911) (lf 8855419040162426601526) (lf 12953460911) (lf 12953460911)) (node (lf 14966988961) (lf 936830092259754004) (lf 14966988961) (lf 14966988961)) (lf 3391797)) (node (node (lf 18143888187405) (lf 981868288362102808) (lf 18143888187405) (lf 18143888187405)) (node (lf 101717107974297) (lf 131948912345174) (lf 101717107974297) (lf 101717107974297)) (node (lf 131407411962027) (lf 7305649331493499338784) (lf 131407411962027) (lf 131407411962027)) (lf 3441009))) (node (node (node (lf 1122439) (lf 864785690750451723) (lf 1122439) (lf 1122439)) (node (lf 10773132750418740527108) (lf 9150395803058917769260) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 126457663250566) (lf 792708307113869320) (lf 126457663250566) (lf 126457663250566)) (node (lf 974903) (lf 1044943977012838448) (lf 974903) (lf 974903))) (node (node (lf 3288604689) (lf 1080969472745799744) (lf 3288604689) (lf 3288604689)) (node (lf 24741897609229) (lf 1035926877187407924) (lf 24741897609229) (lf 24741897609229)) (node (lf 1794259) (lf 7305658327697637818380) (lf 1794259) (lf 1794259)) (lf 3293455)) (node (node (lf 18143619768341) (lf 702645111464624152) (lf 18143619768341) (lf 18143619768341)) (node (lf 1482931) (lf 1080969471201968192) (lf 1482931) (lf 1482931)) (node (lf 15504007331) (lf 747680007421476886) (lf 15504007331) (lf 15504007331)) (lf 3211591)) (node (node (lf 2214846487) (lf 774704902646890524) (lf 2214846487) (lf 2214846487)) (node (lf 16711622809) (lf 1080990361923141732) (lf 16711622809) (lf 16711622809)) (node (lf 7584211051) (lf 7305766425083811184672) (lf 7584211051) (lf 7584211051)) (lf 3539321))) (node (node (node (lf 352267) (lf 98965106786356) (lf 352267) (lf 352267)) (node (lf 88859811120685952352403462) (lf 9150449846254446313516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053962173398212746) (lf 7453376393276635529224) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1153058410315186360) (lf 936859785516154954) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5570207763) (lf 131948912115719) (lf 5570207763) (lf 5570207763)) (node (lf 3288719403) (lf 1053941275965554740) (lf 3288719403) (lf 3288719403)) (node (lf 48934106505241) (lf 7674737324360576057356) (lf 48934106505241) (lf 48934106505241)) (lf 3195163)) (node (node (lf 101715094462613) (lf 7084360455804573614104) (lf 101715094462613) (lf 101715094462613)) (node (lf 101716973625493) (lf 8634112159970596012096) (lf 101716973625493) (lf 101716973625493)) (node (lf 128108608643271) (lf 7453376400973216923670) (lf 128108608643271) (lf 128108608643271)) (lf 3424599)) (node (node (lf 12819095703) (lf 8855247889082935050268) (lf 12819095703) (lf 12819095703)) (node (lf 4228309039) (lf 5682263782215928414216) (lf 4228309039) (lf 4228309039)) (node (lf 132507192090799) (lf 101166076330020) (lf 132507192090799) (lf 132507192090799)) (lf 126452897726475))) (node (node (node (lf 253969) (lf 1080962874132037639) (lf 253969) (lf 253969)) (node (lf 12416589989) (lf 8855419034664868462636) (lf 12416589989) (lf 12416589989)) (node (lf 5302214727) (lf 1071984263790706696) (lf 5302214727) (lf 5302214727)) (node (lf 2105537) (lf 909831584239665214) (lf 2105537) (lf 2105537))) (node (node (lf 29138736029715) (lf 119853479051271) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040452267) (lf 100061330079798) (lf 16040452267) (lf 16040452267)) (node (lf 122060489179290) (lf 693635712381304852) (lf 122060489179290) (lf 122060489179290)) (lf 3260711)) (node (node (lf 87421711769747) (lf 864774696171208728) (lf 87421711769747) (lf 87421711769747)) (node (lf 135802505339063) (lf 126450683117640) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076843046387410583718) (lf 828753601236353050) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391845)) (node (node (lf 10805829785) (lf 85768618442780) (lf 10805829785) (lf 10805829785)) (node (lf 141300197744825) (lf 7453160220494521352200) (lf 141300197744825) (lf 141300197744825)) (node (lf 132507192074449) (lf 909828290939273254) (lf 132507192074449) (lf 132507192074449)) (lf 83571944112152))))) (node (node (node (node (node (lf 155653) (lf 1035911484024225803) (lf 155653) (lf 155653)) (node (lf 10805813393) (lf 981870486714236956) (lf 10805813393) (lf 10805813393)) (node (lf 141300197695649) (lf 8781325793804024987656) (lf 141300197695649) (lf 141300197695649)) (node (lf 141303419117745) (lf 1071957877524906022) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 385055) (lf 100060390408199) (lf 385055) (lf 385055)) (node (lf 15637717129) (lf 1116987273641754668) (lf 15637717129) (lf 15637717129)) (node (lf 7449862223) (lf 6124985642184786214924) (lf 7449862223) (lf 7449862223)) (node (lf 3260675) (lf 909835982286176326) (lf 3260675) (lf 3260675))) (node (node (lf 10268876947) (lf 1117012563415990362) (lf 10268876947) (lf 10268876947)) (node (lf 35737416622125) (lf 1080963973643829302) (lf 35737416622125) (lf 35737416622125)) (node (lf 1826911) (lf 828753600833699860) (lf 1826911) (lf 1826911)) (lf 3244331)) (node (node (lf 14698127515) (lf 8855301930079440338968) (lf 14698127515) (lf 14698127515)) (node (lf 135802505322663) (lf 1080990361923141704) (lf 135802505322663) (lf 135802505322663)) (node (lf 16712016103) (lf 7453277323980437848090) (lf 16712016103) (lf 16712016103)) (lf 3424615))) (node (node (node (lf 872488965) (lf 85768618082315) (lf 872488965) (lf 872488965)) (node (lf 12013887651) (lf 8855473069064303984668) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 1044925282630533128) (lf 56630151028807) (lf 56630151028807)) (node (lf 1859795) (lf 101166478983210) (lf 1859795) (lf 1859795))) (node (node (lf 1695903) (lf 105562176667712) (lf 1695903) (lf 1695903)) (node (lf 11611234467) (lf 864790089333997620) (lf 11611234467) (lf 11611234467)) (node (lf 1513271052884099088) (lf 828747003226963980) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 3326217) (lf 999913472794493008) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546404981246148614) (lf 1080992560946429963) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 132504104607917) (lf 1116992771199893558) (lf 132504104607917) (lf 132504104607917)) (node (lf 17181687968) (lf 7453178242589612261398) (lf 17181687968) (lf 17181687968)) (lf 3424567)) (node (node (lf 88521223397525) (lf 1053925882802765848) (lf 88521223397525) (lf 88521223397525)) (node (lf 12416639129) (lf 1117021358502264918) (lf 12416639129) (lf 12416639129)) (node (lf 1071986469458493610) (lf 747685504979615776) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3391859))) (node (node (node (lf 40133852209157) (lf 981879286095626284) (lf 40133852209157) (lf 40133852209157)) (node (lf 11611185315) (lf 819749696892747820) (lf 11611185315) (lf 11611185315)) (node (lf 12101460473106039095304) (lf 909828288926007304) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16712130743) (lf 1071953475720118320) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879456909) (lf 9060401224) (lf 11879456909) (lf 11879456909)) (node (lf 1351106279510409228) (lf 98962758090804) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 52232775721031) (lf 1044928581433901068) (lf 52232775721031) (lf 52232775721031)) (lf 3227925)) (node (node (lf 48929945346057) (lf 6641602569237720039448) (lf 48929945346057) (lf 48929945346057)) (node (lf 12282388627) (lf 1080969471202082880) (lf 12282388627) (lf 12282388627)) (node (lf 195719848542244) (lf 1044931880639922198) (lf 195719848542244) (lf 195719848542244)) (lf 3457353)) (node (node (lf 6375596059) (lf 8633850931400998748188) (lf 6375596059) (lf 6375596059)) (node (lf 12752142506) (lf 8855491124144743727206) (lf 12752142506) (lf 12752142506)) (node (lf 62129856897071) (lf 999887084515426336) (lf 62129856897071) (lf 62129856897071)) (lf 3383707))) (node (node (node (lf 1663115) (lf 981883684142137396) (lf 1663115) (lf 1663115)) (node (lf 15503646887) (lf 1053936877918814252) (lf 15503646887) (lf 15503646887)) (node (lf 15906463885) (lf 8781541966586139164680) (lf 15906463885) (lf 15906463885)) (node (lf 2097388) (lf 127557308973136) (lf 2097388) (lf 2097388))) (node (node (lf 10134659219) (lf 136348502523976) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 9150620987438333214772) (lf 4228243499) (lf 4228243499)) (node (lf 6376087635) (lf 936825694213242892) (lf 6376087635) (lf 6376087635)) (lf 3440925)) (node (node (lf 101715631349909) (lf 8486313005409049673752) (lf 101715631349909) (lf 101715631349909)) (node (lf 1499191) (lf 9150666030031676768320) (lf 1499191) (lf 1499191)) (node (lf 128108608413863) (lf 8781541974282720559126) (lf 128108608413863) (lf 128108608413863)) (lf 3391835)) (node (node (lf 35736342749209) (lf 819740900799725596) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819292335) (lf 7305577260705321746440) (lf 12819292335) (lf 12819292335)) (node (lf 8855513644349823500462) (lf 1044943976207532068) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 774702701744422923)))) (node (node (node (node (lf 286731) (lf 1116976279532273688) (lf 286731) (lf 286731)) (node (lf 12953329809) (lf 1080949679992782876) (lf 12953329809) (lf 12953329809)) (node (lf 1153027620231119008) (lf 7453178234893030866952) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9445818464107209818288) (lf 891803991590617126) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1187979) (lf 100064618528822) (lf 1187979) (lf 1187979)) (node (lf 15637880969) (lf 8855491092258906521644) (lf 15637880969) (lf 15637880969)) (node (lf 16040730831) (lf 7010429357724455305228) (lf 16040730831) (lf 16040730831)) (node (lf 3350935) (lf 936857580050448454) (lf 3350935) (lf 3350935))) (node (node (lf 10537345173) (lf 126450683117579) (lf 10537345173) (lf 10537345173)) (node (lf 62126769446929) (lf 1035927976699150390) (lf 62126769446929) (lf 62126769446929)) (node (lf 6376054863) (lf 936849887495585812) (lf 6376054863) (lf 6376054863)) (lf 3440941)) (node (node (lf 8043492070650799079562) (lf 1053925882802536472) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653869361651925158) (lf 1117024657037197384) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 61030076604459) (lf 101165405241370) (lf 61030076604459) (lf 61030076604459)) (lf 3441003))) (node (node (node (lf 2483134469) (lf 1080949679992307723) (lf 2483134469) (lf 2483134469)) (node (lf 29140078338083) (lf 9150666010240467468316) (lf 29140078338083) (lf 29140078338083)) (node (lf 98530627489893313900199942) (lf 747672310840082440) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023543) (lf 1071984266072408106) (lf 2023543) (lf 2023543))) (node (node (lf 1140957193) (lf 105559827677191) (lf 1140957193) (lf 1140957193)) (node (lf 129204361715875) (lf 8486367063997741006900) (lf 129204361715875) (lf 129204361715875)) (node (lf 1712273) (lf 8781343810401557757964) (lf 1712273) (lf 1712273)) (node (lf 3260685) (lf 127558247759960) (lf 3260685) (lf 3260685))) (node (node (lf 100615985504407) (lf 1117024657037197319) (lf 100615985504407) (lf 100615985504407)) (node (lf 132504104607889) (lf 9150639002936354357302) (lf 132504104607889) (lf 132504104607889)) (node (lf 6913040483) (lf 720658409657204758) (lf 6913040483) (lf 6913040483)) (lf 3408193)) (node (node (lf 720662262378037388) (lf 8855473066865280729112) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115288703129) (lf 1080983764853358682) (lf 106115288703129) (lf 106115288703129)) (node (lf 1941739) (lf 792721501253402656) (lf 1941739) (lf 1941739)) (lf 3252619))) (node (node (node (lf 9740205138888510980100) (lf 1053936880133685292) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368103) (lf 9150404810258172526636) (lf 1368103) (lf 1368103)) (node (lf 12175328513094792527882) (lf 127555697967112) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 206716307161176) (lf 104465953390654) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 11879587985) (lf 9060515912) (lf 11879587985) (lf 11879587985)) (node (lf 97318390243469) (lf 1116991671688151092) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 1044931879968833548) (lf 52232641372183) (lf 52232641372183)) (lf 3227927)) (node (node (lf 48930482233353) (lf 8043555118842196099096) (lf 48930482233353) (lf 48930482233353)) (node (lf 29140480991253) (lf 8634058116775067467840) (lf 29140480991253) (lf 29140480991253)) (node (lf 61029808136231) (lf 101165136805910) (lf 61029808136231) (lf 61029808136231)) (lf 3178833)) (node (node (lf 10805829787) (lf 7084360458003596869660) (lf 10805829787) (lf 10805829787)) (node (lf 104465551409306) (lf 5460866824533992112136) (lf 104465551409306) (lf 104465551409306)) (node (lf 7449960527) (lf 747687704002871332) (lf 7449960527) (lf 7449960527)) (lf 3506559))) (node (node (node (lf 9887652990688889487364) (lf 1035926877187244039) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 15637733541) (lf 1035922479141011500) (lf 15637733541) (lf 15637733541)) (node (lf 1941645) (lf 8191291192222633558024) (lf 1941645) (lf 1941645)) (node (lf 210014640521278) (lf 130854232637528) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10403111059) (lf 126450683002887) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 864791188845625398) (lf 7449600047) (lf 7449600047)) (node (lf 6107521051) (lf 1071984264059142156) (lf 6107521051) (lf 6107521051)) (lf 3277089)) (node (node (lf 828746454143238280) (lf 819738699897421848) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11437260579116744491030) (lf 131948912230472) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135805726941383) (lf 127553415872534) (lf 135805726941383) (lf 135805726941383)) (lf 3178845)) (node (node (lf 35736342700049) (lf 864776896133988380) (lf 35736342700049) (lf 35736342700049)) (node (lf 35738356162593) (lf 8781316786604770230280) (lf 35738356162593) (lf 35738356162593)) (node (lf 1974385) (lf 1071984265669754916) (lf 1974385) (lf 1974385)) (lf 819738704125280280)))) (node (node (node (node (lf 548899) (lf 810733704162213916) (lf 548899) (lf 548899)) (node (lf 2885984291) (lf 8634058096983858167836) (lf 2885984291) (lf 2885984291)) (node (lf 5570617411) (lf 7305631303900850290696) (lf 5570617411) (lf 5570617411)) (node (lf 974899) (lf 936839987864404006) (lf 974899) (lf 974899))) (node (node (lf 1695889) (lf 100062269456395) (lf 1695889) (lf 1695889)) (node (lf 1044936279761125512) (lf 819754093060210740) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 14966972615) (lf 666609716570521612) (lf 14966972615) (lf 14966972615)) (node (lf 3514795) (lf 127556637098054) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 131950455947364) (lf 1237015) (lf 1237015)) (node (lf 11879702701) (lf 981884781036519478) (lf 11879702701) (lf 11879702701)) (node (lf 14967070879) (lf 891794095985967124) (lf 14967070879) (lf 14967070879)) (lf 3211569)) (node (node (lf 2214830107) (lf 1053925882802651160) (lf 2214830107) (lf 2214830107)) (node (lf 9076653868811560468630) (lf 1117012562409111638) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1630361895557480490) (lf 1044943975536443418) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3309935))) (node (node (node (lf 188423) (lf 810742500255236140) (lf 188423) (lf 188423)) (node (lf 55528894341157) (lf 810742497637990444) (lf 55528894341157) (lf 55528894341157)) (node (lf 13826056326) (lf 7010555456314998652936) (lf 13826056326) (lf 13826056326)) (node (lf 8121147447) (lf 7674737344151785357360) (lf 8121147447) (lf 8121147447))) (node (node (lf 2214731785) (lf 1053947873035026439) (lf 2214731785) (lf 2214731785)) (node (lf 1417261) (lf 98961818452020) (lf 1417261) (lf 1417261)) (node (lf 5839151171) (lf 6272631652368769122316) (lf 5839151171) (lf 5839151171)) (lf 3211535)) (node (node (lf 819742003801809030) (lf 6715317487938654404632) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 3557187619) (lf 105559827742784) (lf 3557187619) (lf 3557187619)) (node (lf 7181492323) (lf 1044925283570057238) (lf 7181492323) (lf 7181492323)) (lf 3547567)) (node (node (lf 87971467526284) (lf 6641602571436743295004) (lf 87971467526284) (lf 87971467526284)) (node (lf 12953526425) (lf 9150639022727563657306) (lf 12953526425) (lf 12953526425)) (node (lf 1941677) (lf 101165807894560) (lf 1941677) (lf 1941677)) (lf 3449251))) (node (node (node (lf 1138699) (lf 1116987274916986924) (lf 1138699) (lf 1138699)) (node (lf 10846928735012479320070) (lf 864785693166534700) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15772278987) (lf 855758701897170952) (lf 15772278987) (lf 15772278987)) (node (lf 136905775456441) (lf 999907981276201030) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1204243) (lf 126450682888203) (lf 1204243) (lf 1204243)) (node (lf 1062944631225090188) (lf 8855419039062914973748) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215052822) (lf 127555697999884) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3408153)) (node (node (lf 10330573015638421438472) (lf 8855211858086892765208) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 169328347742228) (lf 1053947873035321408) (lf 169328347742228) (lf 169328347742228)) (node (lf 13208400238163494748198) (lf 7305766419586253045782) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3342675)) (node (node (lf 10671579287) (lf 810733701544968220) (lf 10671579287) (lf 10671579287)) (node (lf 4362592311) (lf 7674476113383164837896) (lf 4362592311) (lf 4362592311)) (node (lf 110620845065368920025317422) (lf 7305703376888051138596) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 105562176487435))) (node (node (node (lf 11611021453) (lf 1053941277911760948) (lf 11611021453) (lf 11611021453)) (node (lf 12416508041) (lf 981879283478380588) (lf 12416508041) (lf 12416508041)) (node (lf 5436465223) (lf 127552476348424) (lf 5436465223) (lf 5436465223)) (node (lf 17249018049) (lf 7674737351848366751806) (lf 17249018049) (lf 17249018049))) (node (node (lf 14161240211) (lf 131950455947350) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 8633941017687197483062) (lf 16040468655) (lf 16040468655)) (node (lf 122610245001371) (lf 7305586274501646270484) (lf 122610245001371) (lf 122610245001371)) (lf 3162407)) (node (node (lf 10404098780955983101962) (lf 8633895965198249279512) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11437512784544503480342) (lf 1053962166686400584) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 9076870068535266394310) (lf 720660608680460314) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3342687)) (node (node (lf 10625612834976808763408) (lf 8633941003393546321948) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 175926222913568) (lf 828744803935240200) (lf 175926222913568) (lf 175926222913568)) (node (lf 202317723467824) (lf 8191147093527231856678) (lf 202317723467824) (lf 202317723467824)) (lf 83567715745799)))) (node (node (node (node (lf 1204363) (lf 85766739034123) (lf 1204363) (lf 1204363)) (node (lf 12013838499) (lf 1053928081826021404) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 6272631650169745866760) (lf 1630279) (lf 1630279)) (node (lf 1666396739890462770) (lf 1071984265803972646) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1302663) (lf 1080963973643681803) (lf 1302663) (lf 1302663)) (node (lf 90068884478223274941366282) (lf 8486322028001467220020) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843434569) (lf 7305586270103599759372) (lf 62127843434569) (lf 62127843434569)) (node (lf 3211529) (lf 1071984267951456326) (lf 3211529) (lf 3211529))) (node (node (lf 47830836387863) (lf 1053968763756265483) (lf 47830836387863) (lf 47830836387863)) (node (lf 132504104607919) (lf 9150566945342316298294) (lf 132504104607919) (lf 132504104607919)) (node (lf 17248805025) (lf 1044949472692011028) (lf 17248805025) (lf 17248805025)) (lf 3424565)) (node (node (lf 2214830101) (lf 8634058094784834912280) (lf 2214830101) (lf 2214830101)) (node (lf 136901614297269) (lf 136347495727190) (lf 136901614297269) (lf 136901614297269)) (node (lf 131407411765419) (lf 738678305724858400) (lf 131407411765419) (lf 131407411765419)) (lf 3457393))) (node (node (node (lf 1237127) (lf 94562832187399) (lf 1237127) (lf 1237127)) (node (lf 10773348927599370608674) (lf 7084369473998944649260) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 48933703852103) (lf 8191147077034557440008) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798679) (lf 909823887658270768) (lf 7986798679) (lf 7986798679))) (node (node (lf 5436088337) (lf 1080969471201902603) (lf 5436088337) (lf 5436088337)) (node (lf 26941055082509) (lf 1053941275965325364) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728659) (lf 747674509863337996) (lf 1728659) (lf 1728659)) (lf 3326223)) (node (node (lf 13745439023113) (lf 8486204919017992585240) (lf 13745439023113) (lf 13745439023113)) (node (lf 12148170915) (lf 1116998268757803072) (lf 12148170915) (lf 12148170915)) (node (lf 15772442787) (lf 1044926383081701398) (lf 15772442787) (lf 15772442787)) (lf 3227975)) (node (node (lf 4228128799) (lf 774704903586414620) (lf 4228128799) (lf 4228128799)) (node (lf 9150449853405433594008) (lf 1117019159478976612) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 62129856929871) (lf 7674737335355692335136) (lf 62129856929871) (lf 62129856929871)) (lf 3187075))) (node (node (node (lf 614411) (lf 98960878764043) (lf 614411) (lf 614411)) (node (lf 11745419427) (lf 94563771940908) (lf 11745419427) (lf 11745419427)) (node (lf 1712331) (lf 7674737322161552801800) (lf 1712331) (lf 1712331)) (node (lf 140754200477880) (lf 111063023157322) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1812127763) (lf 131950455947336) (lf 1812127763) (lf 1812127763)) (node (lf 3288719399) (lf 1080962874132430900) (lf 3288719399) (lf 3288719399)) (node (lf 66526426882073) (lf 891789697939456012) (lf 66526426882073) (lf 66526426882073)) (lf 3244315)) (node (node (lf 88520954929289) (lf 810731500642664472) (lf 88520954929289) (lf 88520954929289)) (node (lf 101167217918116) (lf 8855473088855513284672) (lf 101167217918116) (lf 101167217918116)) (node (lf 135805726957799) (lf 7674737329858134196246) (lf 135805726957799) (lf 135805726957799)) (lf 3490135)) (node (node (lf 14966579351) (lf 9150395794262824747036) (lf 14966579351) (lf 14966579351)) (node (lf 4228309023) (lf 5903624711100845686792) (lf 4228309023) (lf 4228309023)) (node (lf 131407411994831) (lf 127555698196516) (lf 131407411994831) (lf 131407411994831)) (lf 131950455947275))) (node (node (node (lf 647185) (lf 1080962874132037643) (lf 647185) (lf 647185)) (node (lf 11879620745) (lf 9150566939844758159404) (lf 11879620745) (lf 11879620745)) (node (lf 6375989323) (lf 5534689831825006821388) (lf 6375989323) (lf 6375989323)) (node (lf 3162371) (lf 936853182003937342) (lf 3162371) (lf 3162371))) (node (node (lf 29139004465171) (lf 119856096378970) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819226791) (lf 981884780365283382) (lf 12819226791) (lf 12819226791)) (node (lf 120410617757850) (lf 828750302298767380) (lf 120410617757850) (lf 120410617757850)) (lf 3309863)) (node (node (lf 10671595675) (lf 8043645190834743672856) (lf 10671595675) (lf 10671595675)) (node (lf 101717107859607) (lf 128649974808648) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076870068535266164902) (lf 7305658335394219212826) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424613)) (node (node (lf 12953329823) (lf 1035913683047874588) (lf 12953329823) (lf 12953329823)) (node (lf 106115691323553) (lf 7674521149379438624776) (lf 106115691323553) (lf 106115691323553)) (node (lf 132507191877809) (lf 936849888703545382) (lf 132507191877809) (lf 132507191877809)) (lf 981868290979348504))))) (node (node (node (node (node (lf 286725) (lf 1080947482513244184) (lf 286725) (lf 286725)) (node (lf 12953329821) (lf 85768618557468) (lf 12953329821) (lf 12953329821)) (node (lf 141300197630113) (lf 5903651732698609958920) (lf 141300197630113) (lf 141300197630113)) (node (lf 9445818464107210014928) (lf 7305766428382346068006) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 647199) (lf 100064618414134) (lf 647199) (lf 647199)) (node (lf 12416589961) (lf 8634112148975479734316) (lf 12416589961) (lf 12416589961)) (node (lf 14027448523) (lf 6272559594774731063308) (lf 14027448523) (lf 14027448523)) (node (lf 3293443) (lf 8191264204709729747014) (lf 3293443) (lf 3293443))) (node (node (lf 10537312403) (lf 1117012562409111563) (lf 10537312403) (lf 10537312403)) (node (lf 62126769446959) (lf 1116992771199664182) (lf 62126769446959) (lf 62126769446959)) (node (lf 6376087639) (lf 7453250299084138692628) (lf 6376087639) (lf 6376087639)) (lf 3309867)) (node (node (lf 10671579283) (lf 9150449835259330035736) (lf 10671579283) (lf 10671579283)) (node (lf 135802505322647) (lf 1117019159478976584) (lf 135802505322647) (lf 135802505322647)) (node (lf 16712081641) (lf 792718202718519322) (lf 16712081641) (lf 16712081641)) (lf 3457383))) (node (node (node (lf 1409359877) (lf 1035913683047514123) (lf 1409359877) (lf 1409359877)) (node (lf 15235113123) (lf 9150620974244193681436) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 828753600028393480) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859763) (lf 7453376411968333201450) (lf 1859763) (lf 1859763))) (node (node (lf 1695919) (lf 105558888153099) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 864790090273521716) (lf 129204227498147) (lf 129204227498147)) (node (lf 12396716465226540187664) (lf 7305604284502109274124) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 3178765) (lf 127557308186704) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546408279848181766) (lf 1117021359509012586) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 132503030833297) (lf 8634112154473037873206) (lf 132503030833297) (lf 132503030833297)) (node (lf 140752388227232) (lf 693636811892932630) (lf 140752388227232) (lf 140752388227232)) (lf 3522871)) (node (node (lf 88521223397517) (lf 1080947480969642008) (lf 88521223397517) (lf 88521223397517)) (node (lf 16711622839) (lf 1117024657037197398) (lf 16711622839) (lf 16711622839)) (node (lf 1062978719843958954) (lf 7305676353091263610912) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3424627))) (node (node (node (lf 40133852274697) (lf 94564711235595) (lf 40133852274697) (lf 40133852274697)) (node (lf 12148056227) (lf 8486322023603420708908) (lf 12148056227) (lf 12148056227)) (node (lf 1663051) (lf 936849886690279432) (lf 1663051) (lf 1663051)) (node (lf 16577781943) (lf 1071984266475061296) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715081) (lf 5771952139) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292645) (lf 1035926877187522612) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232775720983) (lf 828759097855049740) (lf 52232775720983) (lf 52232775720983)) (lf 3277077)) (node (node (lf 18143619751945) (lf 6715389545532692463640) (lf 18143619751945) (lf 18143619751945)) (node (lf 1466531) (lf 1116998268757917760) (lf 1466531) (lf 1466531)) (node (lf 23891583012) (lf 855785094336987158) (lf 23891583012) (lf 23891583012)) (lf 3195211)) (node (node (lf 4228112407) (lf 8855211860285916020764) (lf 4228112407) (lf 4228112407)) (node (lf 12752142490) (lf 9150639029324633423974) (lf 12752142490) (lf 12752142490)) (node (lf 7584211023) (lf 127554086961184) (lf 7584211023) (lf 7584211023)) (lf 3408255))) (node (node (node (lf 1155085) (lf 98962757812231) (lf 1155085) (lf 1155085)) (node (lf 127005875298467) (lf 1080958476085690412) (lf 127005875298467) (lf 127005875298467)) (node (lf 1941713) (lf 909801897425715208) (lf 1941713) (lf 1941713)) (node (lf 7449862207) (lf 1071971072872398928) (lf 7449862207) (lf 7449862207))) (node (node (lf 10403094675) (lf 136348770959432) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 8855491096656953032756) (lf 7449468971) (lf 7449468971)) (node (lf 6376087627) (lf 999876089399148556) (lf 6376087627) (lf 6376087627)) (lf 3178785)) (node (node (lf 6789122479188201341064) (lf 8633886957998994522136) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 30239992635415) (lf 6711590984) (lf 30239992635415) (lf 30239992635415)) (node (lf 131407143526599) (lf 909809594007109654) (lf 131407143526599) (lf 131407143526599)) (lf 3440987)) (node (node (lf 18143888220177) (lf 8633895967397272535068) (lf 18143888220177) (lf 18143888220177)) (node (lf 12819292319) (lf 7674512142180183867400) (lf 12819292319) (lf 12819292319)) (node (lf 1080995317913600174) (lf 936838888352776228) (lf 1080995317913600174) (lf 1080995317913600174)) (lf 810731499300257799)))) (node (node (node (node (lf 548875) (lf 1116976279800709144) (lf 548875) (lf 548875)) (node (lf 7084274890716363292816) (lf 1116978477548617756) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1153027620231053472) (lf 693629115311538184) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 9445818464106941382832) (lf 8191246172719034187814) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1187975) (lf 100061329932299) (lf 1187975) (lf 1187975)) (node (lf 828759099600830600) (lf 9150638997438796218412) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 13893198023) (lf 7305577262904345001996) (lf 13893198023) (lf 13893198023)) (node (lf 3416479) (lf 1044949476047454278) (lf 3416479) (lf 3416479))) (node (node (lf 12147957909) (lf 128651921014884) (lf 12147957909) (lf 12147957909)) (node (lf 11215908654132681342992) (lf 1053942375477067830) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376054815) (lf 101165002588180) (lf 6376054815) (lf 6376054815)) (lf 3457325)) (node (node (lf 1286173) (lf 1080947480969412632) (lf 1286173) (lf 1286173)) (node (lf 9076653869361651925142) (lf 119853479051350) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1630363545429098570) (lf 7453376403172240179226) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3457387))) (node (node (node (lf 2483200005) (lf 1116978477548142599) (lf 2483200005) (lf 2483200005)) (node (lf 55528357404707) (lf 6715425585324827770924) (lf 55528357404707) (lf 55528357404707)) (node (lf 98531217785703672605851654) (lf 7305676339897124077576) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 991351) (lf 936849889374634032) (lf 991351) (lf 991351))) (node (node (lf 2214731789) (lf 105559827677195) (lf 2214731789) (lf 2214731789)) (node (lf 15772016811) (lf 8633941016587685855284) (lf 15772016811) (lf 15772016811)) (node (lf 16174948497) (lf 828750301761896460) (lf 16174948497) (lf 16174948497)) (node (lf 3293453) (lf 130857453863000) (lf 3293453) (lf 3293453))) (node (node (lf 6715326495144419672198) (lf 1117024658043895920) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8855301943827497320592) (lf 9150666024534118629430) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 7181475939) (lf 1044923084546768918) (lf 7181475939) (lf 7181475939)) (lf 3440961)) (node (node (lf 87971467575444) (lf 8855491081263790243864) (lf 87971467575444) (lf 87971467575444)) (node (lf 136902151184565) (lf 1117012562409193562) (lf 136902151184565) (lf 136902151184565)) (node (lf 15906726061) (lf 1044931881311010848) (lf 15906726061) (lf 15906726061)) (lf 3375481))) (node (node (node (lf 9740205143287027277830) (lf 1080958476085461003) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 30239724199971) (lf 864785691287486508) (lf 30239724199971) (lf 30239724199971)) (node (lf 12175328519692063694858) (lf 1071957875511640072) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 25233924214) (lf 909835988728627270) (lf 25233924214) (lf 25233924214))) (node (node (lf 14027071633) (lf 6711476235) (lf 14027071633) (lf 14027071633)) (node (lf 792728653582860428) (lf 981883681524891700) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151174) (lf 891813890684928012) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3277079)) (node (node (lf 10330573015638421454868) (lf 774702705502683160) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 169328347856932) (lf 8855419045659984740416) (lf 169328347856932) (lf 169328347856932)) (node (lf 65427854647335) (lf 999900282413105174) (lf 65427854647335) (lf 65427854647335)) (lf 3211601)) (node (node (lf 10805829783) (lf 810733699665920028) (lf 10805829783) (lf 10805829783)) (node (lf 1564735) (lf 5682227753418909384712) (lf 1564735) (lf 1564735)) (node (lf 7449960495) (lf 7305676355290286866468) (lf 7449960495) (lf 7449960495)) (lf 3539327))) (node (node (node (lf 9887652997286160605194) (lf 1035926877187244043) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 12416589991) (lf 1053936877918928940) (lf 12416589991) (lf 12416589991)) (node (lf 129756332376204) (lf 1044949471886704648) (lf 129756332376204) (lf 129756332376204)) (node (lf 210014103650366) (lf 127558248497246) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 12013723795) (lf 126450683002891) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 864791189785149494) (lf 11879702699) (lf 11879702699)) (node (lf 52232909840411) (lf 5903633724897170210836) (lf 52232909840411) (lf 52232909840411)) (lf 3178789)) (node (node (lf 828750302635278472) (lf 819738700836945944) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 11437512784544503578662) (lf 136347495612488) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 135805726941351) (lf 1071984264730230806) (lf 135805726941351) (lf 135805726941351)) (lf 3195229)) (node (node (lf 87045020344130017658339344) (lf 8043645193033766928412) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 175926223028272) (lf 5682272789415183171592) (lf 175926223028272) (lf 175926223028272)) (node (lf 62129856716849) (lf 828755801064947750) (lf 62129856716849) (lf 62129856716849)) (lf 819738698689216523)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819740903416971292) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2886000675) (lf 8855419025868775440412) (lf 2886000675) (lf 2886000675)) (node (lf 6644359235) (lf 7674566185375712411656) (lf 6644359235) (lf 6644359235)) (node (lf 811091) (lf 999890383050309670) (lf 811091) (lf 811091))) (node (node (lf 1302667) (lf 100064887078966) (lf 1302667) (lf 1302667)) (node (lf 1044936280432230536) (lf 819754093999734836) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 16040714439) (lf 8191020978444014092300) (lf 16040714439) (lf 16040714439)) (node (lf 3547567) (lf 1071965570348023878) (lf 3547567) (lf 3547567))) (node (node (lf 30238247673875) (lf 131948912345099) (lf 30238247673875) (lf 30238247673875)) (node (lf 106114751783085) (lf 8486484158687564480566) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610177917086) (lf 8191246162823429537812) (lf 122610177917086) (lf 122610177917086)) (lf 3309873)) (node (node (lf 15944730714125) (lf 1080947480969527320) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115288719541) (lf 126450683117654) (lf 106115288719541) (lf 106115288719541)) (node (lf 131407546245347) (lf 127553684307994) (lf 131407546245347) (lf 131407546245347)) (lf 3375473))) (node (node (node (lf 319495) (lf 819749693805658123) (lf 319495) (lf 319495)) (node (lf 55528357404677) (lf 8486313016404165951532) (lf 55528357404677) (lf 55528357404677)) (node (lf 126457663250566) (lf 7305703361494888349704) (lf 126457663250566) (lf 126457663250566)) (node (lf 974951) (lf 891809489148756016) (lf 974951) (lf 974951))) (node (node (lf 3288473609) (lf 1053947873035026443) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131685) (lf 981883680853655604) (lf 26941055131685) (lf 26941055131685)) (node (lf 5839151123) (lf 1044925282898968588) (lf 5839151123) (lf 5839151123)) (lf 3244303)) (node (node (lf 819742003734659206) (lf 702645110525100056) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3557187603) (lf 1035933474257174592) (lf 3557187603) (lf 3557187603)) (node (lf 7181459523) (lf 828753600967917590) (lf 7181459523) (lf 7181459523)) (lf 3457347)) (node (node (lf 1302559) (lf 6715389547731715719196) (lf 1302559) (lf 1302559)) (node (lf 16711688377) (lf 9150666044325327929434) (lf 16711688377) (lf 16711688377)) (node (lf 1957999) (lf 127555698163744) (lf 1957999) (lf 1957999)) (lf 3473785))) (node (node (node (lf 106507) (lf 819754091852234763) (lf 106507) (lf 106507)) (node (lf 10847144907794593103878) (lf 8486367059599694495788) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15772377291) (lf 1044939576281907208) (lf 15772377291) (lf 15772377291)) (node (lf 141303956185273) (lf 127556637884486) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1543675923) (lf 128651921014856) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693858444) (lf 9150566944242804670516) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511432038389123694614) (lf 7305766414088694906892) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3490073)) (node (node (lf 88520954929301) (lf 9150359763266782461976) (lf 88520954929301) (lf 88520954929301)) (node (lf 101716973740181) (lf 1080969471202197568) (lf 101716973740181) (lf 101716973740181)) (node (lf 13208400242012120989734) (lf 855766398478565398) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3359063)) (node (node (lf 12819095707) (lf 8486313007608072929308) (lf 12819095707) (lf 12819095707)) (node (lf 4362592303) (lf 630578720528236552) (lf 4362592303) (lf 4362592303)) (node (lf 132507192090855) (lf 1044931881579446308) (lf 132507192090855) (lf 132507192090855)) (lf 9060286475))) (node (node (node (lf 11611119757) (lf 1053941275965161483) (lf 11611119757) (lf 11611119757)) (node (lf 15637880999) (lf 8486484153190006341676) (lf 15637880999) (lf 15637880999)) (node (lf 6376005711) (lf 1071931485487562760) (lf 6376005711) (lf 6376005711)) (node (lf 2105585) (lf 891817185730150462) (lf 2105585) (lf 2105585))) (node (node (lf 7748434236364146507923) (lf 136348502523990) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 8855301946572114755638) (lf 11745452199) (lf 11745452199)) (node (lf 122060489244874) (lf 675621313871790100) (lf 122060489244874) (lf 122060489244874)) (lf 3211559)) (node (node (lf 85232590831888008332066826) (lf 8855256894083166552088) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015777091751) (lf 1080983764853276744) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076870068535266394278) (lf 7305649328194964455450) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3514795)) (node (node (lf 10625612834976674545680) (lf 8855301932278463594524) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 106115691389105) (lf 7010438362724686807048) (lf 106115691389105) (lf 106115691389105)) (node (lf 132507192107241) (lf 855785095410728998) (lf 132507192107241) (lf 132507192107241)) (lf 83571943997464)))) (node (node (node (node (lf 1335435) (lf 85770967367708) (lf 1335435) (lf 1335435)) (node (lf 15235063971) (lf 1080949679992897564) (lf 15235063971) (lf 15235063971)) (node (lf 47833655337027) (lf 7305649318299359805448) (lf 47833655337027) (lf 47833655337027)) (node (lf 2023651) (lf 7305703380186586021930) (lf 2023651) (lf 2023651))) (node (node (lf 1433735) (lf 105557948628999) (lf 1433735) (lf 1433735)) (node (lf 10994736874783047434250) (lf 8633895980591412068404) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62127843385361) (lf 675616915825278988) (lf 62127843385361) (lf 62127843385361)) (node (lf 3227913) (lf 936859779073704010) (lf 3227913) (lf 3227913))) (node (node (lf 47832447000599) (lf 1080990361923141643) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953460909) (lf 1035927976699265078) (lf 12953460909) (lf 12953460909)) (node (lf 17248690337) (lf 999880487445659668) (lf 17248690337) (lf 17248690337)) (lf 3473717)) (node (node (lf 2214830093) (lf 8855419023669752184856) (lf 2214830093) (lf 2214830093)) (node (lf 12953526455) (lf 1053968763756265558) (lf 12953526455) (lf 12953526455)) (node (lf 129207851638955) (lf 1044925284241145888) (lf 129207851638955) (lf 129207851638955)) (lf 3482023))) (node (node (node (lf 1368199) (lf 94567060275244) (lf 1368199) (lf 1368199)) (node (lf 10773348923200854310916) (lf 819749695013699628) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 44535120453641) (lf 1044931879700398088) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798647) (lf 936845485422542896) (lf 7986798647) (lf 7986798647))) (node (node (lf 5436219409) (lf 1116998269764829248) (lf 5436219409) (lf 5436219409)) (node (lf 1351106279510458404) (lf 1080962874132201524) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569875) (lf 1044926382410612748) (lf 14698569875) (lf 14698569875)) (lf 3522835)) (node (node (lf 48929945346069) (lf 8633778871607937433624) (lf 48929945346069) (lf 48929945346069)) (node (lf 12148170899) (lf 105559827857472) (lf 12148170899) (lf 12148170899)) (node (lf 23891583074) (lf 1044928582104989718) (lf 23891583074) (lf 23891583074)) (lf 3260743)) (node (node (lf 6375612447) (lf 8043555121041219354652) (lf 6375612447) (lf 6375612447)) (node (lf 12819259563) (lf 1080992560946430052) (lf 12819259563) (lf 12819259563)) (node (lf 62129856929839) (lf 891800693055733792) (lf 62129856929839) (lf 62129856929839)) (lf 3219847))) (node (node (node (lf 1155211) (lf 98965106901044) (lf 1155211) (lf 1155211)) (node (lf 12282290339) (lf 981879282807144492) (lf 12282290339) (lf 12282290339)) (node (lf 14027415693) (lf 891787498916200456) (lf 14027415693) (lf 14027415693)) (node (lf 136905708339384) (lf 127556906319946) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 3422740499) (lf 131948912115723) (lf 3422740499) (lf 3422740499)) (node (lf 4228259887) (lf 1116991671688265780) (lf 4228259887) (lf 4228259887)) (node (lf 66526426767385) (lf 8191246158425383026700) (lf 66526426767385) (lf 66526426767385)) (lf 3277083)) (node (node (lf 101715631349911) (lf 810731501582188568) (lf 101715631349911) (lf 101715631349911)) (node (lf 101167217918100) (lf 9150620994035402981440) (lf 101167217918100) (lf 101167217918100)) (node (lf 131407277777095) (lf 891795195497594902) (lf 131407277777095) (lf 131407277777095)) (lf 3178841)) (node (node (lf 14966841503) (lf 7084369465202851627036) (lf 14966841503) (lf 14966841503)) (node (lf 12953575607) (lf 6493920521460625080328) (lf 12953575607) (lf 12953575607)) (node (lf 131407411994799) (lf 7305766427282834440228) (lf 131407411994799) (lf 131407411994799)) (lf 136348502523915))) (node (node (node (lf 253963) (lf 1080962875944468532) (lf 253963) (lf 253963)) (node (lf 15637815461) (lf 1035922479141126188) (lf 15637815461) (lf 15637815461)) (node (lf 7449731147) (lf 5682263784414951669772) (lf 7449731147) (lf 7449731147)) (node (lf 3187075) (lf 999903577189843006) (lf 3187075) (lf 3187075))) (node (node (lf 29139004497941) (lf 1035947767908483083) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040452263) (lf 100062269603894) (lf 16040452263) (lf 16040452263)) (node (lf 999919527894007962) (lf 7305631310497920057364) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326247)) (node (node (lf 120407194837147) (lf 864774698050256920) (lf 120407194837147) (lf 120407194837147)) (node (lf 135802102669479) (lf 131948912345160) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076870067985174806694) (lf 747682206444732442) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3457381)) (node (node (lf 106113677893785) (lf 1053928081825792028) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197744817) (lf 675614716802023432) (lf 141300197744817) (lf 141300197744817)) (node (lf 132507057856721) (lf 101166210547750) (lf 132507057856721) (lf 132507057856721)) (lf 83571944226840))))))
set_option maxRecDepth 524288 in
private def p31917 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c3e3cf870ea04b02dc7cf50238756092a810c03d039e0574097501f8b6a0b4280ec0f10985406e16f80bb07da0c3a7c0c0ef07991c06380829e8e073e0438150198cf63b2a80bc5070a123e9a80ac2bd0475404e0e38f608e971ca43a546d98f7a1b627dec05701620af401680688dfb005c7de86fca023035c09d8120a01f01840ec9004a01b039c011500b839e02a2804c12b01ed1ae615e80b11e95095e01b825681171ae4045500781a21224054500581a2400e24580a89ee73dcc0365001863602a2363c7930d8d3ffe1f681ee9ffb016c7d34ffb8e721a6a346c03300ba1a347ef4ff98db61cea7fbc3a5071910ee01f856508753fd602f806508dd3f0e7e181f49eef3ddc0454f4d85c63d323a3c7bf0e8d3fb603182ef01511ace019808b0d661ef434d804d000e3f4a193c32701513de60458f7902451cf602f846e8d6f022c35986b70f7a1eb434d873d1fda10b222dc06508b53fce3a684a09fe300fc17880a89fcf070c02c8fe69fdf17bc2514fed801201327f5c48b0a2d3fa61b48f609fcf03741b48fa69fcb00940364fe38d3e1c127efc4730066104c7ef4fe180663f7e21f842e9fbb3dcc0344f579eae022a35ec6bd01153f6e04586b30f7a1a6c0264fd9806605040914fd78d3e1d427eac6b301153f4e7a782568f4b1f043d2861c9f9f00cc7e74fd1816a013e019804e9f9f00a40244fcd828202d416e8f609f0f0fb41894f6180663e1c3b986fd04aa00440038f609f0f00cc35186d11f0d3dde7bb82589f971b3436e4f65802e022c7b286808e0f1dcc38347438e521d0a7b9cf7301151ad635a808a9ecf022c7b381749dc3022c2538ee10d653f267df83f49f8f3ea40f74fc58d3e1aaa14dc05b05353f0e36686ea8d631d4c39486b0859b1c1c3b986ae80f3017c06282cd00f13f0610585289f7f1ecc39746898d121d4a7dec7730d0d3eee317864e8ecb1f043b247b38f6a1eca35dc6bb01151d763ae87770f993bee09d83508e031c0477d830e9f733ce41a74fb7895618327b8c0c31ee11f0e3e287c31e7d3ed624680a89f6703045444fb18122025c03c4faf807a076c1bc812e9f5b0a740458f650e053eae3de87008df31eb437c4fa98dd61a7e3d6869e9f3f00dc7cf4fa7806a022c7bc81289f4b015c15e806c9f473ce43274fa18e063e041884f9f804e012279dcf3b0c9d1aa63df86a89e933d241884f9d9d861de27acc61d1eb21de27c5c05b006e085c7c5829d0dee3e6e3df87029eef3ddc37c4f99840e10427cbc0371f153e56045806b1ee71acc3de86a69513017c03c46f58b762a22346c7430d13022c34686bc8cff1bd437e867f0d121a6c3a08f729f271adc0454f739ee601327c8c08b085e1adc7c7c7ad0e793e3637e87730e813e2e10b82569f13104c26684329f0f012400281209f0b01a41878f838d523e063df87149eff01947bec48701513dee7bc808a9eeb3dd404546cd8f5a1b327bcc6cd1eef1eb435b4f758d723bcc09047178d121c5a7b9c009085d3dc602f81ab00f11b263de86c89edf00d401480b502823db60248f4781163d1c34d46df8f261b7a7aecf5d0de93dae0e081209ed31ef437a46db8f7e1b6a39cc7bd0e713d9e36d8f658f7e1ad27b1c6e703e13d5e7ab86ba8d9f1b3c3c986fa9ec304840248f5f8d923d763de869a9eb71efc3614f598f8a1e8a774c0651dd13d5e12a8f558d121bf27a9c2070a4d3d463e3878b8f821e2a7a7c6fd01161a2435d4f4d842e09527a5c30f1e93022c3898f478f7a1aca7a2c27f08213d0e1d3865a8f3b1f2c2f986938d261e7234cc62f0d3219aa763c4950a2d1c9e3178ec68d2f1a5c39346998d321f0a7a0c6310c993cfe317866c9e7b194479dc3511e731ec438dc7c10e351a463d986910e5e0fba34cc6990f5e194279bc30307dd3cd631e8427099d3cce19c835e9e6312ec261468f8d1e1c6c1a88f2f81f2130a1d1c6450cea0e8c32e45818ce21602796c62f0ca13cae77680229e5318ec3364f278e561c8e3e287229e4b0434261471d8e3a0fc4348872e9e471f0c3e287189e430ec478e4f1f86660d4278ec33b021e0d7a3d3c11f06e11b5e3d3861c8d2b1a5436b47638f8a1d8a2c0c5810cb13c6e10385289e331a4439283708eaf1f143ab4f17878e0f241a382b2865b1ed438e431d865a0c7405445f78bee199278ac073040a06c2789c20300e606c2788c11f09a13c3e18681ed07e93c3617b82b29e1719cc32c4f098cd217c43e187c50f2d3c1e31d83d506dd087610e821b07953c161e383cb00c6086c17c82b286b30d6407481129e070194247845a9e030eac1ae4eff8ce6198277ec6f51df71ef43894ef9887a318a21ac04108693bde01d80c702c6014a77ac73f1de71e4c3674437886e156e2ad85630c553bc619d835c9ddf026c05080229ddb087410f862a9dd7010424784349dd3124422d4ee7893202a2772c6750cc13b8e321865e9dc31ef43a64edf85ea17a276ec51f0cc93b6e28c86649db319ec3324ed789123b5602084369da700ec06580529da3122421a4ecf8c9e1504766c7b10ef71f043bd4ecb8b6a1992764c6290c4207540eb838e9d8f193c3358ec58f5e3b0e3e287c29d8318cc26e86509d7f188475ec6730752197275dc0f503193ae631a86509d6f12f40114eb5861617d2759c22105ee09a2758c30b057d) (ReplayFast.packedGroup 6 0x428c33248ef80ae016c46ac23505861c34196877706a6226630c85448ecf1d9c46a48058f221c4475847cd8e420d3a3b5c1e10a491d9e79888ff098612c486388ef0ece1dac31c85070eb61f3486d84d10cda188441389210ce6197441389211d7e201408f83a711313afe41389211d7e0ee48608898a1b718e431088271242136c40286731d7e197444c83b911660f543364827904e235426c88ee904f209c3d88f2ca1b3186429f50d786760f2a413c765104e130c863c05900ba12c425d90c711fd13c628384f0a1ab015c02d90aca1a701dc0c281b2a1a319ec29050cf8cee1992866c5050cd1432e19983d506e143263b88708a18b061448ec45709f9209e317864f0f621e2c85186650f16209c47f864b00ba016c33b891f0b26247422b88d50b1223bc26c8ea2904f03e402c805d0a02209c0868111100a21bc86287b10e361d941a8861b218f13c428388eea18b3b0447750c385520f2a2c9c5bb0b2543061ea88b2a17f081c20650bd88ae13da85dc18509f142e633c8664a16f0d4430a8650a16b12ec27b432780ba016c2c9431986320c9a859cfbf07e142c610281f9015142be0888362a15b0c2c16050ab8e220b0a854c2a90b45429e15483c4a14b086c15950a38b5a247448690a180ba016c84d509f8f661e3284ec31f0815426e2978594a13300dc3a08f8f1eaa3e4c0068256a12f017423f87349e27017c06180a898b33c4c054805f036131062178ffb009930d662c8c3505da310284ac1d3019e400a77ac035099a1e8c77a8128a127066c03450918a72168262cc2e105be3162847cffb009540860769020a11b13cc75d508b812a024c80b90898a72179a826c069209a07c27cfc3ed037a3e7a843c3a5026d42160e3836902413e8615b82151f413d5e02c803705d2070c7ab508380ee06c22b6c53d0045159e2b3856d0c5542062718516a0ff12ec27e4f739ee63e5a83ec2f3065d41ee0e8820e9ecf016c1728f66a0f33d7412b5077880e199283ac2131f9e3d7412a507386720d72838c4770e6941be01e81db015140b6171902c9f0b3e14025506d82b6044a835c15f041d41a62d685a6a0171a9c0354605807a402a300c6050c021992833c0ad004a0122832c0dd02e9418e1b283e8a0c30fa482fc341079541761f180a8a0b70bcc0ef9004a0b316c4332505783be3b9a82ac5e90bce414e29c85a68bb31764054505181ca04da827c5491da9413635486e88e6f126480b441b88361cda773c3011dcd412e29c857aa09316ac2d350479fae12827d4cfa903e1411624a84349fa702ec0cd802b1fa5410e7c280489fa70ae47e95041869e1c6c39683ee8bff180c2ff8664a07f13f428b503d85b64094816869a9ec71cd47b1503b8042092a81cc1df1f151b1e0f88fcd0dd51a1608186c70d0940de2d3853d049540b610b902ca06b0fac1f450339dda092a818c69f009940be24b8ed4a05b3eac14f5017860217a2808c5af05a1401e0ed80e5025d3e8616d8fa105393f9e2d686649fcb3dbc3a74fe18d3e013a7ecc69f00913f562d782d29fa701a4166829c9f9b1b14081470180b60adc10a87009f371ccc1f84f8d838a1cd27c5c30107d13e2639187189f0f19c433047c5816200b415e87c49f0b1a74354806a87271be412a438b8716188c1c94f779f1a10ba7b9c6f71edf3e6c14f4ef98396405a380c2db0e011f1602b8f848d73015c35c47c180ae3dca3dfc0371fa51ef601b8f76886f010421b468d88f61a3233fc0390cfd1ed60dd8f6e8f5b11dc25347ab85be3e1a3d4c2e91fcd1e8e23e8f888f3f06ec80847958082401a3c9c1bb1fb11e3e0dd8fcc8f1311d47f0478780ae3f923c2c2e31f151e0e2218ef8809b00cc026404980660122025c033009505d602c817484ab00dc12a406d80ae01b214ec05b053905de02c817682f301640bc442f807210ba034c05700d1113602e844c885b00e42164433807210ca218c0390861096e01b825a84b300dc12c4129806a04a2091c0350245049601a8124824f00d40934121806a0482225c05d0895113e02e844e80d7015c035406f80ae01ba14fc05b053d114602e84508daf1ed436b477d8f6a1e123adc7b50eb51c963da87248eef1ed43be470b8f821c2a371c7c10dc51a0e3d686828de71eb437946c58f5a1b1239ac7bd1fa919f63de867c81c71cd407147338e6a1cca390c7350e411c4639a87108ed71ddc3b5441b8f3e106a3bfc79f0f1d1dd63cf87868e8b1e7c3a247738f3e1dfa35fc7c50d7d1dc63e287888e531f143c144b98e5212e23b7c7290ee91d8639487608ea71ca43a9476d8ee61e523aac7930ee11bb63c986ec8d171efc34546818f7e1a02378c7bf0de118763d5861c8e6f1ea430e46bf8f461872281c76d0a051a2e3b7850289731d5425c441b8e6e106a071c6bf01c5005e34580168d0f1a1c00b46858d0a005a341c683002d1a0634080168cfb19f400b4f9f816a00cc7cf4f4d806e3d327b5c0dd006a3daa21dc48908753c360318f0c9da301047684269807e09a2159c063056504be01e812e826b00f409a4137807a04da029c03b00a504ce01e8132826300f40984ebb80c23aea0c6c061031910e602084388b03190c2c04eb3807e3aca815c14d03e13f1e01e81cf02be04ba7cfcfc700911b0e01380b71f3e1a743df86c3020540a616190278e3e)) (q (ReplayFast.packedGroup 6 0x22941858840987b010401d8c73189631848e3843d18da31e414191fd0cc619ec33b8289114a23d461e846906160b5c42051fd807601046308c73087a31b48f8c4670cc947460c291b09d1f1ec438d8f1e9a2f010401f8e0d23a2382a67acde30886378220bce8f08863a520d6c417008200ec5f281ad0a9f344c2218d14835b00ec020841717ca345c01e8cf50a3634540b481451e6247c4234804119f233fc0d6854f191d347e220843f1a35105e20b84411a3e47ee050809d23f33cc428b51f1813a00640c68beb88d206d22a7c1930fc1105e01d8beb0a9e00ec01e8bd923e22f748fa8be8882b15341758f931f1e10cc0098417082a3e9c1b583670c9a47de35f87aea3eb050c26487faa3e72fa421e8be68a9f00ec5f5854f17ba47c65f4843d0a362f9a2a7c03b007a152e0f08168822f1cfc7c78ef31f26002c09140df85ba00c435a86bb236a1a047aa854f0a96037c07082550d7e045c3d7864d1019112e22587470ded47be1748fe8a3db0a2471f4ea984ae0d94754518fa31e1f1a2bec71b06a915e62be861f0af147ae2208e56a3d335340a08db49ae347a46b88197196147a60cd8191194d479e30d8615099d33de0a08cf6a3cb010401e8d2b027a33fa8f1c62f0cd1478622b85a09ef70da41748f7aa3bf084c8da51dd807631d28edc3e918a944ce209844a980f07048994bdb8e360d3a5e8c52d0a7d2f3e5e78bdd179a064c5ed4bcf979e2f440cb8c06979f066c0c88bcea3b308d42a34fcd9f9a01aa620c015000e31028ebc3250821045e08d81171ec94756020803b18e610fc74951d38c8a0e748dc5041866641028e8c041007e00ec21e84431851473e8ac853ea39b1f3486f4ea9813a010401e8d691d1a0da42a68e7d1f163aa28e5c3cf072936766998c23028236725efcbf3027e2f7a8e4c5ad0bc9471e020803d007631cc60084c918c142262bd90890af94716624814317e933f667e8141028e33c267eccfd027a34a28e1c25b0d9e04a28e0c03f007a19141a08390a37f0f5479491bd87de46ee39987cea37300fc01e8339072146de350873f087e10b4004804aa36b0b743df467f8cfe095a8d9c6250c5208a28d8c341078d46be10991ad85d6095a818c4a120621d428d5c0c100a546a67778ed4a34f025404985ea98630ad415c82b3186146962778178859b0b6c16651a38382037409451a1806a072435d415782ae04c2307c2e304b5182e30586630c1d467e8598652a33b0e7c206519b82620e528ccc4470b1d465e33b84ab0a51465601e803b041605a28c9c03d0262007405451918f62463e3bd853ea31b19141d3865ca31714bc29f439b87363cca8c4c6150c9d461e0e89104a30b0cb43bb9183a1b20d428c0c66308aa11ba8bfc5bb0a5e1f6c2c7517d867e04241b1517b8a5e1de43b8858ea2f316d403b82d2a2ef0f541f8505380ca018c8295175881645ce18185f2a2e337bc6fd858d1c0945be3bb879a8cb7190c33a865aa2db14bc2a087cd8f9a1e028b5c0f906a541e683c804ca2d31d5c268516780ca018427d516588263d928b1c20b02d545861058410a2bf3b0c335514580be01848a2515d8b6e19aa8a8c5b122a1456e2a091598ee61c7a8a5c05f00c60c948a55157866603fc1a85155876a0eac089515380be01840d9514f80be01848a7515180ca017c255846ea29f081c0d847a78c821e9a8a6c06500c241fa2acc5590c55452e2d982d2a293092416a51478c6a451a78ccf190f91451e1b886510d2e1eea7e5c0251f96012a8a2c1ff0361450e02f8061040206c28a0c05f00c206c289fc6750cb944f60cb8cb2a277343c6c6819719a5089611282270c5544e602d82db0d7544de01b82130cf944d623f84130a9a10ca899c0dd1ef144c602e847d0e6944be17481cb1f2544b631b866aa2570334894c1d10151449e2308664a24b03340e980a8a24717045c647c38f861eba890ceaf1c32153474a511f8a8e4476766864e8a8b14bc2a2511ba13e164288cc5f3222f1a4c3db5115a1663ae2889c52d0a6a2c82847d08f0859444664a814518f9443e09e814b1a850dd606780c319250db61b6861506e93e862c68fa0a2170fe40e8910aa21b13bc22542cd85720b32885c09307d10b3603482cd053541960e090649f0700b47c14fcd9f9a1aaa884c02500d5441e7e28068a20b018c17c80a8a20716b42d1510181ae037463f50ff8c52130a87ec6810d3943ee0248fcb8d3a1aa43c34f79806a3de20bac197038205d47e581229fc73f8c14d50f9857243de10b829aa1eb025404985e68e070b6c187870305350a7616d8215056e0a727c1c2bd00da3e0c18850f383aa03b409b50f1892a3b52877c48f1da93dee0dd8f7b024d43b62c890eb879e0a641e250e9865a1cba873c3df21cb0d041e250e380ee06d2870d0e108213b7e24c8ede904f082c41350e1a0b614a286fc52d0a8143762a990db8e521de2863c24906b9430633a8664a14716ec3354ebf85f20fa2490c67120b1247e2d58664921b12642f448ff8cea21261dc865c904f14a4292841120b610323b3c82712421d9c42488ef8b6a22ce33986648fb714fc3bb878c8ecf1f6c3b3486f8ce219923edc0f9104e24843ed8055121a23bc437810900460cf433988ff104e248402b805b05820b0c11583b31e02198445985870616247a47fc7090ee2) (ReplayFast.packedGroup 6 0x38645f2c4cd17c9180e0d684031082010401f803d0c06383469c84c71c222f962ff8be48c0706b420184151082010401e80310c06357c6a080b705ba358c23382831dba34c4695845d005205340df8d5b009244c434d4603835a100c42080411cf238dc23384c70cca38ec3018be49cf310540208e79028a05046df8ea788ce3b7273cc2dd082a02dc0d681c910823d847f4836506d60d9c73c84c70ff60eec1d888f71e76217a73cc0411cee47c46f5c09f013a19ec1f44d1f890200c40e484cd0fb2307605b82dd0e6a3de434d80050091210620a8041035a21046f58e52908301040d6803d007611047534415808200f401d8f97080606b404f8041007a00ec00d8d1f1876317c5ff84810392133473c85ff082a16d42d6846b18da21041598c1d17ad105601d85ff11ea1f6401f8c2d007a2ffc0208c5f0062199476c8edd0cae229460c88f7061a0fb420a86989cf300ec63a8d1f835a100c68f84671e9e199476e86731cf13d3e020803b18c5347e2ff809f008200f401d801b1a3e30dc5fc84c71e9e19942da85ad08d6210463682b3183a2f4a7a7c09f013a010401d86570cf6147c47b88a5182a137c1f68f7b0ff5347e2628be597ca23d260ed02318392f9624d8467050611a416b88410cca195c33d88f7114a3ad488b8fba8a9f01045f28d1f0a9d2f96020803b23e62f92201c1ad008200f401d84031b8a3d3c7cbcc4317ea31242338edd24153d3e6e28041007a00ec6f58e531d4f352426381450ff6119c76e816e9bd7371401e803b0882353426684671dba05bc8f487fa9b8b01049068c3d987a110462ec43f1cc130f672987dd88863942201c4031879180601d87e323ba10f46374403835a1f74201809f011e00f4300828904f60cbc339851f056a3714753844108d2371c6b68deb18ba33a2753c03b18ea39e60d6803d0076131447b8c1b18063eec8fa87b107620e9438d885f1e3e22326e2c0410076318c2348041007a37046f28d6319c2317605a814100523f3c7e2806c8fbb14143ee85248fc711043f14c3d8606010401d82891b8a1e0c73c8c3d18b939e62208c6e9b8b477461e87e3887e3a9a3eec665013e023c20085210c021f562da832e835b1f743f1843f088206b46e28ea7051239820d6c7dd0fc61f540d64e0f842e1efa61cc23518630d548ac85468fab1f548f88441087e00fc01e80311d4e38547308d691c7e14a43328283016e05946f380290b6a11b467282bd1872480a3f1c1ad0fba1f54020803d1c1e105c61884431ca2357414181450a5237840b28665051238d42da846d0fc60af466d4c319a2e010420b803d0062394c6af8e8d01720a0c2948de302ca00a433282891c6e449c2da846d05ba3a1466e8473186138e61718f969c1f1f746e2c7d523e11f7e05b8041007e372c65d8029057a43ea3eac0410faa22ec3ef8c3d0a3238e41448e98987b010420b82891c6a110c71b48bb887e11043f885191d4e47b473047f19cd23ab41448e408fab00fc01e8031016e1f5421f84410fe220347348ea51ad63ab4141851f1bd2371423480290376480c673480d8cf6027c04e803d0a3a14646e18d690f1e0d941b483e91cf91fc670b85191c291f56020803f0fbe1f5470785191a2d1f7e7298e550886146472847d58faa0b7445d80b700821f7c7498de30a320a0c20b47df828a110c3ef81c71fd11f7e339867b013e02740208c3d07d2483c1d2880c8fab0b7445d80b70ce619ec04f809d00821fc43ea91ff028a110c83a836506d20fa461e47d584260b7405b878f0faa1ed43ef8fbb1d8a3ca245dc041007a357c6b084430a3235723f8c2dd016e19cc33b867b010e1fc47a78e7911753d3e33d809f013a01047a791ff028a3fa483a9063187947fe749851d1b7d3d3e020803d1a5614746b04e7985ba02dc33d809f013a010401e83ed187a0fa41b2878f20ea05346af4c3d9cea146473c48bb917622fc7dd862f0b8e3b1433447f18ce619dc33d80410886475423c849d0a3a22ec4978dbf07da1c9a3eec1ad008200f401d8c3d23fe48343ee8c5f1a2e31745fc8c630506307c1098f4f0cf619dc339851d0512305461b8143017a1fc490083ed0faa127445d52018076010404f809d1ef731441d283e89e9f00ec0208283183e00f45fc8c5d006214a40b28665051230dc893846d0b6a02fc16e8c5b17a611cc0168c31857a30e43e047dda41a00ec61e803f007a00c46188bff185a31ac63a84750506308c10987dd0a5205943328289187611b42da80bf05ba2f5c01682bd240230e63f1811d10811f7601f803b185a084c63a803d17fe027c04e80310cf619dc339851d0512306461d81bb017a0b743ea8c5507d20d9412a86f91f261f7c3ee85ef0d311f5616e81bb00620da41f682550faa3d3a618d20d007630f404f809d007e00f421e8c2b17fa31bc2648c310cf619cc28e8289182e30e40a187f11ef622fc1f683a507d2314a7bdc0bb006218bc7dd87af1d8619a4336848307da1f547bd47f18fe220341f6920f8f863eea618c03b013e006c3328289187211b42da85ad108230c45ea520d808200ec6218c49087a311a905cc1302de47d2904c6f10e29481e15e8f48a40b16cc332520385ba084c15e92018f8201b421286ab0df2095a8ffcc3d23fb119c76d51c78c6a3e8c78f4c1d85720af460e4c6d91ea))) (q (q (ReplayFast.packedGroup 6 0xec06f80f9007a059c3e8869b0d921a740ba843f004e00fc0188db31a9637f43cf81bb01ae048c20f8423049f093c340436b83920d9e2668122849f093c39a417582ea037c01e804106d6352409e8367007603e461e8e5302da146c62d8e5486d70d9c0ba80df008200f420d836b221e38dc2218e351c7601042348cc9015a009c351869d00911a8e0568041007a350401f8df3004e1aa4035806d0506065c6ea8d830576363c70f907507820da4719436b86ce037c0ba8027008202dc3da813d01ae1b0c1b584691a2e0b74812869b0d3a1a8c7b48f5b0e2e0a0c67a821304ae152404e808f0206063c54482b5061e0c441f585ed041e0eec2c4436b80820daa361c7b5027a02dc020803f00621b0c20b845d1c223a2416e90250d36146c3ea8e988d871ed409e80b7004e01043ef8d17204a1a6c34e86c90d520a0c3618cdb088633723efc45d027a02dc01380490d361a7436486a905061f7c16e86c30a362102361c04100d601b40cb8fa505721b0c6bb83c11b9d2106020803119be33643eac1c922611ed605b8027008200f46af8443029635740248d630d3a1aa42348c9d00da0af41418d308d87010401e8d311bbe035c842444986160fd220dc41b0802027c04785b10fa9106e14480411dba105a1b5c469082d0d9e02083671b620dac6d58041051237021b5c0df008200f41b38d2b01ae00fc6d180f902ea479481282dd0d363eac36490851b760dac20d8cb11ae20f0487c8da68837037c0ba8367008236c41b5818f007a34ac06b80f923ca00fc6d190250d361b248428dbb0d461c5c16e80b7011e2a2415a830f07d6370401f80411b46479420d82831b35106e04f809d20c641d21b5c041007a34ac06b80f923ca00fc3618da286cf05d4020803d18c20d9c1b581bb1aba110c6af436b82ea037c0a380b5004e21021b3cc6102ea037c0a380b5011e010401f803d031e066c0c883671c16357466d8d9103762a2415a836b00f20b246f08e291f9e084c1718fe286d700f40208d5d007e382c71a8d8f204a3fa434d8e751f560f0487b8e2886cf037c0cd818f02ea051c05a8041011e00fc01e80311ac20d9c6a48d39193a358c5448463056a0a246ad8d411b1e017423990250d361a8c39a871703c60c3a1b3c18f01be05d46b0819b0082023c01f83671bf232ec7088a890512118c2368df31c120174239836b18160f046e58e0705be1ed21b5c28905060b421b3c1bb01be035c0c781751ac2066c0a380b5004e01040188d3b199e33841448cc91b1e40943c78fe90d361a741b5836719ae1b241e087931986016c81e86c50e6a12d42248537083534ee630817501be023c5448d7d00f20b246e280411ce6118c1448e271bca38ac02e8d3a9ce711cc2318e2780820a247444d7d88c6363c0dd8443028e02d40208e271afa11cc7424e2780b6017471383c11fd239ca6c7c04105ba0ba41718e330782387a6bec1bb028e02d401380311ed935860c88147016a010401f803d006235c46be8d891a4636540dd84631b1e0a2402e84731b06409416e8f469a770b8c3da46d98db241925f2c1bb016a2f92630cd3b037600f402081bf1ac205d406f8147007603e476d8c6102d211ac73cc1b50fc134ee0ba80df028e02d40138d3b1fb21baa69dc17501be051c05a81f118c3037c0ba84690336051c07c8467007a010464e803b1db6337c0b48cdd18b7131c3fd4175808200ec06f8c431cf205d462f4177833605da605c08f05962a22362c05b042e1a020bbc0af00d505d601d8041007a2fe409f80f9013a0064798817517a605dc605818d034e30ba0bbc03b008200f45fc813f01f23cc40ba8bd301ae023c0e081230d961b6c0bb8a890b6a1b142318c5b234a199428e8c608d8b00ec020803d17f204fc07c8c1502d206443f041778076010401e8bf9027e035c0e081230d961b6c0ba8bd301f2063c0bb846318b613bc63086c5185f05a43fd46c588da147433241758076010401e8bf901ae1b140ba8c0a8d8b00ac01d8041007a2fe406b803f1852027400c818d031e040c36086c50d921aac842812318a201ec1e080691a7630ba73cc0df0076010401e8bf918be131c63080f923f537ae31084c29a770ae415d8c3704f6307a699d1170be1347e1b4878e97cb0504420cfa900911a2634d80488c071edc329454f8d121292210c21304a910562e08550880717041ea912c835b18cc32840df835a141401f803d0076100c20a8dc50a9e037c30184810c02108461d8c6b17fe30b405f82dd099a1f6414191a118463d54109825506ca0da462a8deb0a41108630186010a0a13142104603808200ec282803d18be2fe463184c708431484291865702ca23dc26f87fa81bf37142828041007a037c21084431aba051426387fb02ca148a210c041082e345c282803d1d1a38dc6af80b908ee0b740e4828319ea00a404e808f008200c429085230cf60594107818f0356337402b82bd1fb9037e6e28505007e00f424087e3088210fc70a8d691c7e0a0c0e484cd016e347c6f387d90272011410991b50a42108432b80de882b100c0d6803d006210544208603088234ec5f28d431ada02dc23382831dba34cc696802908d206fc9018c9e97cb06b420184151082180c2208d3b17ca390c2338d1f1dba05046e34be5835a180c2018be5108134ee01f803d1a76) (ReplayFast.packedGroup 6 0x3aa61ea8a9e9d1f3ee4329471d8e3a3c7a73cc4930bcd39ce3cc85f09c7718dc2e086689c6b190c2ba4e3396c217045ad4e2b8b76172c5c24d918b763642714c57d0f61389e78f90e907e9387e47b816e8f871f0c3284e11884e1542704c31f05ad1f8e3f18b889c0f3b0c6e24df38b761a626f2ce8f1d71377e3908f1e9bab164c2dd8dcf8efe1f2c3354dcb8f663eea6e2c5c1225936ee3e4866890b700c442d4dab8c5e3b3a6d3c0311035368e84f85929b370c8416b4d918b962b8a6c7c2fb0bcd360e05c90309afb02bc8264d7783863d9a406c0b91019105631b84149aeb02e48db42cd81620b326b0c037225d357605a902a9ab7072477a4d4185b63f4a346c0b90d19210602f88408edf16bc3b74d3b805a3e92362c0370d8934e60e291a49a6308042924d2b85e644aa68bc02b212513c625984f08f5b02f43d647ab81761eaa3d1c0390f4533f60ec824e82ef00ac0bb4cf58cf2475a0abc1cf02ad33861ea8f288f0f02b43c3439b86760f12085c10b0735337e0ec908c99b3015c02d882b102231b44124cd7887e333e2a6867e9993061427d4cc3830a13e431483ca99771264658c2fb015132761e0840e98e708d41614c6f830a1f7a636d0a1046a42ac3c84c6786820e32630c3bb0cc121a62d6886910ee42843edc52f0fb5316e310865c98831ddc2a04c3d8c421962617c14123dd303e2fa91170ca5302e05b867e98033d7c0254bfb828e009c7cf4b8386760f1a47bc13520a205c247ac2b7203523a624982fb0b3a179233fcc410cfd183e10b860e880b101489e8d74917733f462447e38b8216ec5c142c787960b1c7824783882e31bc3c18c74882f1f8c20b47b5804a1ed2420c03b01823b9a406c443094d1fc610982e904a91f7e25d84f88fb318ac3eac53b00451f4e2af902e8fa3088478647b5815a441c024479f8cee48122f1c1db07d117862f080a70bc51dbe15482d08e0f170433587c90e4a1df41b786190aa51bce29690df0b824372364c6f10ded1b0e318852d2322193a351d1f70c9d05d62a691ac81bf028404f85b1239100c6018817501be00f43518441007610fc6b48469193e03e436181691a5a066c0a38e788d871a8c220803d087e3a9c6b446a3807a00ec07c8bff087a2ff422e846717f63b6c60084c50d4622cc47b46a3807a00ec5ff809d0032137c79887fb11d205a42778201031a2fba300c6ab0de608fa27ac6f704a9117e348865288373d5412b424f89ea06320cbc1bb01763de20b3c29b0e0e44e2018c0df02ce05d407c803f0062110421f813d032e180470a824f232a0a2471f80b7204a0b7434d8f690506379c83a82131d51093e0ba8031087e11040cb803f1c2a180406f813d02ce106c752824f0a5247b401f8e15027a035c05b902505ba1a6c3648f69050642146f38e7d20ea084c1fc8ea8849f05d421f8441101a22ea0cbc17501be035c018813d007603e401e819702d2106c8fe824e880b066c0c88caa849f1174234824e832f05d401880df027a035c28d845d08d2065c3fd84cd049d065e06f80f9232a146c0f081750062110409e80d702ce1174234824f03921204266836b032e1f6445286d30ede194c28887bb0e660fc41fa83d507ae02dc77c424f82ea037c013844102ce00fc7568e1719ce3a843f880570826409434d9137050637a20cbc4cd049d00c606f8031027e05d426480f9032e1fec100881f1e621404474424f877623da0cbc13f099203e401e803b185d00c60ba803b006211d423d8c6b08ba319a018c4050076037c07c803d032e05a43e88c19007e30b40b3845f06ca0da462a8c75037600fc01d8c2d00620a2461d82dd0176022c376809f013a093a22fc7d1037600ec06b80310d463dd405d845e8d4700fc01d8c2d05ba117e61d828918e9065e202816702ea037c01d81970c0231ac23a86a308be1b0c3cf80d7007600c47ba805700ba2f5c2318c668f3f00ec0cb8c6b01be03e4050809d039247e48ea445f807605d40cb8c6b02ce037c06b840508ea117c01f8c2d013e02741b2836923b51a8e01f803b185a0b7435146c3807602fc351c2891875117e01f803b185a00c420083f91876315416e80bf06d2071c7ba87d107421f4a0cbc40502ea037c06b809d0076006428d8c7303921204266836b0ff61b4c100876f103e1444271818d181e065c2778bd708be319a236c6210c520e52202c0df01f2059c01d813b18323a9c050809d08da10148fc852088db05d401d80df02ce04e409d8c191d4e31ac23a8601007e30b404e808f0062083c0c786a30cc60a242d88c3b05ba02fc765846d18da2f5c08e805700563e52351c175007631ac23a8601007e30b406f80d702ce199414486570a3a19dc61d8c7305ba02fc0e484cd11ea1f6447b85ef1f4e0da4393416781be00ec0b386a3027a04fc62446a382ea00f401d8bf5088235320b3c1671b89093e81a81f482cf059c127817501be03e401e803b0a3631240b68c4b098a1fea0b3c03b007a093c5fa817501be03e40b38c1323ea3122127c24f015a05d42208dc508d2334a127c0df004e01246e2824f02ea110401e8d4d02ea110401d817501be03e401e816d0a3639a420dc4cd0ff5093e34d86c90d3a037c0138175088203e401f803d007600c40b387d1083636d46a68dff08ba1e7c0dd80d71cba11ec209824e8837)) (q (ReplayFast.packedGroup 6 0x2b5c11a92ad0cd60f3c1e28299100a4a9a97acb950c7229f45a8925725ea0f3c91383c7078a042c0be87d102620e641c552f58b764bce18591bca4ff18e431d8b12a1db16ec87684e724fd4b0e2dd86390a0e19a487687c7255a17cc3c592c2a53729e494d822b046a0d8c56952f187aa3e6c7a752ef8a2e4bb62548528a56f14bc11a8333256d4bae04a8516a5d349940c292211e2a006c05484530a263322973c4ad095202a2946c11125190d4e11a83530a894b9619480a8a5c71894921519ba4ae0f141e387d102fa466a95dc63909660f3c1bb837b0cda4b7c3e487190e561d6c1aa92bb07e14b869128022a5bf1d5c76184b30a0e134433691cb822a472a96ec185078d4b6e31c811f19c21d763ae84d0a5b3372c92747c38c5e1f0a301c6030a814b5e16f80bf1e9547561cf867923a94b569129258a2d345a43d74bdb846a2f6a969c777065a4b4644c834ea59f31043e452cd866640a2965c11106be0eac930c11106c63c140be835f24ae091c1cc9260a593091c01152c784563c0236bc3330c761b5a962c70b0e593d462dd927d1ea21642301c7730c054b0e15b92a6a5831f6c953416785b6059a95fc0bf0bde4af61708f48a55746d41b64ecd8c9a3b342a251b7888e426a8afd15f0f2d0e761ce92aa8eab0f542dd91b68a23022c3aa8510a57704ec26852578042495a95cc50719c14ade35f87790a894ad608f84db084e357a588c5bb1b9d29c653890f716214a6611a9298a56743cc099802106924882958c3b70cb54abe33492ad9f3a1512955c11106bd4aa66708f2321d140a611a90289b9f373c953c52f0b214a8e18591be8deb172c37a42c3846a0b0c9518544a54b08d48ec82c325471c443c052a1866645b611a916ca53f0c2c75a929da52a0fba36ac71b0da94a6e5d58a791766151c3bb83f2a0ff061483f52998666473294bd1d90a7e14b454352958d261cc2949c4271d294a460788132a51f0f3c14c839aa51b0e641af528b8b76491a944c7b10f5e1e2c761924ca4c30cec932802324c2027c1f4839aa50f16ec7a7465f874e197a75fc3cb1d7e0f1a942c63716d14a0e18585f29c674a0c31d8ce11c6619a2941cb2b1c762c9a394c7290f2d4a060df920ca1db1e643cb878b1d8619a4337861321d949fe3cc87970f163b0c2c990eb247149f62dd863b0cd149ee2dd92798616491a7a0d245222e3d0293bc33306e149d62dd85f0a4e70c2c348511ba236193a814d029069d1c1e31d8706a4e30ccc31a836ea4df0ddc935523f812e48fa936c0310fed49ae01f87d124d349541e25261a4c24962933c061012e02641f4925ca4cb018400f9220a0270ba41b4813d016e404a931c57b0aea098c2f35261813e0aca92fc1d1035d49761e383c900c6495292dc06100c60f2292cd2550046495e0c0922085830c2c1605255868e0d2401152538c6a18cc577525186160fba927c5bb23c5493629a85cb21da44b2887c647221d46f68de866aa49716ec3d887af0f163b0c2c984e723c5492628391e2a48f44647dd52458b8217c2921c57b0aee490624b8434a47f028c0ef8f16a47b03e479e523b8a0e19a2160c70d0e5e0fbc1fa83cf03c20f140da829900ce0b0291cc5bb0b1e184c33543f386161c343978eb1058a0a6403383c5036a0f3c0f083f28cb7161432d4ee38b0a3b8a3ecc023068e1f6289ed0e707be44f291bc427082948d63178bda9a67193c2e08d32a4672ecc5a68a7917562c64918c30b046a41025edcfbb1d9e1ec430c8bda8f9b08d488f91d90c2a1f32917ca4922ae254a916cb2122ae2692915c5b70c1148a607f81e92099489e58e83d516a14896323853b0c55488e0628a88a43f1894310921ea4430f2c1e382f90565487e133857ea43b189c1e2521b8b62433a85cc5b1217148663be8550a42f3b3432651c9a392151290ac64704ca0e52909c2610a7608a28add15b06a948461a083e50789483605d91dea41703e479852038b9642ac7a8912c8d231a44327520187d20f128ffc5b7060618328fec341079947ee11a91f787aa410288ed11d231544de1819136a3eb172c31b8668a1270994849502b831a40ac1e451f387ce44128f4c42709b247a432851ed8e521eba8f4c7b70eea15428f2c52d0c623b3a8eec3330c7e1afa7adc4ab1eb5476e29a85cb1c213cde1e78f36a3af0b140cf83f4a3ab0cac20551c9a2b20d528dbd1bd1e9d46b61a091a58c8e0e428d0c0a3041d464611a8fb99f723ae288ac671222944f63e88c66a27312ac293513783c20fd2897c3cf078944ae2558606a22b19142c38f42a21f09947fb51078c62193a87dc5b70c1943e61058524a1ef08d4874c333069d437611a8354a15714d42e5858ea13f0d041ef83c6a127191c633508d8062221a1a9d15906a5418e2e58aaca09b0f5438e503d86060b4a81ac49b0a4140c625f818b09f13e6e7cd87cea0570634830502586820f9c1e24fb986663ee2811c9b109b62e2a806c6430afd38a67148650a01304148044fe3814a0fa27eec065201a130a7ecc1e91f493f4e1cf838a9f93039c0894fa980622392450c03111413e961ea91149f3f00c446b4f97879e0dba7cac33306a53dee18183f49ecf3f243284f5b8cee14827a7c63b07aa19aa786c521093617c2351c5350c621a8a77cce3b1b97372c3e44ef5871e3b9e0ea80ed0319) (ReplayFast.packedGroup 6 0x4bf40be93090a2e029c1f48585078a1bd497b42cd8ce622cc93082271072213453888b3107219cc93292fd02fa4c2416685050a2e4a5c0538499092a130c1f486210c4a49ac2bf8cd723b21de47618e32909b22cc41c8673109a29c61a3834908ce3bbc29092f50a2d213629788b3107219cc93292fd02fa4c24166851704024a5c0538499092a130c1f486210c4a0f1493582990afe14fc96087810e4236448b683330b7629c458284db12ed20e625d8461058520d6852839a844f089c160c67b0cca081c15f4227a596089c32582c10c520d1c1a084c3021a0ef412588351bb608d41a088391176495241cc839109a2c4e31a911c906b4b2c16083470c52130c12582270c960d0408683bd1bb620d442d9254906b018c02f88351c4a0aec669490595ea260c08f8b428583486c16046038c8e2c4a160c227120a0b0495186030986188432987b10f5e1dec8c5853f23b229bc94d852d150e2c4e13292de8c07089c832810d254624141608603044d241611382c11ea24b2c32990650f621ebc3dd923326064c1c38d8ec30e66241452483d51625466e87981ae8583089c9659257254641945738aaf14722b4c1858f2d0f6e1ebc3dd87b30d263b0c39985f30b822b841608647155e2b9c0868b13079e466a92bc2272596495c54f8ae7155e28e431a864d06161eec3998ea907dd495e11390659e5a1ec4781c77b2315180e32987af0f763b0c3ab87331e06180c11a8a8d14f229bc5328b130966141c1e78f352336191c5434f03968629643198bda96270fbc79f830b0a0e29ba45dc031107d089e90d82268587061427e422796260d0411392cb25460b0c5478bb515d22f2c5b18ba5046a18e428388bb120939e63bb91d8920b08d41aa834f01f2186462083f291771c7c38c870f1d863ac4875866c85872c4c1a092a324ca089c40282c3021a080426181af036a2144310846902fa01cc92c85230a0a145c7638499014e487c197858904be0e947fb8291079e3c0a161cb1306824a8c113880524ae0b0c73c8905035e06d40be91ab026222ec4c389b321da255a73cc2c316260d049519265044e4b2c48284c3035e06d4310862508d201cc8cd926f10a246ac29183e507824964282832f257608a2482d2cb044e2c4c1a092a3117e03e426088512392241411a84390b122a2c539929314d10b3633192ef26110b0e965822716260b0c1a0925703f204c410292a324ca063c6a68e79034a069c2618d0f19a61884015919b10a20f941e09259065e389410882cd1c6139e61a08365031e0f1c91083cb1b1a0f9410887d120ca0cbc6ff86dd1c620b741c942c383f208141a092a3117e499495984c30c4218948cd8e7924de214402983e524b20cbc97382c3036611bc1e08663261208a428292bb85064aea161c067034e0f2c14c82c3258216ec54852b3868206941e3922107960dec2608224a547061463783c724420f2c78a92f50a26006c8824b13a596089c589529783f2069475f4b13a53e3d4492b929716264a8c97a8517026e029c04a84710952126424883e9065e39347188d4d1b6a39747308e6d05da071c05d803500ba17bc2a752a3a0524a7c7a8880516264a5c291845d1cd2139c72e4f51830a31bc97a8ebe96274a5c94f9265205214bc1de810d09863cc40d781b51f52201495190f300ce11a475b8169261e148c13a91b30a0a0a645898a911ea2293294bd29f205208041de9296a53f3ea4933d26724a94a5e10092b31a9a07e41028ebf030a06944028d0f00a6312409e899913664b0c4ab4227916619cc1138629068e0d24261912708ce3bbc290852925ea069481f42278ce646341134dcd8ce6463215fc4670a51089e33988b325fa4c24282818502fa4b2c28b80a7012a11c42548499092a0fa429483c504020a643e882b30436089c029900d057e335c71987c70ef64a5a66bcae7155e28e494f8a9e857f462c96087810e22364437a85cf046a0afc6f38de31b9a308c05f8cd6a61718dc5d15029965a2d8c1ea930a962740a41998b1325862cba951cab315d628ec5668aa325462b5a986c4470b294b56049809107d124be545823515c9249e8a69254920b499496a48bf95662bac51d90ed15ad21464978905124e22fc8768850a6172a3c5748b2d179648c45b152fd9d7e48fc0fc92fca5770f3c95d8377100a0a4c781c22b0a8a4c343bc92df174d39e61f28e791e06111c1e792bb06ee20142bf930aa5772a3c5da8ae916c62e944d882350a0e4aea98acab3046a296a989c2010a514c46297858e852f014c14b52cb86764b2a96fc63925bd4c3e100828102d14c362dd85451f3a19ba985d20315162e8c9618bc8a4c30cec930530988ce1482983cae7151a46445954f118a0e3c42982c67b040e46761ef919ca6072abc52c919115e93a3e87592a68c073a3c30c860286bb4b241ae530187aa0fba88cc5bb22323cb2788c4b31e214bf697e81b0a5ff16ec36b878d0f92163c273927ca5fb19942358526a5f72d4453e8b1d176e489c91852a38a0e4a8a919cb4d16320f5491951fb861647ea708c5b91c214be62c38658a5ef0a649604e738ef639ca30ec2350c7643dc95483330e42139430e50ed861616ec87685f2a5374a6c5a6529f86160f548df929f0a0a40d297ac17d247d1d7631c875d0cd120165a88a7d172a2edc31c85bb25ea)))) (q (q (q (ReplayFast.packedGroup 6 0x4e162dd8590a38b12648e2538388f23fba9c0c6f70d5234ea9bfc0e701d613e29bec5d721214bbe03182fb25dd4dee1748258999f120c6675379837a02f435e5377873e0994148504b8c36134a680d1bb22ed33e667c8c8e99ff179c82585e899f7325467d81931a0133e667f819319f1445e88b85f48c0300b415e86011a754dd61ad8410a38b0c042f34d43a38a05340a08d4c97e72fcc0a681411a852fce5f9814318754dce0108112a6e3009403440dd81ba048a156c5df055a168a9b7c75309414db60ee84c3097a04c29b5c45d09ed348e271818c97df2fbc69384411a4541b6072906ca6d3104c23d842ea6cf009402543a18cf605c4292816909860e840ee936581e204da9b1c44709ed4d8602d805919451c0e10a82b70e053f0e0dd8fc302414d7e09d8c8aa6bb19ec8f84e499bf20da4724535b8b5e22ca9acc6730a514d5e05e81f080f301e41648228a4b303b492c5355826a02440295353a13210bc9a8c00f269f00543df534d887a12829a5c035006e0dca9a4d1ab051d4d1e2d982d082b7056c9a2c0e502654d0e0ed8134a6830e741cd8fed08154cfe31885cb0cd14cf62d690c0a2eb170486f932d0ef60f3c3cc9174a2df17c48b7853ea1531c9c8549246a677099432393398a7215da96bc47703964b5a99bc3cf049a0e3299ac7750f9542a61e790a8a66717cc0e583db1e954cc61db932f8b0e3b92996cdc51f3a437a90cd2190f9141ce1cb90729e9702fc23b8f4aa60714bc3b9877f26061502930c5bb24c2103c18192469aaf18ec6ab532b8a9a395a605c2dd18153c6631d8f191e513c5e1e480630cca16b42da8f169efb073403080cf1ef93fbe05f8feea65306a40c64fdb80663f6a801c0cb0076077c801532780c60bdc054532588f6104c2164d5d837e3572991c0ed19f9363e2ce8d8ea64337fc1b48e4ca63f02dc02652fd879e4bf298ec539211d4c6e0c28629078d134606b84b709a148f6199923c914b22941ea888c9eef120c1098f76a63319e448f53178062231298ac113098545a68b481aca61f07fc1da816ea61714143e153098be6445e88b864ea60f0f7c7e950fda1fa0132981d2a704560a6416852ff8b6619e41928608a5fb010401f803d0c8e4a4c3138394a373191c8dc50a98606102a847c5af21511bf610986fd0fe11bce31b86f29aeb04ec6ba4f538cf63d4a420c1df108134ee0588d3a9a6319cc6984d17815e345a0abc0e502ad3af63228ebc9eeb00d47ba48278cf6209a08bc035022d3dde2a68f7702e935d60dd92568f271bec3508049000e095a002c1411aea10fc7798793002600148474c0780b2301a97dc5850cb14bde2138e52a5df033c7da50b3a166193a975c0ff1e794b3e17a91249a1f343c624813d1a994b0e030806509f94aee1bd862aa56704ac1c840f78c42188c07b52af80c2018c04b809920c2496a951c64704ca490a94fc6270c3e0e3a94dc25f045147ce31791f28adf15bc31552978a0a1492949c6470af54a36011818124b949fe0868f30a4df018403183caa4d70194011526783be0f1a402c1831009499617782f50b4549861e78726a4b307540984d2d86760d7a67bc1d501da04ba5f4cd2d1a0233dc5f4525781ae048a696d23f17fe051c696523f827604f460c523387220e340ed8130a43f024497551f38c724c2a2f5c3010bd538666e38c751c8635b43c78e1882f705ec0d781cf01ed432e31d90ca9f1313346034d57a1d23e24865417f82fe13e2688cd571a21463e32390630c55447e1c8833f81e218aa19ec33d067e008a831c34320c543b60ee816ea0c70d140114c1d806e307282ed063155d3cd625985071e6940a675b8023020e130a811c50507c13a3e03b846e8f6b31243da8cd29cf32584283895e9aaf355c09e8c549b971c943e44cd781d203ac3154a6f8c5e49fa428cec30cdd201625f84f887c3372c8f1439d87c24172166c5af1db10afe160921b044e0afc166839d0c5e201466b8bdb14dd2016317834107e704441b1822b223d0e7611382bf059a0d041ce8dcd174a2f2c5b18b8b15d2136c4d8810d151e08d473c83f2873b0e74085902317490b36538852f057e0b341a088511b9a29cc4028a910c72141c2dd918f0cd12d9656584d9157d22fe74790a290a340a411382bf059a0d049328b651b9a201442888bf171a2e9c11a84db0a0e26cc0868201098606d40d7846902fa49642a285230ef2145c7638ec3093247d490f8bc896cb2d9415f82cd06823734876880496cb0afc8f98dcd16c947ce15f85bb20520b341a08dcd100a4c545a386390a0e4aba814c2bf06824a327a8c3cf214538ce11a915a859b0d040c282cd1e2a0f2c91083c70952006c8f942cd830a0f2c91082cd05564ba215fd21b057d3896774846e857f089c15f8e2514e229be53284d914dd389611382bf24c229c43178bdb19af2af426c8ac894e318bc88e484d87aa1c9a41ccf030f8d13962728a5d09be252a272c4d909ba252215fd261057e40a429784e514b62a4451d8a4d07aa0ccc31d90a30f8e1c6c3d283510deb12c479744e5a05214bc94f92a3117e08d497d86f50c3a4b3c5b2927d09ca4bfa37acaf921da2cba166d23f03f2148a15fc227116619cc16688390dea299453784db12a6080415f48398c42188c2619297057d1bd633986591176499c45988390ce6) (ReplayFast.packedGroup 6 0x50d23c9cc99234650847b58c7d039e320405a81b707da07d4a108f6b18fa073c64080b503aa31fc02c81dd192e4f9464282e9006e06dc37386ed0e6a1e4c24085492856323a7b5d42127ca32141b482e9193250cc7b58c81016a347c83a9430a86b09fc64154338da23d549f28c8506d232640db91ef0fe202dca18cc8304fe3222a17c1d103b632040a08c7c985f4f9464281b703ba077c0e98c7d185e3232a16c369191930be6178c80a85711f48778c90a85344445e65427816e508a1b3c1b703b6075c0ef8c7d22020d9c64b4f6b839e073463e8f6b18fd383e7078c8ca84b5084a11d0211799508664a9111029a073c640541f84ee3212218c4cd086150768e18bcca837506464453e5a7ca3262a0cc26f1915505e2638c94a7f7076c09b51c384ea322a8d1cc8904b70a246454011838e00d41b491a31f263e9c37c801104b5468e005800d23853bf62f780bf05b20bf417c8c85190e4fac6418e391dfa4fea367c2d905e20bcc6428c8d042e0da412d86cf2345504ea0981f4867f03bc19f541587ee40e2a09c139028204bc63e53db85b64f6aa02c4cd2809501ea038bcca823158464c4ee188ee3b82a07c14d009d40fe0ef859d207d5036645826b19054fa69f48c828027004c00a81230d9e095a89ad13527bb1174648537b8e7e1d047798f550246004412b508780760324054412d837a0b7c39a412b825604b40afc15f191504ae0ae90870256324a843c47508e6323c7aeceeb192104b60b8837d190a2f3409c836500fa11c464a817106f232340958c9308ea110c647804f1daa1a6c2a4937a825704ac0968f5d0196421a7aec12d007a04e41b28c9527ba2f340b8837d190a3d74a05ced1191d4dee7b4937a9ebb01f40448471088211ec2418c911936019405482fb190e085c12a8f5d009d5026645837d19094e760ee8130a0434f7c64c4f5784260b7423a8039017e12642498c97192201747ab8c81037e1cd43a693fd27393d5e02e847500724ff47ab87411f1e3d547c98255039207141b28c7d204231fa7abcf571931501e9fe8c89017e00a4026869b0e723fbc64d84990926325c64893f72649501609b8c7ca00712048018c969eaf104c23d9325085e3d5c64d854d04f232127abd405232631f40e78f56a327132464a4f57818e057492c8135232631fc1b282f506020bec17f8ed3191232346438c85192602fc10b8f56a80b12649fb8c96a80702e4026540199124ffe1438c8aa7fb10f464a53fb856e0c429fcc37d19154fde2628c949c1f0ddc645468980b6383a12cc2590f7a3da40018688a7d74fc49f553f58a9a120c7c786f9085e4fce00a8174a7e302fc175843f199d1e1615b8784a00711ec23a8c911926019480153ef80b6016464393ed878231fa1dfc2dd006e1efc35d8f490422085c3b682b5190e17541e0858b077e48829f5cbcd27d30a0464550798006003483c53238abe32627f4cc7d22223fa27f2cfe5191a070c0e38c7f18fa08149914fe5892201ec04287370bd617b42c5859d09463f9464353e7a1e6322a7f7cc8905c202fc21f8ccf190a3fbc1358c8a9fdf322421f8475017e320c014804d0d4a1d4c7f753e584ee322a9f1d3e1192a10f42208c931da62f329f0cc8b02c22f34845c441192912be23a84831926326c82b84af211543ce0db90f31902057c09a50f3837243cc63f53df851a322a9eec16119154f6e15b829a8abb02fc23c85ef094915662ae8558a7b3441c8f693d89a5336d460981451a514f66296855499df05140a5814d19dd049e0dd84c9024d3f2e0568fcaa7af070437681f0a7ab02e422184a71fae012a99cc5d726714f4e7bc8117002610b29e8c3cb03ae0f129e7c1fb0a454f36313859b07954f2e115876ea7933bec1f8500d8a724032942c1e925e1452631c928486c34b241b0508782e2421c0b443cd80ca018c03083cd0c5213f267dc05f00c64522202c40519f54f1e29c9068a78b02fc38151538222454a680cd0119c14f0e02f80630cc60b529e0c3230c1145962d79052a0ab41542d2465f8c8a197a82fc47b22c935c6031806120bd33e66b88cf8a77f16b42d25217832607c286bc06300c2435a7fcc7a31ff234e27a9d0ef1dae11ba437c5b310dd389690b918a862f0b2417983cb03ae02a2169c0770b6a19ec10381b105a605f418b92e71c4a3d4a9dec46f088e45fa9ddc10d21c54ee69db82a524d14ede011818b24b93276229851309ed0b4e64e82d2a76b0cdc07e83509f8b3f143c353b3818e014a9d8d0df0aa608ac9d7c24d051d4eb61268552a757141485e53a983921efa9d3c3f92071049606b81248433084c10c834e9f4718d47d190e88ebf1ce43af53a59ff64c929d1c2070a4912e615490e6802f12e400b4f599eb214fa9d0c213273f0b7412b539d88ea12829cdc1c724ad4e6631a90b2a72f05a4146816aa72b25ac11a89a8a7274b3c30353918c8e0e52956d2ad21454e3e2d7938d8a72168a88dc5350b72446a9c5c3b721394c0e18193029bc30a941e54c21984211046f0538984563b3a967c499259d3d0e3228f42a4cf0764933430f80660c3a5fcc0b717f1482619a835097f302ec05f8c16861f00d401c8bf8847702dc16d821500520adc187920904751f161f682df0f89006e00f801b24d1402625d8341031640229c3c4bb12391b1e06b81bb0d8d)) (q (ReplayFast.packedGroup 6 0x31f435981c90382325c63f849501e603d418946b3810631f43598369191a02042b585491aee3dac1b2812719163e0464483f707d13e069208081284e35dc2b585490d12321c0418c7d0d660da46468c9b1f020efc02c93ec9f03326c2f78ed119253dae17982f91912321ca1386889aef11c421a4d39991a44146434b91810631f400c801d024e416c0688c8d1fe20da464247618bda17bc39b8c9a89470d9c251456b8ad63b523a5c3c1190d15ae0418c7d010203542388495091e122464b8c911926072402e83670e9615ac7bc474b810631f424a9417192d1ace0418c7d0102035421a8471092a123c2448c971922324c0e4805d06ce505c7d3404d8d66013238ad31f0d67001c12a456ba04250a227fd0790f79113e9f28c8484c74c8c64d40f18dba1be410b80ed86d20952041c08301e2326c17d830101da3e02078c08301e2322407682f305de3e02078c44f191e03c46428083014e098c76a444f81e232148108bcd006603b463f808305fa323417b8c87284e024c06a8127090635dc0c7844f07d60fb4640906b1915113ea13870328190716a13854d23be4fa20e1d04f0d6503c607884790906502c64940f1a84e508c078803701da31fc02c80811f26020c0538435191e422c9fa40f18106029c04980ed18fe03c407780810032007403d81c50386325c646905720420bf464d8bcd190a0c4c6478319a116333a041c0f101de0c640418c8f06273b542ad8c9881070c4c64d801d0032049c18c80a90156020c64280ed18fe02042a68483089e32040dc84fe889f02ac8108375063b4ff46678bcc862703b407880ef0ec20c4c9e6862a86270c643a585e90bda049c07680ef0ad632343b08b911922007400c80a9015631fc04080d5070e0f2c1f483eb063a322418987150db634e4227474b81da03bc0788761172232442a485670e96323a5c8c59d07951d8618c856b191a03c407785eb0ab232623a5c01d0032049c18c80a90156020c64280ed18fe020423d84ff03723204810837527fa19fc5e644ffa7c64d4a217c37919150c6618c8083190a03b463f80f106ce15cc6498c9b0912122c2438c8f192e13fc648854d09de40845e680b719123254262876117210c662b58c8d0632322c1bc90f2863311c40418c85006e03b463f80590102022c35d8f930dbe3d547c7831919361d2c2478487191e324c2a693f308e24ff4217474b81da31fc02c808108e2020c642803701161b7c18c8c9b1f263e3c06a8c911a72325c24a8c8f0a9a104c9f1842e8633035424c8493063115ce00c801d024e02ac1b380a9091a324a2b7d34f086515ae07683cf01de0f1a041d3f901e203bc01082690106323c228c56b0ae618aa041c0f101de00841348083193603b463f80810ade470c5e6874b08a2071464b848b1926383ea0c8fee8e9702dca0d44518106470c5e68c9b090600e402c84510dc115bea0e801d0032049c05480ab01e203bc01082690106326c241803901da31fc02c808108a215bc370cf6d005250322b7c01d0032049c05481c50372325c6408375224a3fba228c127027204d2040c2d908a2326c01080810ade5044134456f8102506464482df1c1d114622880808ad316b4848445185c2506a18ccc97056734e464840838ad215ba040c2d9003200740108127190a0bac16e82e31936322464380810152020c159831921e9020e64282e3190e0ba464683c101020bac64d81270106113e64b82c7a07e12fc28b4083990a0b8c64382eb19361674648858b05d232341e08c7f011203542778d390dc21d2c2274081990a0bac64d84931922125c64784130932325c00c82e3190e0b7464482e9191a0224041808101aa007492a83c118fe13bc69c86dd0dc21d2c228858b058e320c109868300523daa842c1cb21e60de46464ee1837e3b823cac479090611fc6498c8f192201943ca4fc388f20bb47c94fb588ea4d32617c28d1931300617a8fb48f2702d40a6804a8ec316dc20e825b0af1045e08b842c8c1f19dc2944565990a159464c41d59eaa183a093d423024e1e4c64981b788863252093c79319260d9c0938477192e06dc6178bcc836f32549f28c850f26324c0938477192e077c64681dd18fa0da40e98c8103b244041b3814326de3f0a093c1b7234632040938c8d03b6075c0ef8c7d2202325c8428c95098e048c369876109c1049e3c98c9306ce049c6008bcd03aa468c64093e5190a00dc0db82e901161bb49b7942503e94dbe1f69400a10b050c64a41d58f26324c1b393e5190a01640408c7f03aa075c0ec8c7d191a325ca0b80109803468c640879319260d9c9f28c8526de0164001800b18fe07540eb8c7d191a05046009084a6df468c640879319260d9c09393e5190a06dc35982e9191a076c0eb942f18fa31fc02786a1032a4f5a8d1c79319260d9c09393e5190a06dc81081cd03a22f3463f8c8d00b20ba435943678172508a093c549024e323c0528ed4824f1e4c0938c7d039e07742914127992a1e4c649847527ca32142648127190240840e681d1179a31fc64680b90f51049e3c98c93087a11d405e812726de1b4a093c14327ca3214093836728593dae9ff8bcc8f2732643c993df17991e4ea058793191a075c63f805903a2320405a81df192e076c63e9101285e32649f28c85036e1204266836b183a3bcc64486a11f9e) (ReplayFast.packedGroup 6 0xd947b040cb80fa021c01f91ef190900560418127002a0bd480240838022007c0328c91193211ec647855f235102060a0807d010e0044093803f190a1e3c68f803106ca323402790390d420fac3769412802b32246408bcd002a049c973401585fe0c046428d1f19190046093801d0032020c63e80f3191e0044241848108ea326c64b8c930a36320497382ff05ea0c046428c89191a408468f8bcc802303c463f808318fa020406a8019003a049c0e28c9707ee004407a8c9b05661264054801519260dd480780cb190232245e68141032d005600881c5192e03d464d82b3058e0fdc0798c8f010631f404080d5002a32040dd80051ef22f34617935e802b004407a8c9b0566071464b82c707ee03dc64280f3191e020c63e80350102006400e9021259e4ff45e68c890d6e00543a087431eaa1a9438a811b009d00560798c8f01ee32149fe801d003203d464d81c5192e4b3c6449021179a302c2a4808318fa020401a83f700220b1c15986b7024e12640549325085a324400a8fe481eb00440e28c97003203c463f80f51912403c64980f3191e03dc64282c70102408418e40f581e6323c07b8c850a9a071464b8011058e0fdc0418c7d0102006400e80f5037632048109095179a4fc4649401187ee03dc64280f3191e020c63e808103aa0bdc64d854d0022323417982f91912321c77e8e3919261bfc3a1913483ab029c1fb80f7190a071464b80f3191e020c63e80d500f60d9ca138c9319122e4417a82ef0252326c64386d10a9a075217bc3f701ee32140418c7d0102035418082fb191a321c0e383691ff90bc61428bcc81ef020c63e80f3191e464c8108bcd06260bc46449427010631f417e8c8d038e0bdc643805b010203da189c1c5192e03c463f8019003a049c1898c9b093202a40c5921e86270c4c8e18bcd01e6383c64743f781e6323c041919318f90c4e0e28c97058e03cc647808318fa006400e8127192642542458c81015206ec0658bcd0282464c0418c7d010203547bc805d27b90b1e00c801d024e02ac1b380a90916324a0e2c44f062632040e28c8901e6323c2198c9b0a9a020c63e808119160fdc05a82c687ef072426680f4862710cc64d81c5191203c463f818106260bcc3338c8c8627071464480cd01e6323c2198c9b0a9a020c63e81c9099a03c463f80810032049c24383670626324c1b48f7d191a322c64883f70f46083c09c937a890f03cc6478433193615340418c7d0392133404080f488670714644808318fa07240798c8f099a03c463f808101aa049c17a857305663de47d3843302720da46408c8d07fa03340c0820e856703c41598c7e8867071464482f50ae6020c63e81c901e6323c266808101aa3de40a0935f058f0a1c5e641c5a846509c0418c7d039203cc64784cd01e231fc04080f50a9a326c0e282b380b601746438c91092616740c5845a838b020c63e8081039203cc64784cd01ef03548888f7881eb42649a8843281e303cc647808318fa00d4040805903824f9464282c7191203d4a13854901e2325c26684810d7a1d0c2b740f1890e323400e82c719120064a1382b301ea071464d93e5010605cc07b80f3191e03c423d84751922324c257857b0bf6363c2b240f1803a0b1c64480f10032049ca1382b30152020c63e81c100b200d404080d50d6a1b6c0bc84e3243d121e1638c8927ca32140418c7d06d2121a163c1c519364f94642808318fa070402c80f3191e020406a8019003a049c17a8573056602a484380cd01a22f346408c93028211d46458f891eea325c1b28369282a3232159c1c51936020c63e81c100b203cc6478035010211c42498499091a1af46488c9719261d0c15940f5838a326c0418c7d038201640798c8f006a020464494270ad61af43a180f5092612642468c91192e324c159c413099a4ff421640f582e6006400e8565010631f40938173038a326c64480f101ea4f946428369191a0b1c64b801d003202a4a1381c10102016401a856b0d6a1b6c06a91a70b3a0aca163c01d003202a48d39255058e0f2a2b5cc8901e2071464d817301e6323c00c801d024e11c423d80a91922469c2ce8565a4aa0f2a07acc8901e24f9464280f3191e020c63e8019003a049c2438c8d01ea11c423a900301520dd45e6878f190103d6644942701e9121e078942727ca321407a80f3191e020c63e8019003a049c23884750152324c0658375179a347c64040f1a84e071464d93e5190a020c63e81c101e6323c04080d5024e029c18082fb191a321c1b480f101ea05e424084e30a2e325a0e2d3e5190a020c63e81c101e6323c040854d090607142438c89284e15941b48f6b1919121e0e280f3191e4f94642854d010631f41778c8723261b3a0e2c0f3191e4f94642854d010631f406a8019003a049c0e280ab06ce02a4649848b090e325c7fc8c90838b03cc647848327ca32142a6808318fa070402c803501021aec35e8f550e8615942b58c89038a05d45e68015000e10cc08f8f6c8ad7020c63e93e5190a322c0798c8f090607040408059006a1aec7aa854d04f646bc641456581e6323c241808318fa0704040805927ca32142a687bc862703cc647808318fa035400c801d024e02ac1b380a91926122c2438c971ab6324207ac0f3191e020c63e80590382035404091931f4d03ce2b585650106))) (q (q (ReplayFast.packedGroup 6 0x4e9c646401580924084043804d01a600546488083025d00560088c7d204211fc23e8014810f046c0248087002231f402680ab012640845e6812701a203343ca8c931902326c23b80f10282325c6428c8b282a47bc646411b80920d9408d8c85010e004463e804d015640845e691111ec1046e0418c8f01e2324c21d8c9881e3020c647847708f2325c64d857121e1020e0088c7d009a408423a84830902324c1ba80159936005464b404980923214078801118fa01348108bcd010605046458c8106ee442a07bc33b06c5020e07b81210d363eac0088c7d038231fc0788049190a4fbc0418c890782321ca06821527b503de0788049190a4fbc02680ab20422f3401986e0809300448108bcd222203c40088c7d009a02ac07b83eb00921a8409586ed190206ec0fa4049809a02ac8108bcd00920484001811a82570fe464540f781ee3224078801118fa01348108bcd27de046c0e081c9037631fc64b8c8106ea048434d86a51ed21d4c0958c8f27e2326c81c83651e9a1d2a095c04d002231f40dd8c8106ea072464b80f10256128c2f782630ec104ae026801118fa06ec6408375204206dc5e64121809a004463e81bb19020dd40559021179a06dc027411b81ee32240088c7d009a02ac04a9021179a00cc39a8f931eda307434d86f9000e013c12b84270a923b5464740f781e24fbc041c01118fa01340668c810376034464980ab20422f3401987350d36020a078c011191a01340559021179a4f940798c84819704847af8fce81073254221940e8023004409381372812032c0418c8f0022049c098804d204203c407b80f58412034a078c0cb19120b748108bcd0106323c0088127026e04c4095804d01564f8433f40cb8022049c09b80cb085e3232065c04d0022049c09b813102720d940559021179a032c64282e920ea320c13f8c988197004409393f9026d020e0088127026e04c4095813906ca0134055809520422f340418c9306ea0344640817119120df41bc8c85191a3b5416e81bd0a920962041cc950022049c09b813102560d9402680ab012a40845e68443010632240668c8102e209bc1bc8c85191a3b5417481bd0a9213fa041d021093600440938131009a0c0c0af80d2809b013464780830196125408d8c968197013421a8c8e81131d442504083809a323c21a80891926020c0268c8f01964f946429427092e123c64d8c910bde017421c854901ea0efc64640898112013464780f10a923b5a078c1971922326c0268c8f0912049c02080f1038a4414643858d27ca321410b80cb05ba3dca078c197192201740268c8f0912020c02080cb27ca321416e9427024e03c434480f51a7103c606593e5190a0b74a138197192201748108bcd010601346478489038615240788c9481eb020c06593e5190a0b748108bcd284e00cc00881270f7e1ef4003836506d23db407a8c7c838b32340e581bd192e146c6404197809a04be7758c8e810701346478083193611fc7ae4083832e325c06593e5190a0b74a139021179a04bc0798c8d009a323c020808320ad065e06593e5190a0b74a139021179a04bc0798c8d009a323c020812708ee121423e8c93193632441808f7e825f004409381310022049c095813681ef1534097404d809a324c07b812f8112326a07bd021179a032c9f28c8505ba509c18c404d883a032c9f28c8505ba40845e69427024e4fc4026843f08ea326c33f8549193203dc643806305f602a401e8c7d025e1f5c01987351f263f6c35b869b0df2001c027811f04a904be0e38197191903de9f28c8520422f3406582dd08ea509c21f867f0a924fc464d841d009a085c0978c8d0bd603dc2c58705053d065e0e48c970e6e17e42fb412fa7ca321410b805b08ea40845e6843f01960b74a1380330022049c09787351f261a6c37c804f04aa04e41b4813118f904be8108bcd087e032c9f28c8505ba509c0088127038e31f409782551ed21a6c0278139026104be0e38c7d06ca4f9a08dcc8b210a072463e40cb8196322208bc43f280503d609c812e801f11d40dd8143087a132407a800f27a503d60a1843d0376132408b404d991e32140268c830236326c9f89422809b0b7401c836708e2004409393eb1936124c24c8c91192e017420993fd01ea1aec39a8f931eaa1a6c7c78c99085a50141b2804d05e103d60088127039231f481093f7179a4c943a087431eaa1a94027804d027203d208dc3031eae501a07bc2dd284e0044093869f0df2013c38a8139222203d61b2812e81e731f40e38fe881e3110476b8c8e8113322c64c941f1932032c6448c8b01e23204a1385fb006e0b741468283179a320c1098c95029a3f3c34d86a11f563da4376825701e61524646873727b6325c643808911d23242079c14d010306f404040f1992a033ca1385fb091a03cc07b8c870d363eac07a8c8505fe03c207bd021179a1234008812701ee013c09c8131222103de2208c8f0abe3b5207ac0111ed238e47a6854906ca3f1c63e8369191a0c042f2858b205903ce8108bcd019e1234093806305f64bbc3028041006231f46478c95222213240278ffb264a4f72078c127007e1584993826d0bca321c641858b0539032e12d8c98811306fc898408187da07d203ec0d1180100566408bcd028201f40438089002a00fc0408c851912322c0658c8d282a) (ReplayFast.packedGroup 6 0x3a1d0c20b0741325e23d9132992b19ec87c48498cea2122649c67b27450fee2c383fa99230eec771408381a2020a156c53b0559323e0569366864b0c949a34c8d8b564df2645c05726c1322601d8f2a990f0d1488f4c858ce24be2641c479257d320631991e898ff02c47c14c1d8c723c42607c13f247d2ba61a1922495cf3bac768846e892f16842d3849719612b86057921681bb070406e4adb85724dc23c4c035038e1aea2aec7890aba334a3c4c21302ea3da434d802d022e31247359381051638c22aec55d08c639722aec21302ea1bfc3a984130f12157471847898a9a46bc37f87430f1231241458e6a95a702c49034ac985f616748524abd8ce61482557c1070fa92a7e18385c50be5259e1d38ee290eb1c941b74319823e0c62101c329040610421b6c26704510b4e1698ae9155e0eec4b382d315d22abc1d38a9f06da3c2c2c28874955f0db41698ae9147319cc32e436d86da2b22306c5851e150db655e82d315d20db4282860d15ce190c57084270ebe2b6a43acabd15c20db4564887521e24ad24ecd1bb0cd921e6295853e90eb0b4c574836d03ba21cc75e813101ca4072439d36520a2130a3a2c67b21c2098a28fc4990bcd0b4e7dd860d15ce0db428283e1241e1d142e08ae10f761ccc16989d90a022b4c1e7851f155e3aa41fa864704ca0d040f48ff712cd147e1b685150a2621d443c851f06364b92169c36d0a0a0f84907860d15ce170457083cf10ea21e44398c7d1d522abc16982bf15b5249e7fb8877872a49641e3487390ea061449383c68e8b183457385c115c231fc5578303079e147e33d887510f2102c20783b5040e27642808ad31e62044c01093b6888b1704393436d983a19cc574862f0cf62abc3068ae710ee320455e8adb06da137c7dd8f41181e1ec43db87af0f760c0c1858307061a1dec34987230e6617c42e384450a3e436478387bf23be14cc767451f8ce62ba47dd87bb0e6611145708a9f04ca28e455e867315d2137c33d8aaf0cc621cc43b86b50f7a1aa46ff851f03d22764037807705ae0a0c65f44458cf62abc0f283d907e10db66408adb1592259c3068c1d0ce62ba455e862f0cf62abc573887709b219347a087b70f5e2b843a286931d861c8c2fa85f1060e0c342e3836d088a0d941d28dff0f7a0f6428787c2888b30743398ae90c5e136432687bb0e661ebc761867b155e2a7c7548ce10a0e2b4c1f881e117c2148a1b6c4d90c5e21cc43b824d04ca2a7c7548ce106de0db42878619099a3e4c76784450d3e3f3a28fce150a3e3692640cadb0c1a2b9c55e849f093a30743398ae90cf62abc7dd87bb0e661b0c64085c90bde0fbc5708877079e0f6475483d50cce424c3de82651c360a246fa4c818ce62ba43618ae10cf62abc3938c7f879e3aa463ec2650c8e31866338341074a0f1c617d259272130766178aaf274627642808c1c985f19943068ae7185e2ba4317864f0f6e1a4c81a8eb50b6a28e2617cc2f0c864bea617d03515c231846178ae898c3183457386371a6530be3068ae70b8218dc38a918d1d5130765698be10a4130061dd8efe97c3117485a48498c8621225e6c2010a4d046608e81191ec92e46246811a8c1b18347ad48e98cee44e2306c4ab0cee16c429488e915d23eec57481e10a0a1ebc3dd8ec30e66478c2db860d060641dc1fa8aae91d316c433b887510f212ac29485870dc1096e33c825a8f8b0bf475983c48f4708d48e647958f2a2f242e58bca8f2b16ec2e08bc68f1f14d42e585528ec306fc0de87c28ebf14b471d933508291d2e2dd8e7323151d062d385a105f617a238ad15f0be11bf62e081f48dc34e4c30846db80b63eb236ac11f090d1b4615882288d9f368469b8141184d0bf617e82688d7b0bf40eb83e88d6f140452f46b39c0e1de22b9c5c10ae51a26793836e8cdf170492346138a5a1f1c3e4877b0efa4ec2302c2350ef61c6c96845fd8a56184c8ae85a28bef04ac312891c82a700d401981528bd7111c85a45db8ada41222ecc329082115ce3ce866e8ae3077c0d88499030a145a2b7c14102862f5a002c475000915ae0dd81f08acb19c49e04561812646822afc83924f9155e2dd92a689c31d7c27044ff88fa4432257c05d20bd0d861d8810f098618a425e836089470ce4970448f81ce0632243c0ff029e1b5478f444f875634b221dc677123d10ce2d3846305a910be2d691e087f719c463043f78b5e0aa416a43bfa1d23c8c7a743758cf216cc192861086cf176c2ec431d83d2467a18cc653029e1a543dc4313864616cc17bc4ab0c210bce94e85f285e31f449c84087810e333465b82b719890b1e331840a8567352c686813d188d0a7e687829f19e2052c5fa429f828a04fc5f0429d884e155a131c67b217d096e192840a84b314e42c441f58a5a45ba0eacd431a51071619992ea8387409c1a741b781763d220cbc5af271e0b442db917282e316bc15485a682bf0dec1fd83e8825f008c29e82b10257115c83441278b6a3a3a090c47703961cd208dc301225103ce073932881e3066c3e240d381ae0da437e4087810e388415d8dd6810f0af415c8dd281070bd42fe832e809b02f483840498bc217a424985a6802b11542b44011889e322c00882dd19120a2464c4011802201340559021179a012408d801506ea11dc23c80f1192e326c64280f31916)) (q (ReplayFast.packedGroup 6 0x20fc1da809c8083027401e803b07424c3c7d48041081d0e867d4804100321fdc08983a08fef2394485883e8083010404e83ab0cf63a9c208467f8b5a3b62309cf4b0be1113e1158d4e808301047d483a1807602741d0844f081f149c04e803f007a00c4936885b118a103c9838886881f06b43d787230062027433d8333023e1e9c40d83cf081d113e227809c80833ea404e867b008214a410585278a4e137c26c87fa8a4f235c3fb40418a4e08ac04e867b008200fc01d801900622294485883f02264dd43098f71119a38c47298c491cc237fc66391e505ba11d433f490b813a00648aa48a5806203e404e811103ee216c1cf88871d723ce47ca4527813a19ec01f803b00320a3c1da83ab0226081c29388a5081d23968ca809c914b0f3c98541f78cf63e620f9c11121fe42ba03dc1f700f607ca309c09d007e00ec18f86129143010401e890b121e109c2dc8d64903702740f08207090e206a41fc09d007a00ec105816e8fdb33bc5ec8f1c8d33081c089454b9bd63c2a0b6c5b92505028602e80591a49027e12490ae813b00c404e87ed013e237446980a10b0a2392050c031118a028404f816d0c66193c3dd87330512152c018926d1f3e0a0c726876f107d02863198031223a233204fc7ed114200c47e388e5013e010401f8579014233fc323803f008215e42db86991a6622943934d338a96137493648a1813a00c446947ed813a1fb4018858311a51fb604e87ed013a152c0188fa924da234c46b8699807e01042bc85b700622284762869925fa221a3f6c0310b02234a04ec09f013a34cc6d387ed0ce2196432283e90a9600c4450803d24da221c46283d5023e35623f6cd331b4e358c69e87ec9ac70e9c0b64d3d9a66027c2a480a10bd200fc01e8fab1ac63a0c69e854d1add3a0e04f809d07d200ec0a284c9114a315a6b1c041007a00ec63181451ac51fb604f809d07d2152405085e90a96228440387ed0b820f547414da79b4e3ea278ec03d007633bc5f8813f17b934ce6d3816d00623ea446683b3074e0a24141885b110e0ccc8e68235107e353c42d854b24da228404e808f007a00ec00c8d329c9b228401e803b06162fcc2244da78d8600c44664d33841e369c08980ff1a662fa22a5c16d074a152a3ebc6311c99152e0b680310a960eec472454b82da1f5c2a58031110e18d401888cd0f9a20fc1918f1d223a3e7a78ed3cb1f4539362dc93088a9705b42a587d78762216a2a5c031110e18d445088dd119a193c3d787231d861edc349864b0fae00fc01d8333246a08ac118854b06060c1c18682930b12152472685f119c2171c86593a91e0d393631a88a10c9e1ebc76185ef1e9d152e01888870c6a0ccc4508f3b01f2193c3dd8733007a00ec2a583f49c4f0c2c8fb4d4f80ee16d416b4bf580f6012a309c249051d05b645086131f5200c401f803d02da0e2c1e7871d118a18cc0f090b291af1374462471d807a00ec0b7803d00760754936416d8062231444388a1007a00ec46b83cf17ea047c9368f1d02da05bc42d80f903c21c725fac031110e22843098fa9008200fc01e803b1a922fd469b8d4d09ba13149368d4f1e3a05b40b7851b2072216c07c81e11a96354c9f88e2691af00c446288a107aa235a6aac8d7008200fc72483691a8f13246ff48d7807a35546a384c91c99184e8e08eff0b0e423477f88a1007618ec01888dd119a235c7a787cb0d2617cc18185850c26234a46bc041007e16dc2e085bb11a6403446b4d55808200fc01e8d54913714b4213853f21b61052449c8932316226a6aace491aa93f1e050809f008200fc32190889f7f126c88b4fad8c6a4c227d5c041007e44827cdc42f0c4a42f27c8c6291eba3e3615883ca9f130aa486183c90c4e0d040ef8f8b211d3e0e4f09191139d3e0625d8eba9efb0f0c3154f758c6618d44464f738f2a3a0a7b6c1ed1ece02dc0aa4f5f8b6e0efa2dec5bd093a17c2663cf5f19a202fc6634f5f816202cc7174ca980ae01746544ec980c23b247af848e9ed728642838a0e8d6311cc25086b100d93da66978d5907da35127b0c03909063e427afc62b1ebb12fc0114f5788ea11e42398e8a9e9314a40e985209e83193c3d8878b26120adc2c847038c6216e48838f2723ca4c243db87030d2602fc2f84f278c62446a791c1710926423a07ac3032795014602880f4932f137c26c89969e2316bc29e82a70b453bf61548fd49977018c65d4ecf80b23e32605c43f18153b1675c8ec51e9d3aa62c48e6a8dab29744a48a3f14621b544dd445988b239b2747d063257539b628984fa8abb39b46ed8e611ca615746ff4e738cc64c4a308c6770956184423780c51c1d388631484bd259242ba70dcf9b1b89383e544846e9baf0a9c29e929a9ba7115c2b44da58a7a08a26c7c0b11ef11a2634483f09aef0e9c4f14d5b8a022b5268fcd1f139933ce54c850113952f8e5f1814519e52f660a18bd8859f017c1674d4387e23efc7dd4d39934214044a14d3383d233bc5ee47b5a2761ed2694c2450045347e2808aa89a1f078494b4cf187e21cb4397871b0f6642da666c48505c206fc0f58f48997f18c49ec4cb785d20b946f74cb184264e040764c9b81de4fea64cc4b30a0e133a082c10500452b860dc8ae09723033c5c8478f8c6e1e3a2b2c5870ac903b617480ec88631204218400f817a) (q (ReplayFast.packedGroup 6 0x2dec5be930107bb4c741858a608587222c4f0818f07e618d416186c71676228c44f8aa50f9a293c59b83dd07b6184c59c82a9246a08ac34c46138f9a3eec3db86930b764b643098fac8d8f3eec3d78ec30c6a0f547a78ce1090a1b1c46f88db16ee2afc2858bdb0d22350c17081b68d8f3eec3d78ec31e9e16dc1ea87bb0e6618d420190a30d8e3a0e7cf8f9514610b0e0c286351f761ec43c58e8316762a943e68a4f166e0f3c16183c9088e0a64154909b16712cde7dd87af1d861c9c6e290a30b6e2cdc98e8b389d071ebc76187b10f161c6c0c292af19c2141485d8cc3199218a414c844725ba3afc84d8e8301f2006478f82d28d8f3eec3d783d50e461ec438d8635246a1a4478f90cb1a8608e4186813b0d8d3e7e55d931d05a53c4e19d90c30302201a4f0c3f3166a0f544458ab9066627845b88c6f097614143e18f191a02050c792898893c30fcc44589e116fd2bb62db822b077d278659a8ab907aa233c31a8f131f761c9c90786911a861ebc2e385c10a164834391927091174abc7ae43f3960a0fcc5768fbb0f6e2784349888b147e4a0c2db85c10b763e7a445c88b1fca1c9c1e78d5887e72bfc58283f3152a3eec91a87cd0f6e08ac51f86931a9e3f948b943f38c5e0cec1f94fe58b6e17042dd8b01263a2c0a17bc5b105ed3f761059196813b082c04e4fd593f62cd47ec89889b4f3c948a98da69fa7047c2838f189f9f1a442e392809f8f043c7984faba2a63d760888f5c9c130c7c9a48e089f5319ec8b04f998b6e3e627cfcb031ba62c022edc5bb0bb53e6659b8dd316711d16103914f0e8a324a7cac30b26013e465bb850716d93dfe2ee85df01512f960148be48fff1ffc8484f759dce0e527aecda709853d2e8db90b49e8b0c0c3b74f39903e130a795d37f02253c760f4844895fb0c2c7658a6093c327842808afc9e370c5419080a89e272e0455c8fa315fd3b960e781349d930254052820e9d6f2e044c484dd16cd3a9e8748f1f045603e47474dad8e663a3a04fc33b013d2fce5f98dac9d1f438c89b8d4e852b09848d942918522421c14a446b88d606c2741c1d724bd34ce1948d32803300647c84cbb803232ea726c0191d91388600c8f5c9c2300647954da780323882694c0191a51041600c81049acb006474744978032125a557c019155d2e4600c8b908e8b00643a246e180321b821b0c01906c11f5600c87d489470064251436780320d9a6b1c0191efd01f600c807c8237006408d431780320c5a6acc0192771355600c918e9a7b00649db4d3380324002695c01924d1349600c934099ff00649674cd380324a3262cc01924d50e7600c839c94bf0064814433d80320cf248ac01925cd243e00c90629217006496448e58032495246ec01924b91f6600c87d891af00647ee48d38032461a466c0191fd9231600c91249177006488248a5803234aa413c019104d228600c8f1291270064858488d80323162443c0192129217e00c905690b7006482d483f80324012054c0190151008e00c8022903f006475b438fa4b20e3a40dc33b0762431a403c0df211d200e7658fe7057d1ffe775857e8ff70de49a147f785320c0c8bc47ed8b6a43023f0c7cd14bd1c7638787731d62150414c852b0b451b5610090e28d3316d403b82d48bb71a4c98185f28acb16cc2b245738a5a3d620c5c019123a062c22b83c10bb515b6154921d02e104be00c812e85874c6c16145278c520b0a1ffc3ff078224721ffc5ad08ae04ac2d285390e6d0cfe85e8625067d0ebe25d90c4874303e407b435d8f324a0a19fc45702560f0427d429f949e252436a81e9137507de00c891d031604ba0eac62b01bf00642b640cb80320d7205bc449252a4a0a038c0711df902761da8408811f16bc3324041839a0694107403d816e032a01dc0e5026100c619f8130803302740188041006202741db808f0a0a00c441f809d0cea197431086430076200c2618031107e027400c8113116607dc13185b106060f3c2b98806807720fc04e803d0076006414f869903a9023e0478621003220fc04e8c932629023e018913f013901061d78ef1013a00c41db9317013a0104018867507421994772865d0c8618b48e9822b08ce16c455e933d01be09fc282840b079e023c1ff87791d8619b21ffc8930a8e047c4508914811f02740188675119a023c46e43a1813a00c433a865d0c8620fc11593310741010641f809d006219d400c865d00821884103931487fb14d470843a1813a00c433a87e08083027401886751e8a3bfa01fc67b1e3500c60208031013a00fc103871c80833ea41d08526806302741d5885b00620e7c4438fa900820c7c45d91911199023e8ba88d2807f0e8401f83fd0032044c04783a124d90ff61d0926d1f5202741cf8f750082100400c83a1007e044c1ff83fd11190ffe01e803b07fa207c42f81c501fe1fb21fec4dd0fed023e01e803b053d00fe04e83ab1a5a023c04e803f007a3f4c1d5804120e608ac1ff83fd23720e84195803b03aa1f8640387ff22ea200a047cfa90742149c7ba80310ca21ee434a8887074202741d5808f00820c7c544881b0fc21fec04e803d1a9a334c6aa83fd033e36d240dc0f9013a0eac020803d0076075404e803f03c20ff4990814e8633137418c47f7813a00f401d829f08022fa21d6c3ad081f19ec105840c8743) (ReplayFast.packedGroup 6 0x7b407f850113390e461698de515ea25d476089e6871b137c26c899486bf16d403a8d9a8197032c12480f706760ce686b917d0faa41247c841ed927e279c5058c1d1429079e9e8920083b73eec2ed87b6832b12ac2d891511eb5032e90d80ca81c7015c56940cb9e42065407183ab21ae0cec06540e3a1ae3d74071862f0c9e1ec486b878b20ae1b8c2a481e703b607b45958af712ee292c4f48ecd063a07a411583cf1ece03dc5c182bd01f205cc0d141ed8c9e1eec39987af0e460ce45068a2913ee271c4a0811f1d9a3b147d283d5260208bc2e6876103da4aaa19cc64f0f761ccc3d78ec30f621e2c28083391c4a2d821a2c4b71ec90ce67ec89af133e2554766930119c20adc2828f4a83cf192c4cb83f283b72c8c5ab8e73143d042e123835b1e71038e07181db07323bc486b83991e66091c19c864704ca0d1408584a30faa393491041db81c6065619c8647073209941c6839103b63fc2071cf210c960fcc86b833b212a0d7c317864d01c61eec399819515ea25d45908a49044e11240f489e6832b1edc34985bb14c22bcc9418a4481c718bc32687bb0e661edc349839b0b9e089c32687bb0e661edc34987b10ef617644c18b43120a22dc52c88b513ea038c07c815193d603da071c64d0f721a543d787570e461ec43bd87bb063205443b0819503ce01142a3853f045e185c30c853109a6038c1b8842307b63d922ecc3d520f23ad44e2831d12a5173e540908b16a90e6e32687af0eae3b0c3d8878b1be641c453083cf167e14dc1cd8c1d053240745a4435f8756032e0658f0106be3c142e78111021217640c650958c5e136426f8993132a29847dd508d8756435c06584c3067b042419e508ba0f23ad2844c9e50a022c52843c5bb2611421631a864d0f6e1a4c3d8878b1d9a14bc2dd911911bf237c9c25079a60217bc762504b823e412c3d350778b764a0a065c3ab0c5212f406548cd919a0f12824c261209141d66e590a2a0e703ec25a4537934a4a1c4bf44b58e46047c3d3837304260ba412b86f70d0214dc25a86bea0e316ec762506b85a64a1c55650638cc60b4282fc1851d7d416e5df8bbb0b963b1282bc9252142245a827c133268a12f4261433d867a032a824c2a504510a5614a881e9f8319ec7e0503f863e1b1a81cc6210c4a498a81ac97307aa25fa14ac2a50529179e24685e6a05b075c7c550298302008a813c1811a5140860c484fc830f34ac46e82a3030e02a235ec3c50d7a0f2a80ed24f1f3e164a75ccb231226245c15a81b69ce714045d68e731fb2269a739c3611e6248f456e4beba3560a4a41ac62f0cd51f0e1008beb1ce5173e05183e3106906de1ea8ec50f86173c75c87bb0e663b142428fa5260206fc0db490b921603da807c0e5273940367648522a00b02541974e219c4213da5c8d0ab0a0a4d8a30dc40d0a4a216c29443758932148212dd2ff06ea2e4412d46119f5a16c430d8610862719dc1894fdb8cee04341008beb0a513b060f48f668c3716dc8cc44cf83d23b043dd873307e20f641eb87b90d2a1ebc3ab87b10e36137431880ff25d64ed40aa8f6d1c52482430d802921fa3f6c214850d099d400e191876ea0030f7c8ea42f186820f7c17846078b56175c30342f1a13e439c77382f09ffb12ec3154ffb903e35520b0c38d02c20e527fcc3e507ce02a27f8c33906f204c4072835e9fdf16c43084fed903e3f927f4c53b0c4a3f9608284c29eb73d6c37091968ed71dac1f84fad8cee16c48954fa98cee0bda7cfc5050bd53e6625d90329f2b055c2614ef586820f7c77a909e955f189455784c293b30f3c4ec83f09f2304240114e838a022eb2692ca070a022e3a643cf3115d20412251c64704ca0e941a284a297b727c42808b48868b0d149594b7384ce4a4a59bc3cf23a127f61ef839f2125278664392328c273d3c8ff930087e7278430983f313fa29c45328b338f9a0b4a4ddc9cf0f9a26ea1f9cfbb0f621dec30982c3067627f459983f317112cce4fe8fbb13c2184c31782c3057e29844ff850116ea12ec2eccc9d0cf6435c19d8f0107563c140c48d25041b08342ec4a618f5e3b0c3d8878b0aae4a3c85149fd8cfe0b0a4f5c22b0a8d278680c82c291bf4f142f8489f876a1d12445c39d1a551b1e1da8fa88c272bfc5bf88d105863eec3d8871b0d8e2ae430989fb22ae262440ec3b5104d184e33f86128d8f2dfc161867b1fce2df42dd83ab2151184e5be82070cf649821f9d2c70a890b0e1f982c30d8e18d47dd87af0f763b0c39187330c26207446f88db16762afc50083d51e9e33845ed90cb22ee0fbc24281c903d64af240ecfbb0f621c6c40e89eb154a3c7c07c85011e622cca40ecfbb0f761ccc3d787231d861ec438d863507aa3d3c67084032146350c1f785b7090a3a0c0df8fa31e3e49c40ce881d2419184e5bf861316691b1e16183f30c6a1b1c59a8b3b13d6435c7dd87b10f161404599888b079e0e6c14c855716720ac469e488b9f761ebc76187271b8a428c7cc46c787e60b0c1ea8fbb241e1eec39986c7140245dc0f4898f1f8e3e42363cfbb0f761ccc1ea920f0a0a1c9c2db85c10b76350c980830b111640c485a86c708ae2992363d0d70d8e201c0f48fc71319222e44586b78d6e26ea445c6c70a022dcc98e8b748d8f27f498e89fe8c270f547dd87270f7616dc2e085bb0e66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f344f244a3954e2ab40658ab0846f0674224422f845e0c640f2800d0c5e08dc25185c30a6e2a922e1c1c520ca25fa29bcaab154e2ab4297905d23d1128e0f2800d0c5e19343dd87330f5e3b0c2518677095f12ac2d886128947192c1a2c3bd1d510a5683289a2846f0a54169422f83ca0c64006862f0c9a1ebc1178237139a26e4199916d13e10a7e7dc83271bc908de006862f0c9a1ebc0f2822f0632128c11b8fd51f060a7a11bc64d0f621edc1a2921b143e271c30289da845f27fc3ab872313ea24fc5118a0b084e0f5482541e5801a18bc32681e5045e486c317864d0f6e1dd43d8877b07e6462c25a422f8f6e1dd45908b032436106a0f2c319001a079490d862f0c9a1edc3ba83f3045e08dc2578e25093912de2e591e8895f2d748428b52846f18bc32687b70d2608dc2578e25129e05b44d344af8c5e19343d883f30ef607a48c5905b0f761ccc3db87750196112453542378c5e19343d887bb0e661dec11b9071135908de0f4918b14fe11245dd422f845e27c44f9870313ed08be3178237045d0d1634987750b72032c94189bc846f19343d78ec30f621e2c19d924c845f41c451241e5a4360c64006862f0c9a1eec39987b70d260fcc0f28237045e17644d742378f6e1dd45a18b5b16aa0ff45b0422f83d20fd41178a8108922efa117c6c3178a0c2c54341e58c9a1eec39987af0eae1edc34987b10ef627d4514893f105220ac5118a0b143a27142248a9f1e1e14b48f28427023e32041d5822f046e079426985c306890e8633b8a9b153a2a5c29783a11901128e8328a1a874312ac87d43198f3e0034317864d0f6e1dd43d8871b07e60c6425184b5074228744d2915705a5128e325800d0b120c641de83f30c5e19343db87750f621dec251864d0f621dec8c582d31bca12bc21c84b70a63109c72b44b7944603fc4d544af941603fc4ca431987e60034317864d0f6e1dd418c84af096b2c8c58f8b2101962c2a257c3f30c5e19343db87750f621dec251d18b08372c9c5958b0f07fb14b491b431984920fcc006862f0c9a1ec43bd83192316192c2c4917d026635b4317864d120a106c1fe811f0d8626aa18cc62f0c9a1edc3ba831907430e845a9849d96ae032c59f43a1a0e23ae218cca1d134a2d545cc81e907420c6220dc6c317890ff63d78ec308062e7a0c3c01d030d0fce32583f287b7435c78943d18c7232621e6c0ad15b50e0605e8fb4800b02d400243738cea4e2a18bc05919510bde1c08c9a823300d408c40d3806e034a174c039095d08fe02f8316838b18d40e2412d817604b2026c1bf009904be8a6812e83db0f3469e413b85d6333a08ed25b1ab1040692d8d2a819718f41fe400d8196192c1de81ed001903ee59087cd1491003608086530f761ccc3db8693023a0bdc07c9065001a2c8c579889707a23a3c03b8245205206ca006c11d0202192c16182e905ee419432987af0a9218d47dc80fb001a22bc4bf8327167d00362a4800d045a0ccc3dd87330f5e1c8c76187b70d261ec4385813b047e0c9c29b89a6864f00bc3918333269641ca11fd0d5122d04ee4c988eb173616f47879283089216fc0f2813b0f7e0dca006c94f001a29aa07dcfb90c6a419432982b501f625fc0068b3e81f73ee411580f90ca636b43dd400d805e1ebc391833326961ec43c580fb023e12d41b9800d064e46bc364823e85ef0ba432582c30202194c3dc86950f6e1a4c3d8871b1bca48241a886190c2a41945918af312e616f47b682f707a341dc52242f791222bcc32987b10f160ad46f99119270a0f640b342e982020ba4065839a85d3194c3d8877b2316040632582c301960b4c32987bb0e661ebc39187b70d261ec438d854905ee0ba45aa8b9912222c844d28bbf0c660ccc7dc811f1e1e04043d3837307a20f4c10c82570f7e1bdc24e86f11d6a08fa174c0cb023a0bdc07c82d30ca61eec39987b10ef6152491a8239045608c41a683ab05d23a3c11342e98ca61ebc3919253120a260c57a88b7116a451c1b980fb0d0e0ba420d43ab8a6214fa17bc3db05a504761d5811d0a92128c2c185cf0ca61ec43c582f70b9a25cc58589e50c664bac30c861085ef41947dc8de50c6a194c3dd87330f5e19dc25b80ff033a25fc7bd82f68b9f032c317864d0f621e2c08e83ab0946160c2e785cd1535173e065811d075618bc32687b10f16128c2c185cd12c627547ec8aaa8b9b14bc30844a38756047406585490ca61eec39984a30b9a41945918a4512e62bcc78e89e48b9b194c3dd87330f621c6c3d786351bca43a483284b701fe06744d3897f0892253a25bc02f0e460ccc9a5893b140e336483944a38ca61eec39984b7094628d44b189d515ba3c7455544b795262a8451789591e3a272a251c4a3096e421455844b79fb241c44b444a3939a41c44ed43ab81960b4c08e82958ca61ec438d82950f9a48b450e4295a45e27120f6c5831cd50476325879f05860eac08e84c3097a34a414a411d81961e7c0f6864b0ca61eec39987b70d261ec43c5871b0ef618bc1de904f1a9a00d415a80f909463cf46f292090c32462c579897316162c8c787811d270a44642de816689471e7c065918b073507b632987af0eae0b4c1ed80f91e6207b21edc6530f621dec3178f3d1bca186429f8b208757018c00e809701324534815439b95362b748388aaa83db) (ReplayFast.packedGroup 6 0x137c26c8992894718bc20dc5bb1e8105b63ea8d5481f716cc07d41519a9e45e410d806319a503ee19182650b062fac16b400d82a205b407d89e7001a106c2808fc71631106e0a8816d164218bc07d89e705a63eec3d8877b0a022c6479880f921b23cea07dc00d1b4e05b40a8800d04020b4c9dd80fa82db29c40a88b0b0c66193c3db869315e605b4844841b148a486c83b8b22883729c40a8864f0f5e3b0c3cf811d1ea22c8a0b6c00d02a229c458586330c9e1eec39987b70d2622544488af30272063c7ed853716462bfc52284490b7a4a0c75a830b0b7e02f40b6869086c33dc4544829f895a14a20b6c1bd1ec505a6115923482a305b40068169053e054450e85011f8e2eaa0a8c169001a18d432787b10ef6043c0a8429f894605a631a8361083605b400682d306663cec07c8169053e2874798850117550a7e19986351e7603e43e689c51e62140453c4169866618d479d80f90c9e1ebc7618201035e05f415f820109863f6c439816902d64e5c3108625053e09d4921436182da2d5425b800d11720d8225bc16d08362ccc52c441b8836206c006441b82da18d432787af0e460b4c1998f3b01f23e8c11584c30c5249bc20d416d82da3c8400644a39b4e0032117c0bd1ec505b60b6800d094608bc25b8b130a862b1426c83f28a8718d432787b10e363c7c07c8f3107e6136469244b78c6a193c3db86930a6e0fcc26c911d173641dc535422f894618d40b6864f0f621c6c25b8555045e150a2aac4b7094605b4838800d24fe18d432787af1d862e6c95c8bac8a873cc48388e83143d14de08686d4896f18d471244b59ab6276a257c10d24de127408244a382da19dc31a864f0f761ccc3d78ec3095d05b6251816d001a3f1c31a84b4894705b431a84a301f23cc425ad11d17b5128e31a864f0f621c6c88e84b6893b0d1c15283cb27a2123a0b6c00d1b4e003408686d5096a05b426c8fdb07e505b631a810d0c9a1ec43db877b0e361dd47928f311fb60fcc8c588b115562d5c5a4849d06660d3c5a9822b103e09848d9829924950036251816d001a0e344c645358a022e4a26ac6332239128e26a84a3001a25bc26c896c89ab003425184dd09be2bea251c16d0945133e28089bc82db003426f816c896f3c7c55544b5954e29449508b3e894718d4006864b223a264c26c8eb68837207c314809f054a09347cb83c487433164093439b81f2460a1c8c2990d310c9e2dd91191be6493c96b85f0853f2efc2018bb8845f03e478f839a83cb35b409a815b26aa073c0bfcd2118ea051c6e3417b8a022bc204fc81f054a46ca006c1e5013e003457f83f30f3e089a006c09f001a08bc0bd817f0c960ef4317864d0f621dec21c918b25ee2c2a0bfc17b013e08bc0f2800d02fe0b4a14ac5c1250505fe317864d0f6e1dd43d8877b01f6444c590817f0646353c0dbc22b0a8505fe20d8b2082f7027c006862f0c9a1ec43bd8b1f23162c9a04fc09f02db486c1f9409f801a18bc04f81b70c9a1ec43bd918b16a62cfc29a84b6813f08bc0bd817f013e0794006921b0c960ef429a862f0c9a1edc34987750b1205b42138c81074215520b6c22702d908be7d581e482db29ac0b68b9a82ff05ec04f81e5001a18bc965864d0f5e133c113876713460a7c56c417b813e0794006862f0c9a192c7d583bd05a6379411380f9177226945cc811f084e05ea04fc09f0f3e0fca04fc1e5001a18bc32687b10ef6027c0db8fab02fe0c8c1178535096e0c9c59f422f8c5e19343d78767045e2ab20bfc64b001a18bc32681e5013e06dc7d583bd0f5e1d5c3db877509460ccc14a86a309620e440658427096626145a7811f09aa141427b817f100a3bac0988d48872312d45a24295801a18bc32687b70eea079404f81b71f56128c3d78767045f260414f8b40836f18bc32687af0eae1c8c4c1890516862d6c213904b09a6135430b866723d1027e0f2800d0c5e19343d8877b045e027c1c88323036e14d414a85370b96320229bcac5064f113c2a242958f621c6c3d78f1f0dea47720dbc295056a18bc3b385ed0c9a133c193886d036d133e8328b9687230e44325800d03ca08bc04f83bd0a6a18bc32687b70eea192c25a84cf084e32042aa85890741133e8328b9a896b3c9c3fb87d6874310e49954391801a18bc32687b103ca027c3dd87330e360e44753896487230e4400687670c5e19343d781e5045e027c761832720d62b8a193c7b10e361ebc87483271e3d0e46006862f0c9a1ec40f2809f0f761ccc38d8ea7158d0c6611582d105ae3acc9a4422f83ca18bc32687bb0e661ec438d809f1d4e0b4a0bdc7af0eae134c25884391a9204ce099813501de05ea0f2c31903ca08bc1c88a93147a1f345794391801a079418c822f0a6e0e4454a8afb12da22245808885099d0e4600681e5063208bc29b8391096a192c1de83a112e6251c3e68958874318bc32687b10f761ccc3dc86950f6e1dd438d81e9063a0fd418182df07424ed407f92eb06aa3db40aa814f0c3208ac02181c7051e09342e18555084e10944478fa68b87291c3e68b1e874316c41d044b5801a0c640f2822f0a6e0e44317864d0f6e1dd483284b48723192c1de862f0c9a1ee434a87b70eea1ec438d82d3164e25d457a8b0f160603fc97581e9084e0d541c881550c321554115830300864eba29bc9b71396)) (q (ReplayFast.packedGroup 6 0x242e26e81c4813b0f3c181809c8da314f4368433f8a760cfa1b6c53b06d923ce068903281a700bc06943ff817a3b8219fc3472091062e0c583ff067d08fe062823e91b33cac79841978552065a449c5af0552423c9e88f7f009121de8ac91d890e7453425d8d548fff316471047d9868221da358c0b30d611f5647984d911b11bfe12f86d08deb0e9473546f19f92130a123c34107be439c3e882468aeb0a947fd436d86860db22b7c2b114bd159e33d85250812077c28b456388ae05c2219c2a90865157e7e2906688a3115c21787410b36123470743b384264e040ba43b19eea0f1a1ccc20103690d8e155888a86af0a9c219433d8c6645a219cc5390ffd0b266cf8d3502823092161cceb19962f5c6728cdd27e232f208bc029022d091e43983c681a3435c0688247103e3e4426142878c9612dc75b40d181a23bc2124d32d266e1bca114c62f24e507ce2968552831b12643a040d187320342097c3032455044687790f12169034690d80d082134f142f940f78a0a16dc7cd40ed912606c2068c6f102220cf41d981090b120ec484680d1001a17843ca833b025e31ec8d58287050209d46768e4701ee37b470e894704264e046b7805301da4b544ba412fa11a042419e83b301a20ec4006855f0f2a17842c486f5088611047558ed71d390346378833d076604241d8835b06ae0344029808d098245f406f86490c55034619e835b076604241d8908d01a23acc2c4812f22fa06343c185ad08ba165c2d3418da1de40bc9df40d1867a0d6c1d981090b120a4c068805f24460b2418a88b90a7a3e42068c33d076604242c4835b05260ec484680d10b5e33ec2b740d18b1204bc8be85ad0b2e3d4c19780d10f0504be40283f312de2e3459e8b87140607a470d4109867a042414081f3211a0cf41d88109051a0a0413a812f00a6025487a84350af104be07b835700a6024475f848f01ce04ba084cfab0211042e2348edd03690426084824901ee0cf41ab810904920ce2084c1090216063411484c3021206340858ed1067a42341ad85670fa20cf41ab8563078908a631086251da240e424685748213423419e83b307620b0c085855f031a042412480f7049245f41ab84c10f0616d467d87d51f22114457380790525042608582c3031a0cf41d883b3211a157c08483630679042619e835b06ae04242608783211a435c48584510faa10d411482ab200a0a4a2afc805171a280c59e8b07171616ec942410b8abe11a408582490b5e459416a82a71f2203da085c33d21ae042c19d90d7031a158c1e282b11f21158e19e835b21ae423496a907d0ac5157e29c82c3031a0cf41d883b3211a1bfc1b183570abd1bfe4028a03167a2c1c0f492f10a0216dc2178b788abf13042af878286c7130c4f2862904d60d8a161c2c30de30cf486b810b821603da2b7c2d5054e3e422b3c56f05250b0e0c6833d07664234161800d06ae13042af878308d20d6c1fb856704de15be04185788acf0cf41ad818d21ae158e14982611f21157e77585670ad112962808a20831b0cf414180f7211a0cf41d983b105120a0c13b835713ce45f486b87d50a920d2c7c88211209208a436882ab053213043ec85590c5a158c0c6896f171a2e0412bcb11171506364a3818d093611a4233845d122a3b748108257094a136c5d38b9d0e962e92252c56f1b3a26bc5f94257936226cc4d489791052157a0c6c9770e061bc43b088891ee23ec4231825717f2063437b86ff09c61d1c3a984a51d1a325c74f44a59eae12942f78c7718163a5a4bbc97713d6136c5d385bb174927ae4d885bb1365279e8be90d70faa00343688f908deb003437a49e589861884971490ba1ae3e4448546f18ec22224381821304ae1bdc378886d005a4052436c86d17ad26be15e89c90a0229f2107cf49041e14a22cbc53d0b2d0cbe932832e935b316c26149aba3162f444d5499788ba1d024cac427130b136c7294983a1da387a2cbc0df0b2e018c3ee4981814e3f8a2a0c52d0aa2436c2a04243a66a371211ec23d000e090a4a0c5851c69166e04980950bd1165e2f080df0b36165c04c894090eb18ec33588750f9125de4bb843d088631924bbcc7108823a424bac5891ee50cf669690d7067925be1618b3d07aa2c1a4a7c5871f0d06360c68ebe928f33dc80383c691331ddc44c41fd863607f405449418fba3bbc2f4493f989a36dc0a08d50920b289c475c501176122e62d68048916b178445a43699a96392c1b48dfc916b1f8c738486d90da3392448c4ef18d1223e6128c3f056e30ca444cc3b1c7e10fc71b456f993e15bc6594257a35e095c16e8e448d471a8c7354885a13e0f7c439d259071521b6221843f19b91fde2e787f684b7096c67a48299332141c4d047e39c561f8a40dcdff028a34da2d4ceeb248216a2402c3f313211fde7298c5d1891012602485a28fbb168c2d2806501bd1f5e6e38c75028235b23b0cc231bce10fc6f1425ba296096a15dcdc919720aec6f747158e2a30ac21e8c288e2b11042218e0a8e0730b4706843f1c291bd63ca85e11d5d1b568bd85448d4747ac6264687973a141c5d7420d8cf6083231ec5bb0e2917667338e5b0b1a388a2e7c5cf188e10f462145cf88821f722e1c21327024e7a2dfcc4d1cca10fc72b45bd8c72476a2d9c5e11aa5155631c85070cd9150e8f6864e896f) (ReplayFast.packedGroup 6 0x2a4c393864f079e1ec43c592a712830a6487246c590de2d9c2bb85b714ba034455a82350d8a2bec1df8b310bea4ac45b746c594ba034455a8b670f9a259c5b7457b886a15ea32fc22b1f4515de2bb8b6f16ce049c3628b6d12de197a362c57716de034455a86c514ba1f345b346c58cbe16bc2f6857716de197c1f9864704ca0ce22bbc65f16ce190c29c80d1156a161495889410aee2cc477582652122323457d85af16da47ec52e465f8cbe2dbc5b58a7116cd197e5b580d1156a15249588b3116ce14bc2c08b6d0b76197c11c896715f60ccc31d83d5250e2b6c6e787c71c721c6c3c587a50dee3c7c988841901b61b1232fd2b1166216140688ab5077e197c57d4adb8c7641d41b74ad3898a13346b647618ec23084221843d183d120e2a6848323692abe01c805d08f63e4a54fc2dd084129865308a93153e45445574a9f8b064a8a549c5f5001929864b7812694b3311462584ef1811295e0a181451835158e2d586088437086c068824a88a326e471d43158b5a158c2284171a186189c0b841e7855216bc18a831f0092189c0f34399821a0e62524cddf0f0105265f48cef1492303c0a48bf0949333bc5ec8bdc8a2f417c28b4a41a1e23b5476b900c947b34445f1814b027e2fda517cf6907da050461f49f3827a357a4f3c48d0bd127964e584c293c34e544ab49cb8c42272a10bc3df0cf60e7c84e8892806f00dc10b46db8a0a273210bc21705c61b6a4efc9bf0a0e26f24dac6451471224e76c85ad048d1c7631c91f5266a476a1c7c341071e0f1a1f2c64713690c8638e92828487090c3c740718682429c86183e513be224c190807093bf060406f49cda3e619b24dbc343136d11562d6809508aa12a470742258686097c77682251b49272e312862913c11ace3598bd0938f0d04853496f8c8e09944b749b99f3a2f420c3cff9030d26de1228dd6936b469407292328e3b16dc38e46ff86821bfa4cbc4bb190d25be2c1933889273644169411b8fba169c249811a80a312b403a832100a120e67bf83388e7b029c18084350afd0d5e9618c9d01510d162da824518b21cf469442cf80c60b3a093c1270bea10ec00642ad9fae013a093c5f5001a16b404e812701a220e415683f309be136427287cd12bd01ce23181d900e5049e1a28edd024e019452f82450a7a0d5a1a2d14121c6041c52f8d29054e1a62156c5f5001a16b4325809d10720d148298a5f11ca0ab415881e6868b03441a249538496086c81b4883a4ce145a039c5ad08de16848348073197521ee0c083ca9073027410085f5001a16b441c90530a7204347928621103e0984921919b272d20e604e82010bea00342d6810d1e4a189441c84a9132d20e62d68523036a118c0c6c18d0b41205e0c087dc8c2731342af8cd48bfb20e485145f58cf6200c04e45df8b6e1c9a0eac81f03a90e7688182b100450d260c28019217508364a98cd283fb19ec1068c9d073a10340fe840a813b034404e423f8202177c1a48d2882f711542d2409d813a0034309817b0bea18d404e864f0f9a1eec399800d1f46471c11580f9020217f4280819d22ee3cc4529410185521dbc1fb805f11ca04044c0823e8bfb1f3431a864f0f761ccc3d787231d8625bc4dc45f58c6a193c3dd87330f5e3b0c2fa86350c9e1eec39987af1d8616b440b82a910f61404441930107aa0c0c2fe93890edd21ee15a8ab110fa21ec67093011e9e33348bb48178c6a193c3dd87330f5e3b0c40b8501110633849808f4f0a0a0c2c2db8f9b1465220e5548457097642d421785050a7238ec5564817956233847a785050b6e3e6c25a45f5939a276c9808f4f08060c2c2db89d7263a26d20bdc09d0bea1f3440b817b001a3eec3d887bb0e361ccc44189b7246a06741158f4507e926de1a88355066208ac4bb48838c26027400685011486279c22b84bb09ee14e428289f282f7003451e8883031605ea40bc09d0f9a00344ef89b7102e3eec91a87bb04561ccc51445f58c260274006862f1396193c3d78ec30a02279429c85f492df20444e3840312dd28a6472897681ef3d3c07b8ce08c271e7c3094a258a5a3202506c2a903cd254e15881008c27027400684ab22a219dc4fb85ad1f761ebc3dd8ec30eae1ccc3098a0d0c0e254a506c00d095645444fb85ad0b063eec3dd87330f5e1d5c761867712a5184e7dd87bb0e661ebc76184ab0cee027400685ad0f9a33cc3098d1e92a728344a98a3e941b289426c8a0c944b29443098a40941b28343098a5314ae3cd45284a0d9486291c79a8a4093ef12ec0fb49c58b06181a4a9c613149d14c62c4853088370a8c054409da032034453889c5083619fc85c8fbb0f5e3b0c3db86930f621c6c31782d314922a348ab809d12a5271633f862f0f9a237e88e82d288370fac33f90b901a23eec3db86930f621e2c3bd841b138a271c29785450b76237c945441b9f761ec43bd862f0f9a0b4c4ed852f083615124fac5b72639062e22b81710ada18940c549f39f761ebc76185f50f9a292c71d8a4693cf27943e689af1485279654c89af897610be21790bd0b6e408a2facaa115322a7471d84bb2755177e154931d0bbe079a04ecfc1192a126c28285f5013a19b2368c3470da125de8538f370edd25d629c8d5492df3e8c199884d21964c041ea8ce11e0e171c0e4920d2731251e195858326ed))) (q (q (ReplayFast.packedGroup 6 0x9a61218d4484c734d4121ccf70791088e1cf8eb304de09ac80f41ff876e03441cf8eb304de09ac12683cf044607fc51d4223876a0e7c17e80211f5e0fe41db80d112d63acc1f5826f04ea09ac13b82c9111e098c03dc07b0282223a0ffcae520220c94169824315d504ee1cf8eb3076e09bc13a826b04ee09340688ad915be2a6c85c8add0276088c0ff42639a7e08ec6a242579fce0b4a0ffd12f0e0d04ee2fa8ad91d660fac126826905fe3eec3db87750f1e0b4c12b8add0b82391c63d8e2d047637b203dcc1b1b3e36bc11d8da8809f013c03d8c17087a306203dc43f0882370a027cdbd182a110c6df4043876a07fc09d804306de098a021c13b05160c6c1da81ff009e39941da8043051601ec72b843d06360ed40ff804f04e20dc403dc3b500f504ee09d8043076a0c6c0ff804f0fed0c6638a8702808707fc1da831b0086013e13181df0632216a021c04f008607fc1da8c13051636da027c043076a013c1958c430277451409d432b809e0caa1b7c8410ae10cae14583b51cae01ee24a826303be4514699404f809e010c1da831b0656104c1b7807b04e709cc145827104fa37747018f771ce109ce627854d189a09cc613407b809e04e40c783eb26d21cfc376807a86e309f42ae436f9dbe15249b4873b0e8e11ec209851f0b16113209dc1ff076a12548768d32809f010c1b783b5188a0a2c72f404382720ed40ff8371009e1a8437683eb031e01ec09c83b503fe010c1b8804f0d3a1aa40c7910902760e2c24c8d3300be32ba1c5c1ff076a36e209dc18f02720ed40ff804306e2013c34e86a9221204ec6d88caf092a017c699413b83fe0ed409d8da104e636da021c04303fe0ed48764371816a02e46d9436f876a01942488d3303be098a194cb2f0bea2c8a18cc06101362232163c2c7068249bc1ef820c858f0e7c1ef8329058e102418c839f068249bc4fe900121ce0abc25c83710b420dbc443846f01860e421b8c9e70b360e42194c37106520c641a0926f21ce0abc25c838b24ce20fc1c8c5ad1c1d0e2e1cf909f07be39bc139838b07223b9a1b8c371080e3f9a1c8c319073e27f4800836f06290dc6282832906320e7c4fe900121ce0abc25c83df081a198c1b785a113ce383a1b7c6250c3e13dc77a43198cf6439c2cc866484af19e42b14251a63a2e2a110c2990552095a0f3c31922e906de1108b8d03ce28041f980d1036d079e0f3825116fd0d4e283801284a308845c68fbb0f5e3b0c3d882511e7e141441a84850f9a299c2da87bb0e661e2c46d92350a0208c45bb84bb217a42d476c80131712111c59d850f0a5e16541f883ef03d6059a128c221031e2e3404e87cd14ce18bc2eb825085371a641528a5e84432dfc1a98b3b211a373455f8b050666088447f88490c422e1481f8a67046a437c3c0872122d6130a110c29b14020d4c59d908d157e373458283330442263c8ab87190e461e9c00943538ce60d4c8c68b0486a70a6c5008353131e48a40f3435386a60ccc0f34353853628043398b7f11c23b2c533850116ee12ec7988fc701f207dc55f835317110a6e339880316fd094e08f87a71e321c94282872f0ed508865bf8221160a0f5459d867510060a6c5c48b7f04422c141ea8b3b211a2afc1298a6706662384500835301fe263c183c3b9104d0a6e1108b0507aa4cf459d425384422c141ea825284430f3c1d38645071e0d0432288e10752319c1e282211fd9096e31d836f1b963ca2129c3cf06e62cea0f3c0d1157d06de317864f0f62079c0db8b8483cf18bc32787b116fe2afc3e68a6711c2094c29c807703ce08ac2be80f9138e3c8c77e88a521c5094e3178b7f04a344745c441b796fe2afc3e68a670f16152429681b70fc62e246d5859104560e420dbcb7f0a5a2afc3e68a670ef606dc0f3c07707ed03868918b8680270c1c0098b66802f0edc070401383ce2dac0098a5d046a005c9508afa802f0d042bb401383ce2dac00b8b310d8a2dac57d8a9316de0dcc1e7801281c3161c12d401386660ad40098b690b96452429688c7118619ac6e792030f8e1f243d2872508320dc41b780e104a2094c14d87051f1e1a0c99282390a81005e0f38b6b00262da42e591490a5a231c46186c515f60f5419983bf1e9e480c11882390f8e1c6c3d28f1f09d6036c20c80168d8b004c8a48b6906821b145b792890c9d1b16009914916d214b488a8645074e2db436287cb0b6a176a362c3410b96428c92683cf0f1a319c3be93ac8aef004c5b4852d1b562dbc88a8645074e09245b641e7802645245b4852d0aee2dbc3e68a5d03ce4e2480145778aee2cc40f385ab222a19c42c38afb07aa1b1452e8235077e04bc82046c5a0062bb42b241e78aee2cc40098b6916da17041ae8a5d0d8a0c0c0f385f3138e1e5c1e78e0686bb18141ae46c580262da42e0876f04560efc9968afb0baf0f3c4e3457780262da42bb8b6f0cea0edc98c8b6d22ea08ac11a8a5d0972079c3b745778bea1f3425c8a5c80271b1400992b11661004e362801312ce2bea009c5d716da2d9c2bb85b70a92231c4618013060f034455a40139e9e1f3c39987c90e4a1f1c38d83d5077e0ccc78f90cb07de0fc411882391e0e3bec0dd8d7501ae0c1c36580130d011b162eb85770b6e2dbc1f982650c8e1c9c1e78c608baf2d9c2bb85b70bae2dac3628b6f0c5e) (ReplayFast.packedGroup 6 0x6f40dd8df705ee34da018c0c11972000c3118629011a00b40158dc91a0a03a46444019801e368400186270c46024409c8143006234da002c00f1b420bf46fe8095003234dc6ff8005071500a60cd803a800b13240024019800602440778341026d003e00186270c4602440638c27001e023404a8093118a37c404888a11972031c6138391191e1a7435480030c4618a47e58d3b056a23cc6e4400f827200c440d40098006189c311862905723df46f740039bfe0024613806d1972030c6d0814d05fa37f40628df1006601341c880ab012202341e48df908ea006470282e10bde4e0c00793d50e9a34dc0018027005204b439a88f71a0a37246fb81b901ca0e1c6bd8e1109e603ca00cc06d197237fc0048c27018636840a683911fa20bf46fe83c91bf211d40368cb91bfe002461380c31b4205340628df1009a02ac35086a50dda1d4c4068e030bda00640408df680330254046921f202e47142ac84f3003101b60468095009a024c0368da1118a37c40048c27072201bc7e582b5057a0ae46e4821b1bdd02262398dfa80df00246138dff012204e440d814b059101b60048c27004a37fc02683910f261a7435286a90ea60e4417e8dfd015602440bb806b0942341423983708077093c682400980120f246fc400985fa37f423a80c71b42030465c8dff009a0e4404883810ea21d3c7c787470d5205dc682806d001210b42648d3702b200ea036c0c11972031c6d081771a0a02ac048806b00da063c0c984e3091e35ea036c0ab012205dc0358c9706f9013670083c91bf2045c65c804d1b42031c1d4404d80ae00e417e8dfd08ee0e44055804d00da0bf46fe84770112309c0648df105be0b6c6fb8def07721d3c3a386a900de37ec20984ff06dd01be05580930b3a34ec6e490a5056a0f04203806e81130bf46fe8477072202ac044802507221a7c1ed406d9c0a01b46f880c9184e03346d0803907220bf46fe809105960ffc3d687510d3e323c09c81470d9d0ffe0368df1019a36840648c2705fa37f423b839101561714044839101223e3c34f8431191e34dc09c8147828e0b22165cda100ae0bf46fe8477072202ac026c04d1fe501b602b803905fa37f423b839101560b842f7938307fe1d3c3a68da10d52048476780c71bee35ec613802500d9045e1e48df9007238041c882fd1bfa03140618df11b42118c6fd805d022e381417085ef07fd045e7008dfb00ba030c6d081bf018a37c40608c2700720bf46fe8391022e37bc16d868d08de0ffa08bcdfb0182309c17e8dfd0922045c165821a822f309c08b8dc889230bf46fe8477072202ac34d86a50e721d4c7ef84a708df15242f6859a8813118c65c4407832635ea1edc7931bfd0f2604a843487730e4417e8dfd015612821d4cc27004a0bf46fe84771b060e4617e8dfd012a37fc21e838b886a37e21becd0506e3093c6fd436f878235ea195c4411c061f4c6fc424f831e064c6bd80e7049d0c967e58d3b056a0ae46e48ac91bdd0c6e0a68dfe80db01b415c82ff878237ba17ec0910126023448a42c98076341215bc077277a126c3a5412fa3ee04bc1df429f8c7e0f542e091bc84c7061415482628307060c25f891c84eb2e4499f427182423fca11dc1bd0e69088e138823b16be088c5138923177a1e7c5e4829f16520f5431d85fd04ea2f1a14fcbbd04e21e7c5e4829f178e0adc14c87db0aad0ade138879f0f2a0d042da823b16be088c1e29211204a0f2c1e78f81056e0d5c8f98075207a46f215bc22312090a7e1388223144e248c13ac18b11d509c690d8223144e2a2c11d8b5f17920c2c0688ae5177a24bc969870d0e5e475a131cf891985088e111823b16be248c13183cf07aa2ca41a083c5177a09be52f8269854a0ac415f4263a436098c545823b16be2f2418583ef0e563b0c1348bb11746141c4e642698db631ba131c07704762d7c49182631dfa0fdc181822b23ee01c45944263977a2f245e391f30bf9090e104829e8477406411d4109a1461f2c3498dcf255a042431e423b8cfe2f1c0688bbd125e2a2c11d8b2915ca2e8c1218bb1217216243ca85e10c923e646f642438c8212cc95b40438636010c48a8bcc84770e7c1ef840f042d088e0688ae4827b2834853830107b504ee31c85bb2475021e1b28139023e021c21c8d5f051a3b940ad8c5f1b7e051c68a4087887204e46af8ee502b64d546e08d19028e318a03dc62f01a201ec137827504d609dc126864f0f6e1dd404383a506ee0df409e878f05a604ec55581f30b6e17041118ab082770344317864f0f6e1dd43c782d30276258c0f985b70b8225a4111c5ab0cee182209dc0d10c5e193c3db87750f1e0b4c09d86c30c5e193c3dd8733138e28d42248fa915b904f60688aad12ca04ec56c80d1155a18bc32787bb0e6604f406881ff8c5e237a09ec9c7146e11247d48ae28277078451781e905923da45f28c56810f18bc32787af0e4609347598087153a2ab478383310d79021e0068eb30c5e193c3d787231d86093404385ab024e2aac54d8f4f1e0e16dc19885a30a7a1f12043c12715562a6c2018adc80f70e7c03d85f5027501ee06883b7044628ec0ff839f076a25ac75983eb04de09d41358277111e021c03d823a810f3acc51d808712d60fac7b88243027a08ea121cd031a120adc685423b84c609a411d82431a7d)) (q (ReplayFast.packedGroup 6 0x18442f802b878245c200ccd371bf200c46fd80051a0a000c6138027005600b400c9324805b309c6fc84411bfd00ae69b8d471bf1006639f87431de61a945fa9256800f0064003850503c2148a014c43d1bfd0096030800105b202a42468e0505da0b9c17f8df68033009400381bf000600640f880af00d1006637486a908d2001400c8d04804b0014682819b00d1001e0188dfb1c02001c23d804a800f3804003802500d637f2012c02b1c0a37fc003832b184e00b40148df7037a38040f080311bf6017400280011da605ac0ee9045197637e46f78cb700721aec7018717050a0a2c6e488f51be1001e0158e05005237dc0de8dff1c0200c46fd805d000a34140008025184e009c05a879300661a8465b86ed000e32ea012c02b1c0a00a46fb802d009a009416f806f1be101367008039009500b670081e1000a02f405780bb1bfa32e46f8805f00fa07740b591aa804b38040158e05093200a46fb81bd006237ec02e80051a0a000435a86bb0e6a1aa438b86e7004a32e402f802d031e06445448d7b056a076405482f5203637c2016c1bd006237ec02e80031ec500960de80051a0a000c0cd80251a2e003c0f782b51be20fac041402b805237dc0de8dff1c0200c46fd805d000a341400185b705da013465c802b015e066c0168033208a37e401c84131ec2425c13986e7001e37c2019c033010100b66ff8e01005a309c220804a805b013465c80051a0a066c05780291bee0bb40de8e01006237ec02e90451bf200e435a8e030d520a140168d16809b3804026806b00d902067a38792809b00a46fb82ed1c0241146fc8039009a01b62348dfc809b00c46fd805d017a01349bc40299c0201b40148c271c06077c000848b117637bc0188285051637246f880811c0a17ec18085e7278e1cda040c215006237ec0028d050b1a3504034c469197100a60368dff005211047688df8805302d40028d05004e38040ef800100da122c45d8def1bfe1e4c34e86a908d232e40cd8069079a0aec0148df080db37fc0028d051bfa009405e8cb900da309c01384430f261a94026c753009901b6036806f8516380a036c1e1004a32e47008dfd00d6000402f885f1c0a37c42f7860f036d01ae6ff843d009741146fc403b8f5604b43894025800a34140cd80248063102422e80051a0a0684012402d9b920af46f88e03000a341401580030516309c0569042804b0094016402984fe380a012c025050a380a012ce03005a37240028d05005203646bd806101ae34dc6fe80b30056000c000828b00a637c40ae82bd1f7a36843578d7d01e21c5c04281bf1bee0c44700885f004900b661380051a0a37f4059802b0006410a014cdfd01660014682802b00063f32012c5ef1c0900660bb8cb8801f02ec7ff4009a08e012a003c0051a0a000c0ee81d303b234dc6d08d7b032215aa002cdff000600040038df9007200246fe84691972015c0128dfb08f6003c00c8c27191e02b4002869b0d42131426480290dda380469b848b0a3607746d0898315c235ec03080a91ff20b6411d8df68033003c0038df9001237f46ff80191a6e1324009400f800e37e40128dfb08f600246fe84691972015c01c8dff0882309c70180191da63bdc69b84c9001d0096004845d1bf900260038df91bfe10f40048c270172009405c8fb51bfd00266fc8dff087a00b400940079bfe00040038c2700a6056469b80351da237f40188012800f001c7688dfc800f01ac65c803b000637fc2218c8f0d4a1d4c35086ed0d3a1aa40568009094211dc23c84731c0238146fd8cfd00ca0c946bd8df115c2001c6d0406b9bfe000c2348dfd00da309c05c8443055a01aa036c00908d200ec02f802300022a2477b83450a460cfc878403b9bfe000c0008021003a035407280e71a6e35ec0e0803b197200d409186d30ea601ac6138fed00a501ae2348dfd1bfe02e4221804c8077039469b80e71af6070407580e901aa37fc001803502461b3477986eb0d422b846d08ef7184e323c2218dfd1c06122421b402580761d42004c025197211a4000800900da309a004c025197206ac6d081a91af606e4001818f1bfa02f40f886eb0d3e00247e8404d88c602242504009801237f2012c18f00de309c0408da1004a37f4004804c804b02046d0806f184e37fc0c78025015a119c0358edb0d5a38043768d5c810301bc0c781a51af602040ab8d3681031b646138025015a402a037c00100db0434029404d817a000c0128f848077309c0018fe0806b131c8228e00806300d42218e03184e0a1414587d31dee37246f88e051b4202fc23c82e10bde06ec0718cb908c6153c02e8dfa805b132401481591a6d00a626284c91c02403c69b401982b23b4a002c4410009003e6d08d37037602bc001816f050a0a2c6e48df1005a34ec15e86ab0d4e1f04366812d05b603746fb836f1bdd00169d28c8e80070014001881b184d000e09c8002800b04e40028da1039e04d44e58f948013110c6ff400788f211dc7028cff1c01001609c831b184e000e029800180da32e417e80010186148a000cdff000a309c0608cb9019237c4001800f1b4200ec1c882fd1bfa02ac0488019032600a46bd8dfb001211cc35883c30002001c0b38dee80330014613803105fa37f400c800f1b42000c01d93570dd21aa40028c27018232e4055806a8077) (ReplayFast.packedGroup 6 0xe9c322802d068209244b3898a800700b429780d1004a064c3fc87f5129208d40cd897b000625b488a81b70b760d720cdc0d1004a00b411a81930cea0edc958898b033645d40db419ba662064e4c887f90fea486c0db80cd9f7616ec94587b70e4e0f8416f8693019a17c20c8c35b0225060e31a9276801f06f400741778a7a1bfa0b7c2c7227905ae29d8b7282cf091419f414780622baa00ac5dd002904d609c81e48267018c2b741239ae215d208bc61b082103ce04c836281e3459c3ff40ef8b5e10ca075c5390b2d03a6246837481c70b1c17840dd900600b206cd26f2052488206acb3d061629a2066c0bf08ee09c2016d21b015600b457f40ab81aa036405589fb01aa141463740ab81aa14140668b35211a063c06e87df192a02aa06ec0d501b30d4c5b840d5819a2cd406a836507e62e040db80d90e323b0c93e933d16f903660668b35211a2ae44fd836507e62e044689157060e262206ac0cd05822cd2066c02d07e62e04066802b16f5033601683f3170219cc57f81b715fa0a7a016cdcd170206dc317864f0f761ccc3d78ec3068200b406683cf07be1c9c6e290a3166a16dc5bd8b7d07ba0fba016c1b70c5e193c3d78ec30f6e1a4c46588d1119e27ec2808b7113ee2df42dd90a3249e4a2c01685f0819b234496e83c516e20a64925820d16f903262138dc0818718fc2e080c2818b16dc00240c387aa4bca060c0c1046a0c2c16280c303420d52061c71b0e5a067c22440c1846a1c34387832d0e6208dc1aa40b9863e0f7c1cf867b081502366908e4318ea33a4740808d1b8d02d67fc88cc81670e6c74740af97a21dec3cc87791d8617046e286fd1c76100c99940ad88c213f2055cfc91e6102360cd8bfa81132b5c50c9157163900b623b82df017e09c2013c0d1004b00944ae802712d2258c01589651136257a015c6430c1900a62e083fd0e5217c2012c96b004a258a013c5b10fd619dc2558963004a25ac55e93590b0e1b82012c64b004a00a4012864b1526009c4b282d30a5e00b44b48dab0456251a012c64b004a192c015802d263225a2016c127005a192c012802b058e00b632582d3005219ec2dd839f215100a6014896a804f0b4c297896b1526441c3d887af0f163b0c2e58026804b25ac012895b0bea00b41cf8246805b25ac012808512b500964a2896b005a3eec3db8693004a486c9418968805725ac4ad802b0e4e3eec2db87af263a3b0c4b2921b1b8a25a2012cfbb0f761ccc31787e90fce25142d6802512c214048678e7912d2483c18591170892171c2e483d9045d0096317921b006200949394085858e17d2041c08308fa121474540839d0e11fc74d408186a62de203ec0d1158101ee1a083b080df0aac908406da0c60a94011406b830a16ec2ab93110532111c29383ca80d316d415b404da68a4a44099404b81a22a8201ad04f193d00ce16382d2806321fc019803100962b545b28fbb0f5e1d5c56e8035024d012e0c180df135d00d65658abf0c5e3cd4571834104ca191c5658b650c9a4b7c3d7403396ca12d425d8f2d0f621dec43f8add23161b0c04e82d312ea2b8a018c62f05a6447456e402d87d600a2015c3cf07aa271c4ac4029801a0d94169862f1f761ec43db87af0ef61e2c3ba8ec312c61514297802912ca172c3c7912d23ea154485587f10902104c273844a80530b4c01489451f761ec43bd89630a8a14bc25189691f761ec4169878b0052258c297858314c2184416940299f761ec43bd82d3005600a42a28962805714bc4b14029801a3eec3d78ec30f621e2c16980290b6e009a014c2b5001a0d047dd87b70eea1ec43c5836505a6256c01483cf07ae0f1414c802b12ca172c3c792a708421b2411e402b8c8e09943ec40299f761ebc761862f05a6428c39389690b960c8c4b2858304ca182c7688578804f20d42c883cf128100962d683cf004a25641ea8ed912b500961a0801912d612ec48e842f24b2187c29c929f00f60e5200cc5ad116500262838b48800f18c42a18552800b0f548de4003a1ee18ec19987190d7e1c8c30e83bf23ee355c9548f0705d60c240e484cb090a1442000c001184e006476884351bfa11c46ff8443001100067018dff0032001c6d0800100a6057469b8035000a341406b80311bf600946fe847300ba000c3e98285051638146e48df105c202fc2f78f791f4207240e38def1c0237dc24a88d2804b3b4400cc025003237e40038da1006237ec0018dff004e00a40ae8c27088213849924029800e3b946d04027804e001c6d08dff004a00646fc815d184e110400940259bf237fc2628e01000e368400c81cf006237ec23d851b1bfa10f40048025184d009e4e58028801300146828003004e02e40044029800a130a012c00502ba279409a40199bf234dc6a380191a6e00c46fd8df9005a4c9401586cb0e8e325c0148e0109de35ec0038da1039a07240028d0501ae00c46fd847b00ba000c6ff843d1bfa380c1458469004a37c46c78cb8805337e40188dfb1a6e00b499280071b42146c0148dfc805700c46fd8df91a6e104c23d8019000a341406b803900ba000c1b580dd273638046bd8df71c060a146e4802f005611343a48683042a0bfa015c00100c2217c018802a805b001468280d7006237ec209847b0006000439d873f0e8e3bcc226836b01ba4e6c7008d7b1bee)))) (q (q (q (ReplayFast.packedGroup 6 0x8bc460921b1262015402e805700b642b438487710b2627dc494423783e208dc41841f1848e017402c81f10e121d8c1398271120d09ce0f887090ee2091c02e805b243624c42c983af125107c6123827310a6015c02d891918e607c2139c24700aa016402b805b00ee246413a890704e61da43bf90a112520aa41fb902719450a1e4fa876684eb01dc02a81851e2a420c18b8c8b03f2114c20d4273848e016402e827189e223e2127c54d194d08ee02b805b047509260688858848f19cc765822f116616c43398fe71006017402b805b108e22bc48b8911215a43242c9423d9802161c48b423ba15a4b14224422f802e08ba11bc501120d08be33f89290cf603444408ecb10a6246410ac05700b631b20f8c0d1110105c615485af0ada05c481685a483cf0344553413d867604f20f2c5b11f6d026e03180650132026c82a41d9804623946f041178b1222d201ac7d714ae00d2055ccdf0de100d6601814d1a5d00a643b90f6802f0edc00b401d88721e0a00bc6750cc2161c0688035074602ac54d801d006a0e8c0558017152e2a54213802903ca1d7a055c035022e009400e8017015607641e7840e83b31acc56240ab806a045c01281d90156007433a80170b821974316840f079e26e433541d9802e00d408b802503ce141438e81f105a506667498ed71d49045e00e811703b2047c00e80170b8219d432d81991fce16ca0ecc0170b8200d433a865d0c5a188c43186b313720f3c3348505078a0f1c205840d05de073448a90d0822f04e401a801703b2196c1d18ac5022e00b2101c139022f047c101401d81a2007408b8035002e076432d83a31542009408f81b70407109c26d84391abe4d1468a4117806a034456540358cea19842c38117006a005c32d8439005a2e6c2138985003a269a08bc03503b20e8c08b932f0fda30e452541178666005c29681d9239e0d4201ac01703b200d408b8a4917a1045e01a801d0bda0d2c08b8505015608541018b8f0e8a140450342038cea196c21c865d0c4213dc22e87f700a6080c46c42158cea007408b80350bda02ac32d84390a0a005c32e86210a0e109c4c2899b26d6434208bc117002e38ec3e3871b006a00744c991570e8a281a08bc0171c761f243be875b006a17042f686750cba18b432d843901560a74213824d082a185c26b8e491cb21cdc72a4035802e00d422881e50df900d632d8439003a005c1d1802d12e6265458540178cea00747658016803b4d747e040178e8a00d40ec865b074610e400e81e127664d7400b8b97163e286c4d181170059005e61c8a6d148e270c00b8a63022f047c2e78486803b19d432e8621098600d41a587450226007408b41f183ce19d41d1820b13061d1432e861f0cb6198480c831508aa0a2c2b3403581a2196c0cc80351575066633a865d0c42130c1d1904f20a207740f340358cb607c41d18a9d0cea197431084c30e8a275c4388827004a044c08f84db01ce40646938361033200d20f8c65b03df034456341e7841619d429241e58a0a126c86841d981f219d44d641a98c8e0ce20c8c10f001a2a4c33d81a925da082c10383f9080212a4068802d0a4212540c884c30c52337c1e341a9801a0b04068800d0cf607642948401035219947a485211526043c2d883f3208a47e40c8cf711dee064443687830ec2222413b860104260c620c8d03b032107669ae800c83530ed4006410f821e06a40e781d314e20e320e9c00309ba004a0e7c537057d06a6087802d09b212dc5cc889f1fb614dc59f8b9b24f629aa0d0c02d09b22e3a087c1a9021e068431984d9039e44744ff41cf89b2140426a8b7483571f8455b41a1821e068453881a9821e349426c802c834314d4505410f8352043c01684d91731043e04e81a91e6203e425d87d50c5e3eec3d8877b0a7e14ac30c8f3b05a6043c0d08d5509ba26aa0d4ca71097645340d4800d1f761ec43d7878b1d8609d40d58ae9005a3f9425b41ab805a13645cb41a98cf60a1c8f88fc08343027488e88730d862e7a0cfc54505a5066e010801d1fd9064e7c084c2821303441de40af9d0a13346b3402791de005e4a5800312422554015889b12a1000e0168017036e009c4c886710006247c4c64027802e02bc013822b036e000c4c687cd20062522057c0d1246a009200bc027002e26442f6802d1f761eec39987cd1292201491a822b002e2644001898d010a0d044bb897a802f005c05783a312d902be1b280170cea000c4c683b72562262c05789490b5e0c7c0f3802c815f005c958898b211a009419987a30059005e4bd801707aa034401287f90fea00b49188109015e262a084c97b01a2009400b83d5005a48c44a481090606000c4c6931d15da1dba084c003131a18ec14f800513ea262a00bc01712920344012896d06821914001898d005a0e9c11a8249131614e42c292a2802f000c9ad898c8007064c2c5802d0006066c1f592b1002e0dcc4c587e3036e0f3c31b81088337064c3fa87f901a20094016852f12f6066c11c8231033e06dc06d8dcd12d9036e2dd83d5250e0ccc31d87c70f9e1c6c3c587a50e663c7c2c7841901b60fc40ce8684833f066c115897b000600b40c99115064615944b685b707aa18ec6e78299268d066e4bd800301a200940c9819b036e44542b28f5f12d9066e0c9897b01a200942dd83bf12da) (ReplayFast.packedGroup 6 0x3d3430a86f721463dba07dcee301a903961f78b3c81bf00b4068864702de15240db8265212600041e780df154a08a451840df801606dc3e69235149e18bc393920f1f9e350a046c08d036e1f3432581390cf60b1c1cf811704ca03940b480de81cb29942dd90a881bf16d4704408d8876037c09c80e5011a03447dd87b10f160b4c297858301f62984308408d81ca023406f8139046a160c07d8fbb0f621e2c5328a610b9903967dd87af1d861ec43c580d101ca0b4c55d91f52156141422390b50026141c55b40e59f761ec404682350cee3b2c7818a64811b19dc0688fbb0f62247c04640df81a208ac21d808d0f6208ba046c77b033e1514302879f14c9017e02f808c81434e34111408f95aa01fe53d87cd175901760e18eb080b3028c1f1817d1e2d015e51685bb1455015602a85b500ad01560688957135201544c380591362009410b92a112f101662d6805780aa3b644c3405580aa486c4d9405580ae034401289a900aa255c06082bf128501564d48057136201544d0850100d2250a02bc5ad00ae433c4d94057935201644ab830b01a227842f68057004a203c713897904de0d0402b85ad00aa203c1e283cb079e06041f780eb073a20a439585b710a1016602b85ed00aa0344012880f05521a641158829255201c44bc40579a72015690d805713d626c40688025135226cc02a89430182255c4cc863900b21e343e4931100b73e7c3344059801612ec64e80d1135214bc4d98025101e202c969822b047208c41af80db12f23fe408e405781a200944d4921b136601544a180c112ae203c0c540559352486c4d989990c7201541d789b080ab01ac3bf87cb250e428c59b8978806710942158012801707c400587b11f7500468c4834e8017002c7dd81f080170344008800b0e1600cc02b805b10d220cc85690cf10f9004600587af1d86034404782a90b5e00cc0f8864b219e21840a3863304760f3c1ea89c710ad002e10a834b011e015c02d85ad0016254c10d8463198a0a0c660400b8e36085411b800b00aa023c008803d85623ce2005c055011e004415880230666002c03f805900ba03e408380e701ca0d5406f8f711f66488c2318d73014230346c281410079037e02a808f0562008c073810500660fac0f8864b00b2015c18b8ca50b3a167c0848cad1ff6335c3b3837f21de093c65040118666186402a801101be118c64580e70046091c12440df811e015402c805d00b6360483480e701bd092613981f080230044231824884e7049c44a424980ba016c6e8834d1a0d004602b805b196a0d34008424783e2023c02a80210da214f41b6839d049a1d9c2db8006846f1ebc761808f00aa1a3c31284bd103e0e742db8177006607c40938f4f1129085601987bb0e661c6c04780551452023c01981f1055216bc115834f0662429c1e783ef06063bf423185df0b49023e04781f1046e0854850423781a208dc492808f03e20b4c3e6879f109508de0f8803300b2016c7dd87b100ae1c2c856884b0eca017411b882b04ea240427888f0846f07c401983eb001a3eec3d883410ef6023c2808901097608dc3b3864710f218aa11bc08f0d8607c2047c08f122108563c687b3045d023e10a921b122d00ce0f880330c9e18bc0f84033811e1ec43c58033217207c448b808520ad00ce0478033046d08ee3358dc50b6e4e3c3b342378f621e2c02e805b0b2607c42fa867f122100ce0f887b10f16023c11b90a104761f340688032847b439c1ef82c705a61f441cb83ad110908ee04787b1046e1e2c85080b903e202144254237858e0854488408f8492023c41d81f10f9a22ba10ac1f100ba016c6d18fba811f085404788bd03e2017402d82370f621ebc3c58ec30b2622dc4e383cf0e4e3714143423783e2193c31988a6842b22bc09381f0811f034442c88af0cee07c410a87cd011e20ea10ac0d110b222bc33b88b7042a481441d422f821e194a0f8c23b045e08dc3f980d1048e20ec42c805b00ae07c407f88d5115d08de117823b046e0fec45e8c910ece228c457889b114d08ee123823b047a0344419423d8476091c11b823d109e09cc1fd87e484e708ec123823d109e07c411b805900ae07a407f81a30dca0cb48ab9115106d08f611d81f1048e08dc02c8057047a1f940f480ff03461b9419691571b9a20da11ec23b048e08dc75e883707763b8c3b383d50d66211a11dc23704e608ec11e829d055637343f742ab846e015c139805b047608f4856802b0ece1c247618402853b015c02d90ad0e221e841dd8ee3052a1d9a11ec29d055608f440042ab80ae016c966429d853a22741fd87ee853b445475e8808847709cc0f8823700b2015c02d81e901fe08ec46a81a30dca0cb48ab8917222a2252139c0d103e208dc139911504e221f40f4823a84e703440f8823710ae09cc01281e9047621f4430811f10ba136c2c38135129d09ce06883bb1dc60fec3b380c310f909c675e802483e307c413881f1053a09cc416429d83e20a744118057045e2064123881100b642b4384876300b201742788820853b07c402b82471022016c79880f911aa2092139c24703e2204411b805700b61604412876718e608d42968c410e1909c60688812848f23bc11bc05d00b6486c498823711f218e4123885304e224a46ea83cf023909c61238853046e01540c54247846e)) (q (ReplayFast.packedGroup 6 0x3de00b80f7176e02745d640f781ee04ac04e8b151422471c07f8fdd133504ae07b8017175e1e7c00b8a7d163a0ccc98c916d176903de068801715ae027456740e181a203841b2809d001a22c44f88b3f1556242c4bf8fed0a7a0ac40958bda81cb14f4010839c81c30d94006809d0c6a0384068864f0f5e1eec761812f13aa140407b8ace81c303441ea84450c6a483c859850503c223a41b2809d0c96287c0a3819d238d037e006938721110376579800d148a0c2c31788970d22036e1e7820c819b21d4344825b090a17540df876d02dd02d603482be80b7077c1f440138b96004a016cbb90b762eea009c5c1177d002e68783f08007000c459800300b60344016801300162a9433180030b5a16d406e82d31462273c2dd80b703d209c2016c00b005a002c54a801300162a943aa830b0b6a28c2016c5ad05a5002e01685b50026002c52782350b5a16c459c81b70b7645b42a283310c2a1ddc14f400b8006002c02dc921036d002e2da80b5107a16b4532852f0b76016c51f83330015016e00183a700b502d61ae80c10b6a16ec2d682bf13fd02362e0835c80b726d4001400ba50e0f541df805b0f8e1f3c11c82310e361ccc9e4800a80b74a1c6e590ca8027005c001c05b002603440168fbb0f621dec001918b05a5000e02d8013005a2a4c7dd87bb0e661ec438d877b246a08ac05a80db0a6e000c046918b0199036e02d8013005a02d406ac10f044d03360598b38816b3eec3d880b51e0627fa05ac7cd016a1adc2808b75119203343cf81b6816b18bc798810f1f761ec43bd80f921b23cf203ec5bb053d004e02d921b07e60b1c90d80130b5a016c068802d013601f44dd850113ee06aa03ec09b07e60d047dd87b10ef600b415490c324224f447c0897510f20122009d21b00b60fcc03e85ad002608040868f2507320e94085862508c6037c0c685228027016c2d681d30cca016c1f9807d00264abc00180b501aa036c02980e101ca1f6483e829706f200d2072c34104be03941bb83c703020752072c38f070624fa070c61f065e03841c4837f127d03861a080d1052e0a4c1bd824b05620f1206dc66507e600b41a0801301a2024c048809501b63b5407086210c3e01243a082b104960394148815f11ae0f1a072c38507120dfc8e88d511cae487c2668e6e81c30d0404a80db01c20f1c1e2818105620752070cfbb0f621dec43c809300920f0478a40db84ca191c29c857a81ab016c1f983410b12096432380df0c560a0c25e8177004502d60fc82050a3a020405a858904ca191c41c40b5868239ac7568e9515a649641bc83c681033bac24b8539087101f602d83f3255e01c2035c403025d016e03e80b51406016c59e921b036e00b404080d5030a098c8699083171603e40f0806b0f1a1e4419687331e3e0fc459b8b0681ab020405a8a0300b62cf45bc85370006004c06a8b0706660f547e940d5816a280c040921b005a06dc473807100d22e2a040c02d016a280c15f85ad075e29a402d8b3d243606dc01682351c4e2c1c5bc80d50026020425980db0c8e039413283a50fb206a41e785b705e502d614e8a69243606dc05a85b70b76094407040b5805a0a745348221160e0d0490d81b711ce14045bc84bb193a062c7658013171618e414f92d304560d7c0c38ff900da46c40c480b4853f1e343e488be84430884534829da436016c0db8b3d018200b2110c05b167a239c01683d5245218ec02a82210b6a0a741228fec8443486c11081b6853b18ec02d8b3d243606dc1688303053e00143aa82230b6e4e345c5405ba43606dc80c8a69211a2b0414e8a030a022de433d8fe7005a2e2c00982350b7614bc31c92d30f1a1f2402d858e8087010c363429d8cf6037206dc639005a06dc471822301c238ec296875f0f8e1f243e584290ef61e943be86d70d26437c19a833703e617cc11c82dd01b50a1e031806520d108561a38f8c83e340fc02a41ef9d463ab42778d9681e340c407840bf972e08541118fbb0f621dec05f918b173d02fe05f81ef042a088c7dd87bb0e6607c45a080d1158e0d040b48976842b37340f7c0bf0b6a049c4598222825f3d3c670848507aa0ccc39987210d2e0fbc1f890e91e0e02ec0df8214817f07bc5368b970f9a088c3398b9714da07c45a080bf174203044018a08817f2e5c14380d1158e29b411a8587222a2c340978b9f0a5e07c45a090f70e361cb438c8ec30c3a02fa097c67103e22d042d5812e850f2e5c536822301a21f3456341f1802e07bc1118b970bea3eec3d88605017229b205fc8ed19c20f548bb8f4f090a0fbc05d81bf05c208da003c5c10a5a0d947dd80071df219bc8f287270f6e2a7c3ba86930df210549228475017e07c2007c1bd05be003c376808a84eb37cc5aa427384ca443c6174011865a1ecc00840db838613d2005c00b01b5033600580cc8077002c01d426f8016120a127c00b064d09260058f62848f002c90641198016046211dc00b0f1104b6005812c81a7002c06941218016048211bc00b0a2108be0058fc28453002c64142158016477a0f8c00b1ac1070e0058680833f002c33e408b8016022a0b7c00b0d7505060058682822f002c3df40fb80161ef2072c0d10c8e05bc1b281b704ca424c00083cf01f63b8c5608b3d14d200b407282350e5a1cac385871b1d863ac41a7821905c6) (ReplayFast.packedGroup 6 0x5405a8bb4804f08d4023401f8f3217b44848015003e198c013804500ce01dc2318a7d057e012483488e510f603aa024c299254a011e0688ad6808b011c00f8663002a24249de8bb50092460402282af015205f40764045803e198c02393bd176a460402483f714fa2424022928311162d42024c01f0cc617b44848015012601ec134853d068e484c024407ba0523c52023c49b08ba49d42f886fd176a16dc2b48222808b16dc2e080a0804f007c33180150f8e1e64484802714fa0afc10d820d11ca0f3c1e58dc50302088c3ee85b70cd64a0c31d8b5113fa2c72013c01f0cc6242400a807700d22ed41548efd060623942f990c30b6e205a00fc01510062eba00ac07b003e2ebc03d801f24362edc50c8047004e030453e807b003e011458e8089172a190404085af002a242402380271fda3c4415392270b6e46f41df830304560b42040c04700f6007c0228b1d0666486c5db89091432009c00a8bb5175e03042978a7d172a19047f6849d098612c47ac4045a436007c03d8bb7121228640238027002a3fb41a18baf0182011453e407b804e005475e921b00f62c6c4f18673008e2c540608ecb148501ee00a8673008e009c03d800b87aa1c6438d8ec30e5a002c670407b9e3e03e426183bb0c4228e2023c0d1002a007c56b8ebd1532486c013812b1801009e04480d11552005400f8b5107763b8c0af4015802a266c00a8027133e007c4908054804f03440448015004a25f400f805512720304013401f802a01ec0448fbb0f6202043028047129a16d44be862f003e48d411580870f761ccc3db88e512ee176c4ce40478c5e01ec04e8fbb0f620204302801f246a08ac0438fed008e05dc88e8a78808f18bc03d809d1f761ec40408605003e48d41158047010f211416785b506063efc7fa401f803e021c7f691511205021e03d8fbb0f6202043028015010d007e03d8fbb0f6202043028015003e021e4cf879f1299007e03d809d0686007c068921b008a023a040c0d10102486c56a408180f602740688865002a00947f68343010e08ac0458ad10c8e099c1b682a50101022e03d80070139021e03d809d01a2219400a80251fda0d0c7dd87b10ef6437c568864704ce0114040c0d1002a00940448aa9013a3eec3dd8733146649441e78ff680f72844044801501c2038c5a488fd11f6266c7dd87b70f761a4c3998fed042201ec53a921b175a112475a928324a20e9412f81eb03c608bc1768393000101ee0718015133623f4023cfed068601167f68021095e0a940ec93d1032500560018045010e02245ca813516a207a409c80e9176e00545da807b086a011c11185890192109c2dc8e9d0ac2179203dc087008a03a409c8089172a04d45a881e91d92011c21c80c8808f0114043816f01d22edc5d78135002a2ed40448b9516a218e491485fd163a0f3c132864700f50056043804501d2022c2da8089172a04d45a881e9121204e40238095014a3b2400a80810193088c2c480c8808f021c02280890116011c48481018ede0aa408090251e3503a63cf808b810e01145d7813501122d440f4816f01fe29f411a83550e3e1c6c3b9872d21be11241118bb70b0612ac33b8fad1fde181c074845a808f04d40b780ff0456021c0228c31175d011609a816f01fe18bc26f818d032e07a47148cf11ece19440e292eb05be1ec43d787b9066a0cdc37187570d2a054c0aa814f0c02011402381c7034605e436e86df0d9a05040458129083e14348f3419781122d220c6c4df026a05bc07f8089013a3eec3d887b70f721dec371871b0c0a15f43498695276a48241158239031a07a4529879f0b6a2d3c0ed8007169a065c5a5418d82a605540a7818d075605020c6c6ab0dba1e1c0d181c102f105be04380d115ae18bc26f8089155219443dd8733026a07a47b383031f4a2a6456783410112034455483f1079e2b0c0b78677078e2b54139800715a105be04480d115523b2c519844915aa3ea40f285830b6e28945684135826a021c50c862f01a202244f784df0ca21eec39987b113a6038c5088605137e05bc50b9235045616d41a0897703b628520b7c583062504d60438a1909be281450c8a1301c60d94213862f0ca21ec438d80d113a628445128cbf05d6086412a868b0ded021e09a8a0509b6022409c802b1482284c2138e53010e35da09ac16f026a00ac21c8dcd031a48a45848b1709b6109c72986551d29063607f8c85031a48a45848b1711362c6a0c6cb15171e080c5d4416f826a00ac0afc089169619cc8c68b4915e24a647658a52826b37340688ac309b604e454c811f209e04d46a68c850caa35b209ac0d115320224554812b01a22b0c54c811f09b604d477f412b95aa16145678ad101ef26e420140e38112038404e8b14811305bc0af812b0112005c07b8fbb0f5e3b0c3d8878b0682439c071921b053201fc2ab924d175105be0af812b002e03dc04482c714f21f345d5415f82560344044801701ee3eec3d78ec30f621e2c1a0823d01c64934568412b8172022207bc08901ee40045db40f781120b1c5da85bb13fa0b1c1cf85ed0bc21624738408981ee04ac00b8baf01a2057c0b78bb50b6a176c38f808903e105be166815f802e04ac5d78a7d01a22b5c58e867b25423f9c5da412b813a03445678b151422471c07f819d133606841da820b1b69))) (q (q (ReplayFast.packedGroup 6 0x22a400f8126807b27b459f88a90a0200140688aa70f9a29440c585b524362d0c0ed8b44804f0ac408d4015943e421c50e4007950e2a340038a8080230434006cf250732450c3e1862508c600f42d34009824e004400a80d11556000c0068a5515e603840c78635115a3eec7d191c70f5e08cc11680f90eae3cc459f80050012136460e83d109a2040c20f819f0d810036008801515e60384458864b001a14dc3cf8b3f009a04244bf811f1aa208fc2c44015804e004407080d1002a003421d8635007e28d4541864f0f5e1eec761806a807f0f540c7863524e600c44898fbb06660f543d887af0f761c6c76187230e6604bc7a78ce103064c041f885d10ba63bec0e483090491009e0088015001a000c5228b0b09b206b43db8693004e486c59192830b8242242db8dd3163d009e00680dd08762c8a00ac011000600540708b0b01c2225c00684d9035a1ec43b2817101be111c0b9818b09e2001200ac011001a000c0138f2d0f5e3b0c3ab80151616098c0028f35249227d458f4027800614dc25b40158c5e0044068800d07aa193c3d78ec304c6001401380151589009e7d180f50d2100562838f28802300542fa8003096e005400885f51e5a00fc3d78757000a14040138a07183a24ea013c011004d00fe33d85f50c9642241038fe71642498482c8328802317d40018015096e4064008921b0cfe12ec3178f2f0bea192c6f28f3b1c5229141948b210c32128a00ac015229a19ec1058529192a144c28a82431fda03cc48a4015913e00442fa80030cf6082c2948c951fd600fc07c8015238e1364585403f992a07741da9162802b17d46f29088802317d484683eb0006219c54d863524362b74008864d0f6e1ebc3498ec3002a0ad412782cd05a50056846921b0bea2b7433d8015040e498412b40158cf642342fa886b13aa140400284bb03fa3f9c0c8401189b22b12005c501000b00440058005008e2d22005c01700210016068800b159e034400580051532004400a896715a1005600580051532004488a8ad5007e0c2c5198303002a0114126844f0de5011600580051532004488a8ad5074e1acc0088645008900fe00580051532004488a8ad5074e191401f8ad10c6e17042f9879b0f2e1df476181f3225a0934022c3cf18cd00fe4b38010800b011400a82bf01a2002c0028ad5008a28cc185863b018a002c0028ad5008a28cc0618ad10b5a0054099938c803316ec16940058c7600442c38fad1f5216dc18180048017002c00a80111e4a18a433982011a624bb4441400b801600fc58a800b0032004419983d50ce6094c5c7400b802219cc02482350016019c88a80110b02321458b86210a5a130c07c915a80cf01240088673001600fc01580668017002c87b406780922c6c0468b168093011453a8011008f19cc40180148033011c00a80190b160afc4cd4019933a006400840478ffa004400a807710de011c4ce8efd07ee0c0c11591f700e225c2023c011002a21bc4cf8069133501164778010807f3734008d21b0021007e4db8a5e802300fc00f80111f761ec43bd80d105a6462c567403f803e0044317803f176644745d6403f803e18bc01f8015008a00440068fbb0f761ccc3d8871b0ef61ecc0238049175648d411580b28093007c7dd8015008a18bc3d78ec32516428c18183cf02a1011e5a48b4d0b760d0414f404580220114023804914ea0afc00a4049803e00fc3e68b4924f62eaa023c045003e00fc00880d115520b4c93d8a32808b01140688ad4808b01fc00f4011803e0344008808f0022240c00a807100222eb4093801e8023007c0228127002a00fc00f8045008e1f340088a53115601c2008c01f008a011c3e68fbb0f5e3b0c3dd8015002208e4118806b0092290c421800714ee0d040338727079e01ea033c5390c8e0d0431584b104ca3eec3d8877b0c5e063c2db85c70b9215fc20e8003075631f41e7920f0d220c34033407b84e60f1a033cfbb0f5e1d5c3178667216606fc11b824909b204642694049808a007c0238fbb0f761ccc3d8871b0ef601240598014808f007c7dd87af1d86034401f8aa900ce01ec54c884d080616dc023407b80ce034443280710029019e01f80d11552007c7dd87bb0e661edc349862f14660c2c14a927326022b441e78c7d1531011647e801f002a3eec3d787bb1d86019c038804480cf007c7dd87bb0e661edc349803f169229d41859251089249e414a8eb526020f3c1eb83d90cce16dc2e38ba9017a2c54849933b0a7203ec323826506820a246fa857f24ce3b1a024c22b003e00fc0248011246a2d22008c01f002a3e8c91a88fd162a3eec00887b10e1a1cbc38d834f066201c453a8eb121d64942024c22b003e034401f8acf155221948f28ad10a7216b40248fbb0f6e019c1228ffa80cf1a4c56783211465012600f8127162a3e8c5674047a63a2b42022c015162a00fc5a4813d080604bc567403f803e00fc47e8d71024d00fe01f8a5f002900fe068801f008a27f413085f5162a2b3c01f865f0da100fe4fe85f5002a081c5d5867b24c200fa022c347008a007c00a82071f7619ec3d887af233a1e2c76185f5175249345d54045803e0054042820d17520f3c222803fa1722eb2013c67b192600fc02c8fea803f007c90d8bb6803f2ebc00f877b008a14fc2a3852b0456009c0778a7c808b) (ReplayFast.packedGroup 6 0x3ce2024c02d000600340038047096e0a041418c750b6a01d476484351dba105a023c009005a09146b88fec805b3b2c004802d04ca4f0c487800d06be000c2da807501a2001c024804d096e018c03784c1022641b40739391079e41ec02782d708d2011a027c075000e0c0c144845f006a25fa023c26527221524149855b1ff21d8418c8889009e11c4023824680df00249e1802d04ca027c261406393960f94261404d8092002401682652786243c00682b502720e947f68fe9234a0a3c4db8ae9132e3b9c03c810f09821ed2024c009005a099432385492786243c006835f00a605841d28fed1fd21cf48d28001136e265c9518ee720de0574087828b1b1a11c46da8ddb009238c2016c35f278600243258439005a014c1d28fed136e097c08786f51d5217fc2fc855c805b002421c8003056a192c02683a5005a021c3fb404d8b6a000c15a80070c9612dc026879f0b110136001800d01a200747358c7508d23b74674855f02fe41b401a402d8012000c09c83a50b7e11a4309400d801a16d403b8ae7005a45e416a827d04f609fc026402d801a009e152806314bd00360048075001a01840318097013241848fe400d8012243c004800d01b2097c01389270012003490d80d900de097c1e783e725d20014006810f000e009c0048fbb0f5e3b0c3d8878b241e4b7c2738b9924722e6a013d21b001a00240878647000e192c2c485e11d5e004e009802c801b00343108003000e3c9425b843b0c3e002432386210c960a1c7548d65041900362d680850c4a18a425e84c1050e075408584c1001a002412f8625050e12f42d680270a4606d403981ae804f18940fc82050262009c2364085801208942d6843b0136297a040c2650b5a06a203dc4bb000901d680c807b0011003e05d800e800f049c003808501023eec3d8877b246a08ac53880891ae216d416b901f054a207c15180751a9e199429f8bd100da14ac0c38123014a288c2808357000902265388081024e48d411580071ae202147dd87bb0e661ec438d877b06060a6c29f8bd10a5618641a880890246288c05c819d07ea2d6a044c3411ae2439c1e583c527a20f3c7c083ef1aaa2d6a043c5ff0b1102160408169024e3eec3d8877b000e02146b8810110f23c8a040c0d103fe049c0038d710316049c0448007064602040438d710b6a0aa490890251dfa40ac03a818706ce05ea044c08701a202240308063102a17dc0054089810e049c7dd87b10ef6001c1548341242240941e5818b1d7625d443c88b8810f049c003801f9ae2007a040c67b1d96001a03fc4f70009001e00385f500f70e7c1ef840f112501c6798800480d31f7c0024007824e001c06a92af087601a4035ca5f04d205dc12f806f043e08742d488b924b205ac14191ac800f02747dd87b10ef60d04038806b000e191c43c8ffc800f02747dd87b10ef6486c8a689f72316001a035c071013a0d0403484e50006001404e8fbb0f5e1d5c7618501137a277c2598f351e7e0cf403589c280e302747dd87b10ef61ebc1a080690c0a000c068802509be1b0c29f918b0a560b4c14389f7000a14044e8860313ad01ae1e78115242901a6028809d00d201ac2d6807122a2026a038c1771fd901ae1158fbb0f621dec2a3406980a202741a0864b00d2001490d83a5021e3aa413291a51dce363427684e91cba3ba4734406980a20274325914d2436265c1d2810f1d510146086800d039d010e021806b0009010e252805100862d62028c051000a12940288b9d0d0e18e40348a8500e201ec33687cf0e660fbc185843b178501ee038891b01b501c60348a8500a200145ce8bc124362f0c18585bb0f3a04ea035c05116b23b6403584671f8101ae0288b59211a3b6403d80678976236405580ac80a301ec510806703d226a40288a85123612ec90d8bc306162e740fb807f17821d54592405181a22b7c1f5807b00a23cc2033c06700f6246c905904d164a486c001834b07d612ec5ce8c9d00fe10d4798806b1d9601c203fc4bb00060e94804816d04460444298407b973a010c5ac863900f60f3c1ea91d1164901ee48d807b0a0a0d24664844719860a645e0921b1baa2f0a03dc91b030a010c5ac80d115be19b43e387cf0e361e2c39983f103c206bc07c8f1f06a22c9430c833123a20f2c14c807b1ff21164736930d178101ee0c28f14808719ec7f3804280e32a149b9805501f22b7c0388b2506663c7c38c8723173a1e9c1e781ec80e3288402a821716b207a425d891b24362f0c03881f7178101c62dd80b680a316d40018a21173a246c1a58501000a12ec64e8665086a01ac0cd810500a234a4038851517c24f3a038cc9d1e360d5c150906280d728845ac89a911b207a426d85190a3a36d4027828d1b8d01a648d805994be0a941228698808719ec02c891b00862f0485c8bc30b763b6410389a900d206140d8846520fd01a61f58069164a000c0028b9d0d0e047c25984db0eb901a69828b5880cf034456f404d8d46000a024c1b9048d011e0dd81b917dd0116280803f926e12cc49a8937127624f419986410ae500f601e867301a22a9c59f803f0b0a02fc0228a5125324634577404591de00f201fc03d0ce63d0c01f802b017d00fe577803d0ce603445538b3f25323b2c528403d968e2cfc32581e7168e00f45388b42807b2d1c01e87cd14a2)) (q (ReplayFast.packedGroup 6 0x940f480610a0a141c00d4061800a19cc68080610b8200ac8c68a9c80c300146e68aa080bf28e40024055800a005c339852100d21492028c3a70009013631b8639017d005e00b8004805300a461c80ff13d101266b18074808f348c52c404583a20fa2021c585000900c62c38004805b0114012402780f61174027402391de0012005c061001500860ef90808037008403a400980da411468a4005800a002200ac1cd1a45004e6a58e61028a050c6238ef71b6500460088bd300ba336a008c06f00c62f52005c065009d001600d8004800f004c292400581a2433c0058027000e0afc2c58005002200540118235005a027402483330c764aa430e91f707aa142428585330a5a0c241828117019900b61ae80430b8202ca011c0050022051c044830b237e141c04b4015800e002c00a82bf00a2008a013ced90016001c15f8015000a0044045805100aa009c0118072804f18143ac803d00b23072011d0cf00d5007e00e852080274bb484040118016004c005805f003e008c0088055000e10ec033802d0966141c02c92db00d60132011c01b0009007e76c801b8b5a002c00940058032001400aced9255d0016002821500360054011401b8042013a002c0050016006c02392f5003e23941e5401f9e2a22ec46e401b801618a41e5922104d2001a002c01d0009002e80c803102fa060400d80270016007c9578f8b100d009e068801b079e1e7c040858b016a001a00dd019255e009c00d8a5e8063406495785b500ee420c14d8edd0366087408383a0800b00c400c80048103051c003809f010a020404c87c90aa902167658077003206cc841851d0982011a040c29b04564b4a03fcc791122304203ec5290a4a3b4c9b6814880f3334471782bd1bb101a628d80cf008201a203ac07b00fd000e211800280df10f4001406d887e000a031c44100050176221800280b3136c0014057884e000a002c4fb0009013e27e80048063114c002402188ae001200ec513000900660c28004802b12fc002400981a200242d68ed9003a14e48298015000e27dc00285010126006401880210086023c7fd823e808708d41ae85b7271a0a64758805d11321c32010c5390b5a414c0108167073a023c2db835c802b002400e867709562712004d21b01a2001c00a8501000a12ec0058009028e010c3c087211e5e437478f806f009e0122021d18b0015002600580150a0200140218097001218e4297853f22fe1de42238ec3219a42d2021c00b0a5e00542808005229a010c537853f11ca1ddc03e4043802a140400284bb229a002c00e8ae91fca015407f8043009f12ec00e8ae9229a32748e4802304560d7c0c34043801614bc00a8501000a12ec00e8ae9229a3f9402a80ff1c6616ec016863901e246142828dba802b024c00180070016005405080570c7214bc29f874b258217f43bc849f05ca3b0c09d86690242140a00ec0030166001c00e804f0016016490d80d1022202b42f08043084e0264016809708a208d428285eb0da901660028501016e1c7400a404f800e02cc02780050a02005400285010a0e114490d8092803b007421c80030f3e02cc0498099013e14042138005031602b42f080438b123a7200ec0b3000e1acc22883cf023a001428080b6801b0074001400b8086002c03c80588017023403180810016001c90d8085001a021c1ea86b30166010c03c84bb01a20b4c914805502ce3f92031c0431d9601e403180050976327403a85050fbe40c40c48d291e3601b203ad21b001a018c00284bb00ea18e40468085000e021c03c845101662ba47f2805503d2276463e40638a020232021c04300260232021c0d124360214031800d010e0b4c0608007800e010a02bc00700ad01560038054816f001c7b540b3800e088a056c0070f290286003882e813f001c499409d800e24b204cc007174d025e0038acc8127001c516408f800e2722046c0071455022e0038ab28113001c5514087800e2d8a042c007179502060038b2c80f3001c4954075800e2e92039c00715f101be0038a9080cf001c52d4063800e2a3a02fc00710a901360038a4c8093001c5974031800e27e2016c00714e5006600389dc802b001c507400da0320344003800d1456004e00382bf00850036003892b031e140476c8005103a019a004c019028d001e90d80091f761edc3498075000e00b4006801313e2270450f830b250618bc14a80150b6e020450d401380123eec3db87750682000c03a80070a020014027804d00262d5c5aa810f007a09d406592d9079e2d4c28280488027013c8a684bb006200247dd87b90d2a1edc3ba83410006001c0098bbf021e2e6c2de8bbb0c8e09945748fe5134e03fc0f4831d2396053a026c009000e1404002804f068200b4541804d1501013e8a689f6809b00247dd8501000a1ebc76187b70eea000c016800714d618cc06592d9214629fc28283cf009309cc3ef4013a29a3eec3dd87330f6e1a4c185925108924a0c1e781e913ee00241a080072516004c88789a4806301d4003802d001a034443589d5155628d4018830b0a024a2c00289f705a5011e27c8004805b0034004802d008e000c00384b70c960124735828504da272c261835907ca10e475484ab0fed01260168003001a00240038047096e09141b280d104d609ec14182810092386483687fb00be) (q (ReplayFast.packedGroup 6 0xc024806900ce006c31180010cca11ac93380868003001403380371da603440018077003602ac0348045000200d40168026800b00ec00284c308720032002c00300920182001c065008610e40018049001a47c403340038986000c02d881e8007000c0248665000a001c2338072800f00dc261862900e2010c21c80210092005c93380070a36012c4018080800b000c0248665098618a403880370042413c019804308720c3c00e8055003e01f40fc8057034e119c290800f2102126451e8011000a0024020804700a230d45ef806f0bde31fc60f400980ba01b40044005807200bc09f8012800701c40218439006e0084827801d00aa007c01880d10092008c03c8a890936117400a8025010a146c03589e7000600ac0168059017e133c00280190052002a012c0d1002a01c40218439004200cc01b804900fa00fc0124015898612f40388037009202ac00a8524807f00fc5e78cf900c61012004c9f30011012e019808880832fb4602813f18ed00060ad800080670a34000401f8512000200ec28300010036068800d000205940d28fc8801b000401d8ef7003e003402584c1003a000401d8ef7003e0034025805300e6005c46e401f80023bdc2608165019e1174233851b0082013c00f804b0cc9000e0418003006602fa015c02b00be01d42778d671c7a384c6718e7b011602c43d440759afe36646c38d79076632aa02fcde91ad6390473f8ce71962385a015c02b1d09007e0f7807f00c6007a02ac277000101465ff8c3b18ee071c114401180220b0a023c04700de307c15e8c36808f30ec15e8c228077010c01e8068806f00dc000402180a2000200fce891d3213bc6ca4005807629ac5cd80c31615000600280550001006e02485248017002c4ed401780f60082002c49b00ce001400b808d00f6029402f8623008e066c0868075003e348c00d4075802e029402b4047812a01041e3402b833213bc6c94019817e126c37e4017802e00ac00c851b040207ec76a80910126018c047819b08ba011c03a409383f6080428d8e5503361174727807509de348c6c4409183f6080428d8e690336117472e807509de348c6c640198056000400c8017011f058c046cdeb00bd006600c8c4900da3b54729401980ba01bc76a8c42802f015400b804900e6001402f8f492102188c00c8056802f0154068806b00e6001402f80ab002e188c1e3405588ce0152045c0af1d410226045808900ba01bc628408b98a639d40318e7c811331540368e76803f012400a801e810f001c00c405b80b612b4033405b819e02540688091040a01cc104908126e601c200bc01700b5021600b907a8103005c81a4005936a001203dc017130101e600b820e8083005c02040778a960012039cabd000901ae00b856080d33c2c0024067a6b20012032c017255d018661e800480af005c75f405591660012029d18d0009013632c80048097195c00240498ce60012022c645000900f632180048077005c01e4039800a000468e8d1b0b0a0a345f3843900c6344a01bc3bb000900be73e8e3f1c2a346c63590131ad1004e0a58bfc801f005c4c085168003001477184391cc201247288063188e39941458e2f006e09e414284630002376472d800f00262a7c0268e4b06020be47338e230bb215343c240139ca239840318c470092399413c82851bb2118c72d800f0146104c000821303360a2c7178365002636cc09b80bb0002352c1b481bb060209bc73340138002084c01c815d02c6352c1b48d0d01ae0c0401781c31cce1bdc0ba400f802e39840318c470092014c1b2800f02ba01141b4400f802e014c1b2847b1cc239940318c47051638bc00082dd0092004c6d980bb001e352c1b484c9180e0fa40eb8d8a801f005c05d847b04260b7401c801302b2178c6868e4b005e04b402581bd0076003c17486ef274205d40fa80fd0481014e0028e611cca018c623828b1c5e00040248a9f0df63bcc9ac801302ba058c6a58d0d09920492026c41305ba012c05d8db302ba058c6a580d31a19012e7aa86f908f62abc11d81bd1a9605746d94037800a39847328063188e161c732828b198e3344717803900920a146ec807904f2000416e82130b864e0421081750066399c2f0858b00960bec1808e231c9600dc1e987008097005c1b2800105ba17a448689811cc6392c1b481cb02ba1ae41f68db280930014730802b009239440318c471cca46ac029828b19a2253c13c82850b3638bc0008dd90766399a024c43900573b8c0024013809200ac00982b2805700ac6d98049188e055c686814b1cc100ae024802b188d01260029359018e04e4029402b829a398200dc0a5012a029c245804880170014339800b0b0e0652005c005002e19cc015918d001600f456580bf158a03dc54b400b800a005c015804d0ce6002c5588aad1556170402b852d0aa21d7c3be85050f363c32005c0050ce600ac8c6804d0016012c5718add00ae14b400d92191e9d006e00d84928017018400286730a02002c03d807100aa02ac00ed127009d002e00283bb14721884005863900ca141400e4065800a19cc290845d00e900760028fed077628e431084c30ce6090c3348f090f8e1f2c24d877b0d2614a455e8f49250617cc0b1801d01520c0c12e828f045609142a38a3480c316ec169801b8b6e16b404d80e51fda) (ReplayFast.packedGroup 0 0x248003000200f40264001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31917 : (runProg 6 (evenMask 217) (s31917,get4 s31917 0) p31917).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h84 h93 h94 h98 h102 h106 h107 h108 h112 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u34 := (R u98 Z1712 98)
  have u97 := (R u106 (R u102 (R u98 Z1743 98) 102) 106)
  have u100 := (R u106 (R u102 (R u98 Z1749 98) 102) 106)
  have u114 := (R u106 (R u102 (R u98 Z1755 98) 102) 106)
  have u66 := (R u106 (R u102 (R u98 Z1756 98) 102) 106)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31917 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4027 u114 114),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u112 Z797 112),(R Z4999 u100 100),(R u112 Z797 112),(R u112 Z797 112)⟩,⟨Z1649,Z6761,Z1649,Z1649⟩,⟨Z2920,(R Z7594 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u7 Z309 7),Z4307,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1010 84),(R Z5299 u114 114),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u7 Z1995 7),Z6886,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3319,(R (R Z7792 u52 52) u108 108),Z3319,Z3319⟩⟩,⟨⟨Z454,Z4635,Z454,Z454⟩,⟨(R u71 Z1175 71),(R Z5449 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z7078 u108 108),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3517⟩,⟨⟨(R u93 Z631 93),Z4833,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1379,(R (R Z5696 u100 100) u114 114),Z1379,Z1379⟩,⟨Z2697,Z7337,Z2697,Z2697⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4087 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z5045 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1768,Z6801,Z1768,Z1768⟩,⟨(R u121 Z2956 121),(R Z7641 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4422 u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1050,Z5324,Z1050,Z1050⟩,⟨(R (R Z2052 u38 38) u48 48),Z6919,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨Z3355,(R Z7837 u108 108),Z3355,Z3355⟩⟩,⟨⟨Z514,Z4703,Z514,Z514⟩,⟨(R u84 Z1220 84),(R Z5495 u114 114),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u112 (R (R Z2501 u108 108) u110 110) 112),(R (R Z7168 u52 52) u108 108),(R u112 (R (R Z2501 u108 108) u110 110) 112),(R u112 (R (R Z2501 u108 108) u110 110) 112)⟩,Z3570⟩,⟨⟨(R u46 Z670 46),Z4881,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1426,(R Z5808 u107 107),Z1426,Z1426⟩,⟨(R Z2766 u125 125),(R Z7413 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3832⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4218 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z888 u20 20),(R Z5213 u107 107),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1827,Z6838,Z1827,Z1827⟩,⟨(R u57 Z3034 57),(R Z7727 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4463,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5361 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u106 (R u98 Z2171 98) 106),(R Z6972 u28 28),(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,Z3412⟩,⟨⟨Z551,Z4748,Z551,Z551⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5620 u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7241,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3649⟩,⟨⟨(R u7 Z716 7),(R Z4931 u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u93 Z1487 93),(R Z5858 u114 114),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u63 Z2830 63),(R Z7472 u52 52),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3875⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4279 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z947 84),(R (R Z5252 u100 100) u114 114),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u102 (R u98 Z1956 98) 102),Z6866,(R u102 (R u98 Z1956 98) 102),(R u102 (R u98 Z1956 98) 102)⟩,⟨(R (R Z3123 u108 108) u122 122),(R (R Z7759 u28 28) u108 108),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4504 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1139 7),Z5408,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2264 u42 42) u48 48),(R Z7020 u52 52),(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3449⟩,⟨⟨Z580,Z4791,Z580,Z580⟩,⟨(R Z1338 u122 122),Z5647,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2646,Z7275,Z2646,Z2646⟩,Z3732⟩,⟨⟨Z758,(R Z4954 u100 100),Z758,Z758⟩,⟨(R u93 Z1581 93),(R Z6738 u28 28),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2872 u127 127),Z7547,(R Z2872 u127 127),(R Z2872 u127 127)⟩,Z3974⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4039,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u112 Z802 112),(R Z5024 u107 107),(R u112 Z802 112),(R u112 Z802 112)⟩,⟨(R Z1653 u94 94),(R Z6769 u28 28),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2926,Z7612,Z2926,Z2926⟩⟩,⟨⟨(R u7 Z316 7),(R Z4323 u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1014 84),Z5304,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u71 Z2010 71),Z6890,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3326,(R Z7821 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u106 Z476 106),Z4644,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1196,(R Z5473 u107 107),Z1196,Z1196⟩,⟨(R u63 Z2415 63),(R Z7116 u52 52),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3527⟩,⟨⟨(R u93 Z641 93),(R (R Z4843 u100 100) u114 114),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1387,(R Z5702 u100 100),Z1387,Z1387⟩,⟨(R (R Z2713 u100 100) u114 114),(R Z7355 u28 28),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3801⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4105,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z859,Z5051,Z859,Z859⟩,⟨Z1779,Z6811,Z1779,Z1779⟩,⟨(R u121 Z2963 121),Z7668,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4436 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u93 Z1058 93),Z5344,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u112 (R u102 Z2058 102) 112),Z6926,(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩,⟨Z3373,(R Z7845 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z519,Z4715,Z519,Z519⟩,⟨(R u84 Z1225 84),Z5501,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u112 (R (R Z2506 u108 108) u110 110) 112),(R Z7192 u28 28),(R u112 (R (R Z2506 u108 108) u110 110) 112),(R u112 (R (R Z2506 u108 108) u110 110) 112)⟩,Z3613⟩,⟨⟨Z683,(R Z4892 u114 114),Z683,Z683⟩,⟨Z1430,(R Z5823 u114 114),Z1430,Z1430⟩,⟨(R Z2771 u125 125),(R Z7432 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3839⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4235,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z901 84),Z5218,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1883,(R (R Z6844 u28 28) u108 108),Z1883,Z1883⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7734 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4481 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1105,(R Z5386 u107 107),Z1105,Z1105⟩,⟨Z2198,Z6985,Z2198,Z2198⟩,Z3422⟩,⟨⟨Z559,(R Z4772 u100 100),Z559,Z559⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5626 u114 114),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2613,(R Z7250 u28 28),Z2613,Z2613⟩,Z3665⟩,⟨⟨(R u7 Z723 7),Z4935,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5866,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R u63 Z2834 63),(R Z7491 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z3883⟩⟩,⟨⟨⟨Z268,(R Z4291 u114 114),Z268,Z268⟩,⟨Z969,(R Z5256 u100 100),Z969,Z969⟩,⟨(R u102 (R u98 Z1963 98) 102),(R Z6872 u52 52),(R u102 (R u98 Z1963 98) 102),(R u102 (R u98 Z1963 98) 102)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7763 u28 28) u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4590 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),Z5413,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u46 Z2299 46),(R (R Z7032 u52 52) u108 108),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3470⟩,⟨⟨(R Z594 u108 108),Z4796,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1358,(R (R Z5675 u100 100) u107 107),Z1358,Z1358⟩,⟨Z2652,(R Z7283 u108 108),Z2652,Z2652⟩,Z3738⟩,⟨⟨Z770,Z4963,Z770,Z770⟩,⟨(R Z1604 u127 127),(R Z6744 u108 108),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2876 u127 127),(R Z7561 u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4055,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z811,(R Z5030 u114 114),Z811,Z811⟩,⟨(R Z1658 u94 94),(R Z6777 u52 52),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2930,(R Z7616 u52 52),Z2930,Z2930⟩⟩,⟨⟨(R u71 Z320 71),(R Z4345 u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1018 84),Z5310,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u71 Z2018 71),Z6895,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3333,Z7826,Z3333,Z3333⟩⟩,⟨⟨(R u106 Z485 106),(R Z4679 u114 114),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R Z1205 u20 20),(R Z5478 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2423 u48 48),(R Z7141 u108 108),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3534⟩,⟨⟨Z653,(R Z4847 u100 100),Z653,Z653⟩,⟨Z1391,(R Z5791 u107 107),Z1391,Z1391⟩,⟨(R (R Z2741 u54 54) u61 61),Z7378,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3809⟩⟩,⟨⟨⟨Z88,Z4115,Z88,Z88⟩,⟨Z873,(R Z5196 u100 100),Z873,Z873⟩,⟨Z1790,Z6824,Z1790,Z1790⟩,⟨(R u57 Z3020 57),(R (R Z7693 u28 28) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4448 u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 Z1067 93),Z5349,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2083,Z6939,Z2083,Z2083⟩,Z3380⟩,⟨⟨(R Z541 u107 107),Z4723,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1235,(R (R Z5589 u100 100) u107 107),Z1235,Z1235⟩,⟨(R u57 Z2515 57),Z7208,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3617⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4899,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u84 Z1434 84),Z5830,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7446 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4246,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z932,(R Z5238 u107 107),Z932,Z932⟩,⟨Z1897,Z6849,Z1897,Z1897⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7749 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4492 u100 100) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1124 u94 94),Z5392,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2212,(R Z6996 u28 28),Z2212,Z2212⟩,Z3428⟩,⟨⟨(R Z570 u28 28),Z4779,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5630,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2634 u52 52),(R (R Z7255 u28 28) u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3691⟩,⟨⟨(R u71 Z739 71),(R Z4943 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1558,Z6716,Z1558,Z1558⟩,⟨(R u63 Z2842 63),Z7506,(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3895⟩⟩,⟨⟨⟨Z287,Z4296,Z287,Z287⟩,⟨(R u84 Z1002 84),(R Z5282 u107 107),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1977,Z6877,Z1977,Z1977⟩,⟨(R u126 Z3301 126),(R (R Z7768 u28 28) u52 52),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4607 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),Z5435,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2321 u61 61),(R Z7043 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3489⟩,⟨⟨(R Z598 u108 108),Z4805,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1364 u28 28),(R (R Z5681 u100 100) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2658,Z7300,Z2658,Z2658⟩,Z3754⟩,⟨⟨(R Z780 u48 48),(R Z4985 u114 114),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6749,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7578 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4071,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z825 1),Z5034,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1677 1),(R Z6789 u108 108),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2946 57),(R (R Z7628 u52 52) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4351,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1023,Z5319,Z1023,Z1023⟩,⟨(R u71 Z2023 71),(R Z6899 u52 52),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3341,(R Z7830 u52 52),Z3341,Z3341⟩⟩,⟨⟨Z497,(R Z4687 u114 114),Z497,Z497⟩,⟨Z1212,Z5484,Z1212,Z1212⟩,⟨(R u112 Z2488 112),(R Z7156 u52 52),(R u112 Z2488 112),(R u112 Z2488 112)⟩,Z3563⟩,⟨⟨(R u46 Z661 46),(R Z4874 u107 107),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R u84 Z1422 84),(R (R Z5803 u107 107) u114 114),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2755,(R Z7394 u108 108),Z2755,Z2755⟩,Z3827⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4196,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z884,Z5204,Z884,Z884⟩,⟨(R (R (R Z1815 u97 97) u100 100) u107 107),Z6834,(R (R (R Z1815 u97 97) u100 100) u107 107),(R (R (R Z1815 u97 97) u100 100) u107 107)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7715,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z341 7),Z4456,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1079,(R (R Z5357 u100 100) u114 114),Z1079,Z1079⟩,⟨(R Z2105 u42 42),(R Z6961 u28 28),(R Z2105 u42 42),(R Z2105 u42 42)⟩,Z3386⟩,⟨⟨Z546,Z4743,Z546,Z546⟩,⟨(R u121 Z1265 121),(R Z5594 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2544 121),Z7220,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3642⟩,⟨⟨(R u7 Z707 7),Z4924,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1439,(R Z5853 u114 114),Z1439,Z1439⟩,⟨Z2826,(R Z7452 u28 28),Z2826,Z2826⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4263,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z942 u20 20),Z5243,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1911,Z6855,Z1911,Z1911⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7753 u28 28),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4500 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1129,(R Z5403 u114 114),Z1129,Z1129⟩,⟨Z2250,Z7016,Z2250,Z2250⟩,Z3441⟩,⟨⟨Z574,Z4784,Z574,Z574⟩,⟨Z1322,(R Z5641 u114 114),Z1322,Z1322⟩,⟨Z2640,(R Z7263 u52 52),Z2640,Z2640⟩,Z3718⟩,⟨⟨(R u71 Z746 71),Z4948,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u63 Z1563 63),Z6731,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2854,(R Z7526 u28 28),Z2854,Z2854⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4300,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u84 Z1006 84),Z5288,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u7 Z1987 7),(R Z6881 u52 52),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3305 126),Z7779,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z440,(R Z4615 u107 107),Z440,Z440⟩,⟨(R u71 Z1169 71),Z5441,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7061,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3501⟩,⟨⟨(R Z625 u29 29),Z4811,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1373,(R Z5685 u100 100),Z1373,Z1373⟩,⟨Z2662,(R Z7316 u108 108),Z2662,Z2662⟩,Z3775⟩,⟨⟨(R u112 Z788 112),Z4989,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1638,Z6757,Z1638,Z1638⟩,⟨Z2909,(R Z7590 u28 28),Z2909,Z2909⟩,(R Z4003 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4030,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z798,(R Z5000 u100 100),Z798,Z798⟩,⟨Z1650,(R Z6762 u52 52),Z1650,Z1650⟩,⟨Z2921,(R (R Z7595 u28 28) u52 52),Z2921,Z2921⟩⟩,⟨⟨(R u7 Z312 7),Z4320,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1011 84),(R Z5300 u114 114),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u7 Z1996 7),Z6887,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3321,(R Z7796 u52 52),Z3321,Z3321⟩⟩,⟨⟨(R Z462 u42 42),Z4640,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1182,(R Z5450 u100 100),Z1182,Z1182⟩,⟨(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),(R Z7093 u52 52),(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48),(R (R u46 (R (R Z2370 u38 38) u42 42) 46) u48 48)⟩,Z3519⟩,⟨⟨Z632,Z4834,Z632,Z632⟩,⟨Z1384,(R Z5698 u100 100),Z1384,Z1384⟩,⟨(R u84 Z2699 84),Z7346,(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3784⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4091,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u65 Z851 65),Z5047,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1770,(R Z6802 u108 108),Z1770,Z1770⟩,⟨(R u121 Z2957 121),(R Z7647 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4423 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1051 93),Z5325,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z2053 u38 38),Z6920,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z3357,(R (R Z7838 u52 52) u108 108),Z3357,Z3357⟩⟩,⟨⟨Z515,Z4704,Z515,Z515⟩,⟨(R u84 Z1221 84),(R Z5496 u114 114),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u112 (R (R Z2502 u108 108) u110 110) 112),Z7181,(R u112 (R (R Z2502 u108 108) u110 110) 112),(R u112 (R (R Z2502 u108 108) u110 110) 112)⟩,Z3572⟩,⟨⟨(R Z673 u30 30),(R Z4889 u114 114),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1427,(R Z5809 u107 107),Z1427,Z1427⟩,⟨(R Z2767 u125 125),Z7416,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3833⟩⟩,⟨⟨⟨Z141,Z4221,Z141,Z141⟩,⟨(R Z890 u20 20),Z5214,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1836,(R Z6841 u28 28),Z1836,Z1836⟩,⟨(R u121 Z3046 121),(R (R Z7728 u52 52) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4477 u100 100) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5382 u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z6975,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3413⟩,⟨⟨Z553,Z4749,Z553,Z553⟩,⟨(R u121 Z1276 121),(R Z5621 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2584 u34 34) u52 52) u58 58),(R Z7244 u108 108),(R (R (R Z2584 u34 34) u52 52) u58 58),(R (R (R Z2584 u34 34) u52 52) u58 58)⟩,Z3651⟩,⟨⟨(R u7 Z719 7),Z4932,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1490 93),(R Z5860 u114 114),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2831,(R Z7479 u108 108),Z2831,Z2831⟩,Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4280 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z950 84),(R Z5253 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 (R u98 Z1957 98) 102),(R Z6867 u52 52),(R u102 (R u98 Z1957 98) 102),(R u102 (R u98 Z1957 98) 102)⟩,⟨(R u126 Z3201 126),(R Z7760 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z410,(R Z4505 u100 100),Z410,Z410⟩,⟨(R u7 Z1141 7),Z5409,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2295,(R Z7023 u108 108),Z2295,Z2295⟩,Z3452⟩,⟨⟨Z583,(R Z4793 u114 114),Z583,Z583⟩,⟨(R (R Z1339 u94 94) u122 122),Z5648,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2647,(R Z7276 u52 52),Z2647,Z2647⟩,Z3733⟩,⟨⟨Z761,Z4958,Z761,Z761⟩,⟨(R u93 Z1582 93),Z6739,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2873 u127 127),(R Z7548 u108 108),(R Z2873 u127 127),(R Z2873 u127 127)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4041,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u112 Z803 112),(R Z5025 u107 107),(R u112 Z803 112),(R u112 Z803 112)⟩,⟨(R Z1654 u94 94),Z6772,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2927,Z7613,Z2927,Z2927⟩⟩,⟨⟨(R u7 Z317 7),(R Z4324 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1015 84),Z5305,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u71 Z2012 71),(R Z6891 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3327,Z7822,Z3327,Z3327⟩⟩,⟨⟨Z478,(R Z4674 u114 114),Z478,Z478⟩,⟨Z1197,(R (R Z5475 u107 107) u114 114),Z1197,Z1197⟩,⟨(R u63 Z2417 63),(R Z7126 u52 52),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3528⟩,⟨⟨(R u93 Z644 93),(R Z4844 u100 100),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1388,(R Z5703 u100 100),Z1388,Z1388⟩,⟨Z2719,(R Z7357 u28 28),Z2719,Z2719⟩,Z3803⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4107,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z864,Z5052,Z864,Z864⟩,⟨Z1782,Z6813,Z1782,Z1782⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7671 u52 52),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z334,Z4440,Z334,Z334⟩,⟨(R u93 Z1060 93),(R Z5346 u114 114),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u112 (R u102 Z2070 102) 112),(R Z6928 u108 108),(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩,⟨Z3375,(R Z7848 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z522,Z4716,Z522,Z522⟩,⟨(R u84 Z1226 84),Z5503,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2507,Z7195,Z2507,Z2507⟩,Z3614⟩,⟨⟨Z689,Z4894,Z689,Z689⟩,⟨(R u84 Z1431 84),(R Z5824 u114 114),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2800 126),Z7437,(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3841⟩⟩,⟨⟨⟨Z163,Z4239,Z163,Z163⟩,⟨(R (R Z915 u66 66) u114 114),Z5219,(R (R Z915 u66 66) u114 114),(R (R Z915 u66 66) u114 114)⟩,⟨(R Z1893 u38 38),(R Z6845 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3071,(R Z7736 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4489 u100 100) u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1108,(R Z5387 u107 107),Z1108,Z1108⟩,⟨Z2202,(R Z6988 u108 108),Z2202,Z2202⟩,Z3424⟩,⟨⟨Z561,(R Z4775 u107 107),Z561,Z561⟩,⟨Z1288,Z5627,Z1288,Z1288⟩,⟨Z2629,(R Z7252 u28 28),Z2629,Z2629⟩,Z3670⟩,⟨⟨(R u7 Z725 7),Z4937,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5869,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u63 Z2836 63),Z7494,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3884⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z4292 u114 114),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u84 Z998 84),(R (R Z5279 u107 107) u114 114),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1966 102),(R Z6874 u108 108),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z7764 u28 28) u52 52) u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4599 u107 107) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),Z5415,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z2300 46),(R Z7033 u108 108),(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3471⟩,⟨⟨(R Z595 u108 108),Z4797,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1361,(R (R Z5676 u100 100) u107 107),Z1361,Z1361⟩,⟨Z2655,(R Z7287 u108 108),Z2655,Z2655⟩,Z3739⟩,⟨⟨Z772,(R Z4979 u100 100),Z772,Z772⟩,⟨Z1606,Z6745,Z1606,Z1606⟩,⟨(R Z2877 u127 127),(R (R Z7562 u52 52) u108 108),(R Z2877 u127 127),(R Z2877 u127 127)⟩,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4059,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z814 1),Z5031,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),(R Z6783 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2939 57),(R Z7619 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4346 u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1019 84),Z5314,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u71 Z2019 71),Z6896,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3335,(R Z7827 u108 108),Z3335,Z3335⟩⟩,⟨⟨(R Z487 u66 66),(R Z4681 u114 114),(R Z487 u66 66),(R Z487 u66 66)⟩,⟨(R Z1207 u20 20),(R Z5479 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u112 Z2429 112),Z7153,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3545⟩,⟨⟨Z654,(R (R Z4870 u107 107) u114 114),Z654,Z654⟩,⟨Z1392,(R Z5792 u107 107),Z1392,Z1392⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7379 u108 108),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4191,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z881,Z5200,Z881,Z881⟩,⟨Z1791,(R Z6827 u52 52),Z1791,Z1791⟩,⟨(R u57 Z3021 57),Z7698,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4451,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1072,Z5350,Z1072,Z1072⟩,⟨(R u57 Z2095 57),(R Z6942 u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3382⟩,⟨⟨(R Z543 u107 107),Z4724,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u57 Z1239 57),(R Z5590 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2516 57),(R Z7211 u108 108),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3619⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4901,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u84 Z1435 84),Z5832,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2813 126),(R Z7448 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3860⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z4247,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨Z935,Z5239,Z935,Z935⟩,⟨(R u102 Z1899 102),Z6851,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7750 u28 28) u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z386,(R Z4494 u100 100),Z386,Z386⟩,⟨(R Z1126 u94 94),Z5393,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2213,(R (R Z6997 u28 28) u108 108),Z2213,Z2213⟩,Z3430⟩,⟨⟨(R Z571 u28 28),Z4780,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5638 u114 114),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2635 u52 52),(R Z7256 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3696⟩,⟨⟨(R u71 Z740 71),Z4944,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1559,Z6724,Z1559,Z1559⟩,⟨(R u63 Z2843 63),(R Z7510 u52 52),(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z3915⟩⟩,⟨⟨⟨(R u102 Z288 102),Z4297,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u84 Z1003 84),(R Z5283 u107 107),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u7 Z1981 7),(R Z6878 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u112 Z3302 112) 126),Z7776,(R u126 (R u112 Z3302 112) 126),(R u126 (R u112 Z3302 112) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4608 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),(R Z5437 u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2334,Z7044,Z2334,Z2334⟩,Z3491⟩,⟨⟨Z599,(R Z4807 u114 114),Z599,Z599⟩,⟨(R Z1365 u28 28),(R Z5682 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2659,Z7301,Z2659,Z2659⟩,Z3756⟩,⟨⟨(R Z781 u48 48),Z4986,(R Z781 u48 48),(R Z781 u48 48)⟩,⟨(R (R Z1630 u30 30) u64 64),Z6753,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7581,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4074 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),(R Z5042 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1680 u34 34),(R Z6791 u52 52),(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨(R u57 Z2947 57),(R Z7630 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4354,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1044 u29 29),(R Z5321 u114 114),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2030,Z6900,Z2030,Z2030⟩,⟨Z3351,Z7831,Z3351,Z3351⟩⟩,⟨⟨Z499,(R Z4688 u114 114),Z499,Z499⟩,⟨(R u84 Z1213 84),Z5485,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u112 Z2489 112),(R Z7163 u108 108),(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3564⟩,⟨⟨Z663,(R Z4877 u114 114),Z663,Z663⟩,⟨Z1423,(R (R Z5804 u107 107) u114 114),Z1423,Z1423⟩,⟨Z2758,Z7404,Z2758,Z2758⟩,Z3828⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4203,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z885 u20 20),Z5206,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z6835 u108 108),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7716 u52 52),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z342 7),Z4458,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1082,(R Z5358 u100 100),Z1082,Z1082⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6964,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,Z3388⟩,⟨⟨Z547,(R Z4745 u114 114),Z547,Z547⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5595 u100 100),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u121 Z2548 121),(R Z7223 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3644⟩,⟨⟨(R u7 Z710 7),(R Z4925 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1440 84),(R Z5854 u114 114),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u63 Z2827 63),Z7454,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3864⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4266 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z943,Z5245,Z943,Z943⟩,⟨(R Z1923 u97 97),Z6863,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R Z3119 u122 122),(R Z7754 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4501 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1132 7),(R Z5404 u114 114),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2251,Z7017,Z2251,Z2251⟩,Z3443⟩,⟨⟨Z575,Z4786,Z575,Z575⟩,⟨Z1328,Z5643,Z1328,Z1328⟩,⟨Z2642,Z7272,Z2642,Z2642⟩,Z3719⟩,⟨⟨(R u71 Z748 71),Z4949,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u63 Z1571 63),Z6732,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2855,(R (R Z7527 u28 28) u108 108),Z2855,Z2855⟩,Z3955⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4301,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1007 84),Z5289,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u7 Z1990 7),(R Z6883 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u112 Z3306 112) 126),(R Z7783 u108 108),(R u126 (R u112 Z3306 112) 126),(R u126 (R u112 Z3306 112) 126)⟩⟩,⟨⟨Z443,(R Z4625 u114 114),Z443,Z443⟩,⟨(R u71 Z1171 71),(R (R Z5445 u100 100) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7064 u108 108),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3503⟩,⟨⟨Z626,(R Z4826 u100 100),Z626,Z626⟩,⟨Z1374,(R (R Z5693 u100 100) u114 114),Z1374,Z1374⟩,⟨Z2663,(R Z7322 u28 28),Z2663,Z2663⟩,Z3776⟩,⟨⟨(R u112 Z791 112),(R (R Z4996 u100 100) u114 114),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1639,Z6758,Z1639,Z1639⟩,⟨Z2910,(R Z7591 u28 28),Z2910,Z2910⟩,(R Z4014 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4031,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u112 Z799 112),(R Z5021 u107 107),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1651,Z6763,Z1651,Z1651⟩,⟨Z2924,(R Z7596 u28 28),Z2924,Z2924⟩⟩,⟨⟨(R u7 Z314 7),(R Z4321 u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1012 84),(R Z5301 u114 114),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u7 Z1997 7),Z6888,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3323,(R Z7819 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u106 Z470 106),Z4642,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨Z1184,(R Z5451 u100 100),Z1184,Z1184⟩,⟨Z2401,(R Z7097 u28 28),Z2401,Z2401⟩,Z3521⟩,⟨⟨(R u93 Z635 93),Z4835,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1385,(R Z5699 u100 100),Z1385,Z1385⟩,⟨(R u84 Z2701 84),Z7347,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4099 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),Z5048,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,(R Z6804 u52 52),Z1771,Z1771⟩,⟨(R u121 Z2961 121),(R (R Z7648 u28 28) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4434 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1054 93),(R Z5340 u100 100),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R Z2054 u38 38) u48 48),(R Z6922 u28 28),(R (R Z2054 u38 38) u48 48),(R (R Z2054 u38 38) u48 48)⟩,⟨Z3359,(R Z7843 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z517,Z4711,Z517,Z517⟩,⟨Z1223,(R Z5497 u114 114),Z1223,Z1223⟩,⟨(R u112 (R (R Z2503 u108 108) u110 110) 112),Z7182,(R u112 (R (R Z2503 u108 108) u110 110) 112),(R u112 (R (R Z2503 u108 108) u110 110) 112)⟩,Z3575⟩,⟨⟨Z679,(R Z4890 u114 114),Z679,Z679⟩,⟨(R u84 Z1428 84),(R Z5812 u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2769 u125 125),(R Z7419 u108 108),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3835⟩⟩,⟨⟨⟨Z156,Z4224,Z156,Z156⟩,⟨(R u84 Z891 84),(R Z5216 u114 114),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1843 u52 52),(R Z6842 u28 28),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u121 Z3048 121),(R Z7729 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4478 u100 100) u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5384 u107 107) u114 114),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2194,(R Z6980 u52 52),Z2194,Z2194⟩,Z3415⟩,⟨⟨Z555,Z4768,Z555,Z555⟩,⟨(R u121 Z1277 121),(R Z5622 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z7246 u52 52),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3656⟩,⟨⟨(R u7 Z720 7),Z4933,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5863,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2832,(R Z7483 u108 108),Z2832,Z2832⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4284,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z952 84),(R Z5254 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u102 Z1960 102),Z6868,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R (R Z7761 u28 28) u52 52),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4506 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),Z5410,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u46 Z2296 46),(R Z7027 u108 108),(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3454⟩,⟨⟨Z584,Z4794,Z584,Z584⟩,⟨Z1341,Z5650,Z1341,Z1341⟩,⟨Z2649,Z7277,Z2649,Z2649⟩,Z3735⟩,⟨⟨Z764,(R Z4960 u114 114),Z764,Z764⟩,⟨(R u93 Z1590 93),Z6741,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2874,(R Z7550 u52 52),Z2874,Z2874⟩,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4042,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u112 Z804 112),(R Z5026 u107 107),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R Z1655 u94 94),Z6773,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2928,(R Z7614 u108 108),Z2928,Z2928⟩⟩,⟨⟨(R u71 Z318 71),(R Z4334 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1016 84),Z5307,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u71 Z2013 71),Z6892,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3328,(R Z7823 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u106 Z479 106),(R Z4675 u114 114),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1202,(R Z5476 u107 107),Z1202,Z1202⟩,⟨(R u63 Z2418 63),(R Z7132 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3530⟩,⟨⟨Z647,(R Z4845 u100 100),Z647,Z647⟩,⟨Z1389,(R Z5705 u100 100),Z1389,Z1389⟩,⟨Z2735,(R (R Z7358 u28 28) u108 108),Z2735,Z2735⟩,Z3805⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4111,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z869,Z5054,Z869,Z869⟩,⟨Z1787,(R Z6814 u108 108),Z1787,Z1787⟩,⟨Z3018,(R Z7687 u52 52),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z335 7),(R Z4445 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1062,Z5347,Z1062,Z1062⟩,⟨(R u112 (R u102 Z2071 102) 112),Z6931,(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩,⟨Z3376,(R (R Z7849 u52 52) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z525,Z4721,Z525,Z525⟩,⟨Z1228,Z5504,Z1228,Z1228⟩,⟨(R u57 Z2509 57),(R Z7198 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3615⟩,⟨⟨(R Z700 u110 110),Z4895,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1432,(R Z5825 u114 114),Z1432,Z1432⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7440 u108 108),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3854⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4240,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z917,Z5220,Z917,Z917⟩,⟨(R Z1894 u38 38),(R (R Z6846 u28 28) u52 52),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7737 u28 28) u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4490 u100 100) u114 114),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1114,(R Z5388 u107 107),Z1114,Z1114⟩,⟨Z2207,(R Z6990 u52 52),Z2207,Z2207⟩,Z3425⟩,⟨⟨Z564,Z4776,Z564,Z564⟩,⟨Z1296,Z5628,Z1296,Z1296⟩,⟨Z2632,(R (R Z7253 u28 28) u108 108),Z2632,Z2632⟩,Z3689⟩,⟨⟨(R u71 Z733 71),Z4939,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6713,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u63 Z2839 63),(R Z7497 u108 108),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3885⟩⟩,⟨⟨⟨(R Z270 u38 38),Z4293,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u84 Z1000 84),(R Z5280 u107 107),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u102 (R u98 Z1969 98) 102),Z6875,(R u102 (R u98 Z1969 98) 102),(R u102 (R u98 Z1969 98) 102)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z7765 u28 28) u108 108),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4601 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),(R Z5431 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u46 Z2304 46),(R Z7036 u52 52),(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3472⟩,⟨⟨(R Z596 u108 108),(R Z4801 u100 100),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1362 u28 28),(R (R Z5677 u100 100) u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2656,(R (R Z7288 u52 52) u108 108),Z2656,Z2656⟩,Z3742⟩,⟨⟨Z775,(R Z4982 u107 107),Z775,Z775⟩,⟨Z1614,Z6747,Z1614,Z1614⟩,⟨Z2878,(R Z7566 u52 52),Z2878,Z2878⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4060,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u1 Z817 1),Z5032,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1674 1),Z6786,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2941 57),(R Z7623 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4347 u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1020 84),(R Z5315 u100 100),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u71 Z2021 71),(R Z6897 u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3337,(R (R Z7828 u52 52) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z493,(R Z4682 u114 114),Z493,Z493⟩,⟨(R u84 Z1209 84),(R Z5482 u114 114),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u112 Z2431 112),(R Z7154 u108 108),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3546⟩,⟨⟨(R u46 Z656 46),(R Z4872 u107 107),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1393,(R Z5794 u107 107),Z1393,Z1393⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7381 u52 52),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4192,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,(R Z5202 u114 114),Z882,Z882⟩,⟨(R (R (R Z1813 u97 97) u100 100) u107 107),Z6830,(R (R (R Z1813 u97 97) u100 100) u107 107),(R (R (R Z1813 u97 97) u100 100) u107 107)⟩,⟨(R u57 Z3022 57),Z7713,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4453,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1076,(R (R Z5354 u100 100) u107 107),Z1076,Z1076⟩,⟨(R u57 Z2097 57),Z6947,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3384⟩,⟨⟨(R Z544 u107 107),Z4736,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u57 Z1244 57),(R (R Z5592 u100 100) u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u57 Z2518 57),(R Z7213 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3620⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4921,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u84 Z1437 84),Z5833,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z7449 u28 28) u108 108),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3861⟩⟩,⟨⟨⟨Z194,Z4248,Z194,Z194⟩,⟨(R Z938 u20 20),(R Z5241 u114 114),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u102 Z1900 102),(R Z6852 u108 108),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z3106,(R Z7751 u28 28),Z3106,Z3106⟩⟩,⟨⟨Z387,(R Z4495 u100 100),Z387,Z387⟩,⟨(R Z1127 u94 94),Z5394,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2214,(R (R Z6999 u28 28) u52 52),Z2214,Z2214⟩,Z3433⟩,⟨⟨(R Z572 u28 28),Z4781,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5639 u114 114),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2637 u52 52),Z7258,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3706⟩,⟨⟨(R u71 Z742 71),(R Z4946 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u63 Z1560 63),Z6726,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2848,Z7515,Z2848,Z2848⟩,Z3923⟩⟩,⟨⟨⟨(R u102 Z289 102),Z4298,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u84 Z1004 84),(R Z5286 u114 114),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1984 7),(R (R Z6879 u52 52) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3303 126),Z7777,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4610 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),Z5439,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2336,Z7046,Z2336,Z2336⟩,Z3498⟩,⟨⟨(R Z620 u29 29),Z4809,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R Z1366 u28 28),(R Z5683 u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2660,(R Z7303 u108 108),Z2660,Z2660⟩,Z3757⟩,⟨⟨(R Z783 u48 48),Z4987,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6754 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7585,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4001 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4075 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z845 65),(R Z5043 u114 114),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z6794,Z1765,Z1765⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7632 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),Z4359,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1046,Z5322,Z1046,Z1046⟩,⟨Z2036,Z6910,Z2036,Z2036⟩,⟨Z3352,(R Z7832 u52 52),Z3352,Z3352⟩⟩,⟨⟨Z500,Z4695,Z500,Z500⟩,⟨Z1217,Z5486,Z1217,Z1217⟩,⟨(R u112 Z2490 112),(R Z7165 u52 52),(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3566⟩,⟨⟨(R u46 Z665 46),Z4879,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1424,(R (R Z5805 u107 107) u114 114),Z1424,Z1424⟩,⟨Z2761,(R Z7407 u108 108),Z2761,Z2761⟩,Z3829⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4205 u100 100),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z886 u20 20),Z5209,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1823,Z6836,Z1823,Z1823⟩,⟨(R u57 Z3032 57),(R Z7719 u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4459,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1088,(R Z5359 u100 100),Z1088,Z1088⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6967 u108 108),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3390⟩,⟨⟨Z548,Z4746,Z548,Z548⟩,⟨(R u121 Z1270 121),(R Z5596 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2551 121),(R Z7225 u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3645⟩,⟨⟨(R u7 Z713 7),(R Z4928 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1443,(R Z5855 u114 114),Z1443,Z1443⟩,⟨Z2828,Z7469,Z2828,Z2828⟩,Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4267 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z944 84),(R (R Z5249 u100 100) u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u102 (R u98 Z1951 98) 102),Z6864,(R u102 (R u98 Z1951 98) 102),(R u102 (R u98 Z1951 98) 102)⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z7755 u28 28) u108 108),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4502 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1135 7),(R Z5405 u114 114),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2252,(R Z7018 u108 108),Z2252,Z2252⟩,Z3445⟩,⟨⟨Z577,(R Z4787 u100 100),Z577,Z577⟩,⟨(R (R Z1336 u94 94) u122 122),Z5644,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2644,Z7273,Z2644,Z2644⟩,Z3722⟩,⟨⟨(R u71 Z749 71),Z4950,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u63 Z1572 63),Z6733,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2863,(R (R Z7529 u28 28) u52 52),Z2863,Z2863⟩,Z3963⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4303,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1008 84),Z5290,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u7 Z1992 7),Z6884,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3317,(R Z7787 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z446,(R Z4628 u114 114),Z446,Z446⟩,⟨(R u71 Z1172 71),(R Z5446 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7072 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3505⟩,⟨⟨(R u93 Z628 93),Z4830,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1375,(R (R Z5694 u100 100) u114 114),Z1375,Z1375⟩,⟨Z2664,Z7325,Z2664,Z2664⟩,Z3778⟩,⟨⟨(R u112 Z794 112),(R Z4997 u100 100),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1640,Z6759,Z1640,Z1640⟩,⟨Z2914,(R Z7592 u28 28),Z2914,Z2914⟩,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4038,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u112 Z800 112),(R (R Z5023 u107 107) u114 114),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1652,Z6764,Z1652,Z1652⟩,⟨Z2925,Z7598,Z2925,Z2925⟩⟩,⟨⟨(R u7 Z315 7),(R Z4322 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1013 84),Z5303,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u71 Z2007 71),Z6889,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3325,Z7820,Z3325,Z3325⟩⟩,⟨⟨(R u106 Z473 106),Z4643,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1191,(R Z5452 u100 100),Z1191,Z1191⟩,⟨(R u63 Z2413 63),Z7112,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3524⟩,⟨⟨(R u93 Z637 93),Z4836,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1386,(R Z5700 u100 100),Z1386,Z1386⟩,⟨(R u84 Z2710 84),(R Z7349 u108 108),(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4103,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),Z5049,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,(R Z6808 u28 28),Z1773,Z1773⟩,⟨(R u121 Z2962 121),Z7667,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4435 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1056,(R Z5343 u107 107),Z1056,Z1056⟩,⟨(R Z2055 u48 48),Z6925,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z3372,(R (R Z7844 u52 52) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z518,Z4714,Z518,Z518⟩,⟨Z1224,Z5499,Z1224,Z1224⟩,⟨(R u112 (R Z2504 u110 110) 112),(R Z7184 u108 108),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,Z3579⟩,⟨⟨Z680,(R Z4891 u114 114),Z680,Z680⟩,⟨(R u84 Z1429 84),(R Z5814 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2770 u125 125),Z7427,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3837⟩⟩,⟨⟨⟨Z159,(R Z4231 u114 114),Z159,Z159⟩,⟨(R u84 Z892 84),Z5217,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1871,(R Z6843 u28 28),Z1871,Z1871⟩,⟨(R u121 Z3059 121),(R Z7732 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4479 u100 100) u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1103,(R Z5385 u107 107),Z1103,Z1103⟩,⟨Z2196,(R Z6982 u28 28),Z2196,Z2196⟩,Z3417⟩,⟨⟨Z557,Z4769,Z557,Z557⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5623 u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R Z7248 u28 28),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,Z3663⟩,⟨⟨(R u7 Z722 7),Z4934,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5864,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R u63 Z2833 63),(R (R Z7484 u52 52) u108 108),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z3882⟩⟩,⟨⟨⟨Z247,(R Z4289 u114 114),Z247,Z247⟩,⟨Z958,(R Z5255 u100 100),Z958,Z958⟩,⟨(R u102 (R u98 Z1962 98) 102),(R Z6870 u108 108),(R u102 (R u98 Z1962 98) 102),(R u102 (R u98 Z1962 98) 102)⟩,⟨(R u63 Z3231 63),(R Z7762 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4508 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),Z5412,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u46 Z2297 46),(R Z7031 u108 108),(R u46 Z2297 46),(R u46 Z2297 46)⟩,Z3469⟩,⟨⟨Z593,Z4795,Z593,Z593⟩,⟨Z1355,(R (R (R Z5674 u100 100) u107 107) u114 114),Z1355,Z1355⟩,⟨Z2651,(R Z7279 u108 108),Z2651,Z2651⟩,Z3737⟩,⟨⟨Z769,Z4962,Z769,Z769⟩,⟨(R u93 Z1591 93),Z6743,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2875 u127 127),(R Z7557 u108 108),(R Z2875 u127 127),(R Z2875 u127 127)⟩,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4044,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z805,(R Z5027 u107 107),Z805,Z805⟩,⟨(R Z1656 u94 94),(R Z6775 u108 108),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2929,Z7615,Z2929,Z2929⟩⟩,⟨⟨(R u71 Z319 71),(R Z4335 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1017 84),Z5308,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2016 71),Z6894,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3331,(R Z7825 u52 52),Z3331,Z3331⟩⟩,⟨⟨(R u106 Z482 106),(R Z4678 u114 114),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R Z1203 u20 20),(R Z5477 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u63 Z2420 63),(R (R Z7133 u28 28) u108 108),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3531⟩,⟨⟨Z652,(R Z4846 u100 100),Z652,Z652⟩,⟨Z1390,(R (R Z5790 u107 107) u114 114),Z1390,Z1390⟩,⟨(R (R Z2740 u54 54) u61 61),Z7377,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3806⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4113,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z871,Z5193,Z871,Z871⟩,⟨Z1788,Z6822,Z1788,Z1788⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7692 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4447 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u93 Z1064 93),Z5348,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u102 Z2072 102),(R Z6936 u28 28),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3378,(R (R Z7851 u52 52) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z540,Z4722,Z540,Z540⟩,⟨Z1232,Z5506,Z1232,Z1232⟩,⟨(R u57 Z2512 57),(R Z7200 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3616⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4898,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1433,(R Z5826 u114 114),Z1433,Z1433⟩,⟨(R u126 Z2807 126),(R Z7442 u52 52),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3858⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4243,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z928,(R Z5235 u100 100),Z928,Z928⟩,⟨(R Z1895 u38 38),(R Z6847 u28 28),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7748 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4491 u100 100) u114 114),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1123 u94 94),(R Z5391 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2210,(R Z6994 u28 28),Z2210,Z2210⟩,Z3427⟩,⟨⟨(R Z569 u28 28),(R Z4778 u114 114),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5629,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2633,(R Z7254 u28 28),Z2633,Z2633⟩,Z3690⟩,⟨⟨(R u71 Z736 71),(R Z4940 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1553,Z6715,Z1553,Z1553⟩,⟨(R u63 Z2840 63),Z7505,(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3886⟩⟩,⟨⟨⟨(R Z271 u38 38),Z4295,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R u84 Z1001 84),(R Z5281 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6876 u52 52),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z7766 u28 28) u52 52),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4603 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),(R Z5434 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2310,Z7038,Z2310,Z2310⟩,Z3488⟩,⟨⟨(R Z597 u108 108),(R Z4804 u107 107),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R Z1363 u28 28),(R (R Z5678 u100 100) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2657,(R Z7292 u52 52),Z2657,Z2657⟩,Z3743⟩,⟨⟨Z779,Z4983,Z779,Z779⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6748,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2888,(R Z7568 u28 28),Z2888,Z2888⟩,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4064,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z823 1),Z5033,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1675 1),Z6788,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2945 57),(R Z7627 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4348 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1021 84),(R Z5318 u107 107),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u71 Z2022 71),Z6898,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3339,(R Z7829 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z496,(R Z4683 u114 114),Z496,Z496⟩,⟨Z1210,Z5483,Z1210,Z1210⟩,⟨(R (R Z2453 u107 107) u127 127),Z7155,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3550⟩,⟨⟨Z657,(R Z4873 u107 107),Z657,Z657⟩,⟨Z1421,(R (R Z5802 u107 107) u114 114),Z1421,Z1421⟩,⟨Z2746,(R (R Z7393 u52 52) u108 108),Z2746,Z2746⟩,Z3826⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4195,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z883,Z5203,Z883,Z883⟩,⟨(R (R Z1814 u97 97) u100 100),Z6832,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7714 u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4455,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1077,(R Z5355 u100 100),Z1077,Z1077⟩,⟨(R u57 Z2099 57),(R Z6957 u52 52),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3385⟩,⟨⟨(R Z545 u107 107),(R Z4742 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u57 Z1245 57),(R Z5593 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u57 Z2524 57),(R Z7217 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3627⟩,⟨⟨Z705,Z4922,Z705,Z705⟩,⟨(R u84 Z1438 84),Z5835,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2825,(R (R Z7451 u28 28) u52 52),Z2825,Z2825⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4255,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z940 u20 20),Z5242,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u102 Z1905 102),(R Z6854 u52 52),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z3115,(R (R Z7752 u28 28) u52 52),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z389 1),(R Z4498 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1128 u94 94),Z5395,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2215,Z7002,Z2215,Z2215⟩,Z3437⟩,⟨⟨Z573,Z4782,Z573,Z573⟩,⟨Z1317,(R Z5640 u114 114),Z1317,Z1317⟩,⟨(R Z2638 u52 52),(R Z7261 u108 108),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3716⟩,⟨⟨(R u71 Z745 71),Z4947,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u63 Z1562 63),(R Z6727 u108 108),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2852,(R Z7520 u52 52),Z2852,Z2852⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u102 Z293 102),Z4299,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u84 Z1005 84),Z5287,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u7 Z1986 7),(R Z6880 u108 108),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u112 Z3304 112) 126),(R Z7778 u108 108),(R u126 (R u112 Z3304 112) 126),(R u126 (R u112 Z3304 112) 126)⟩⟩,⟨⟨Z436,(R Z4614 u107 107),Z436,Z436⟩,⟨(R u71 Z1167 71),Z5440,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7049 u108 108),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3500⟩,⟨⟨Z621,Z4810,Z621,Z621⟩,⟨Z1372,(R Z5684 u100 100),Z1372,Z1372⟩,⟨Z2661,Z7313,Z2661,Z2661⟩,Z3763⟩,⟨⟨(R Z784 u48 48),Z4988,(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1637,Z6755,Z1637,Z1637⟩,⟨Z2905,(R Z7588 u28 28),Z2905,Z2905⟩,(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4086 u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z847 65),(R Z5044 u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1767,Z6799,Z1767,Z1767⟩,⟨(R u121 Z2955 121),Z7636,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4421 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1049 u29 29),Z5323,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2049,(R Z6913 u108 108),Z2049,Z2049⟩,⟨Z3353,(R Z7833 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z503,Z4699,Z503,Z503⟩,⟨(R u84 Z1219 84),(R Z5494 u114 114),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u112 Z2500 112),(R Z7167 u108 108),(R u112 Z2500 112),(R u112 Z2500 112)⟩,Z3568⟩,⟨⟨(R u46 Z667 46),Z4880,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u84 Z1425 84),(R Z5807 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2764,(R Z7409 u52 52),Z2764,Z2764⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4206 u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z887 u20 20),(R Z5210 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1825,(R Z6837 u52 52),Z1825,Z1825⟩,⟨(R u57 Z3033 57),(R Z7723 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4462,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5360 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),(R Z6969 u52 52),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3410⟩,⟨⟨Z550,Z4747,Z550,Z550⟩,⟨(R u121 Z1271 121),(R (R Z5619 u107 107) u114 114),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R Z7236 u52 52),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,Z3647⟩,⟨⟨(R u7 Z714 7),Z4929,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u93 Z1484 93),(R Z5857 u114 114),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2829,(R Z7470 u108 108),Z2829,Z2829⟩,Z3868⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4278 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z945 84),(R Z5250 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u102 Z1954 102),(R Z6865 u108 108),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R (R Z3121 u108 108) u122 122),(R (R Z7757 u28 28) u52 52),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4503 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1137 7),(R Z5406 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2262,Z7019,Z2262,Z2262⟩,Z3446⟩,⟨⟨Z578,(R Z4790 u107 107),Z578,Z578⟩,⟨(R (R Z1337 u94 94) u122 122),Z5645,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2645,(R Z7274 u108 108),Z2645,Z2645⟩,Z3725⟩,⟨⟨(R u71 Z751 71),Z4953,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u93 Z1580 93),Z6737,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2864,Z7532,Z2864,Z2864⟩,Z3967⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4304,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1009 84),(R Z5298 u114 114),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u7 Z1993 7),Z6885,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3318,(R Z7791 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z452,Z4631,Z452,Z452⟩,⟨(R u71 Z1174 71),(R (R Z5448 u100 100) u114 114),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2347 u125 125),Z7075,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3506⟩,⟨⟨Z629,(R Z4832 u114 114),Z629,Z629⟩,⟨Z1376,(R (R Z5695 u100 100) u114 114),Z1376,Z1376⟩,⟨Z2665,(R Z7328 u108 108),Z2665,Z2665⟩,Z3780⟩,⟨⟨Z796,(R Z4998 u100 100),Z796,Z796⟩,⟨Z1641,(R Z6760 u108 108),Z1641,Z1641⟩,⟨Z2916,(R (R Z7593 u28 28) u108 108),Z2916,Z2916⟩,(R Z4026 u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31917 ok31917)
