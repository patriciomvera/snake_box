import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s29256 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8412526031313100505116) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 15301640250) (lf 127005875298467) (lf 127005875298467)) (node (lf 1080987069697327248) (lf 1130496975293464602) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 8523817079)) (node (node (lf 112711552966797) (lf 954862082686615592) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449600047) (lf 125359358771296) (lf 7449600047) (lf 7449600047)) (node (lf 1843417) (lf 1130525565414785092) (lf 1843417) (lf 1843417)) (lf 3482023)) (node (node (lf 14295408773) (lf 8855247897879028072492) (lf 14295408773) (lf 14295408773)) (node (lf 4094124085) (lf 116556689129556) (lf 4094124085) (lf 4094124085)) (node (lf 15504023779) (lf 7010510433512864399392) (lf 15504023779) (lf 15504023779)) (lf 3244351)) (node (node (lf 6375596055) (lf 12080463924) (lf 6375596055) (lf 6375596055)) (node (lf 127008023044291) (lf 138000521404464) (lf 127008023044291) (lf 127008023044291)) (lf 7584194605) (lf 3473785))) (node (node (node (lf 1335443) (lf 117658213859356) (lf 1335443) (lf 1335443)) (node (lf 3288670245) (lf 126450683035706) (lf 3288670245) (lf 3288670245)) (node (lf 102762974726248130400632900) (lf 1130514567882424352) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121032793)) (node (node (lf 1302673) (lf 13690830888) (lf 1302673) (lf 1302673)) (node (lf 12148170915) (lf 136355548954736) (lf 12148170915) (lf 12148170915)) (node (lf 6241869909) (lf 7969714090555602108424) (lf 6241869909) (lf 6241869909)) (lf 3260687)) (node (node (lf 118757994430600) (lf 125355869110316) (lf 118757994430600) (lf 118757994430600)) (node (lf 11732696719070564040734) (lf 8855473100950141190230) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1099004218327990436) (lf 7010555472807673069606) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391829)) (node (node (lf 15100813471) (lf 8855473082258443518004) (lf 15100813471) (lf 15100813471)) (node (lf 58829174317131) (lf 1130522262853320712) (lf 58829174317131) (lf 58829174317131)) (lf 69826438324327) (lf 1105960))) (node (node (node (lf 13221568645) (lf 918820094346887196) (lf 13221568645) (lf 13221568645)) (node (lf 90068884532267570048622602) (lf 13690945612) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 65427317907527) (lf 1130511269750145062) (lf 65427317907527) (lf 65427317907527)) (lf 2105595)) (node (node (lf 1187981) (lf 1008922871206674472) (lf 1187981) (lf 1187981)) (node (lf 1098981675319459988) (lf 1008918473831350348) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 53332690034775) (lf 765688905285681164) (lf 53332690034775) (lf 53332690034775)) (lf 3211553)) (node (node (lf 10604478619) (lf 963864886713696300) (lf 10604478619) (lf 10604478619)) (node (lf 15235326147) (lf 8456585306) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720846534) (lf 7969849220534656024624) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3408225)) (node (node (lf 15235080355) (lf 123157516910646) (lf 15235080355) (lf 15235080355)) (node (lf 12249124504285601153036) (lf 1130514566540247052) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 16175194289) (lf 15436144742))) (node (node (node (lf 9740061023700435124228) (lf 1116978477548781596) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 95119232770189) (lf 14228111444) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769429) (lf 1130511270421233712) (lf 66526963769429) (lf 66526963769429)) (lf 14093884496544902529086)) (node (node (lf 12013756563) (lf 1080989262411497512) (lf 12013756563) (lf 12013756563)) (node (lf 8120623157) (lf 8855401042256591503444) (lf 8120623157) (lf 8120623157)) (node (lf 122609909481630) (lf 792724797103849494) (lf 122609909481630) (lf 122609909481630)) (lf 3522861)) (node (node (lf 86322065875085) (lf 7822239241346715402292) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369674949) (lf 1117018060370149476) (lf 15369674949) (lf 15369674949)) (lf 61030211084363) (lf 3457387)) (node (node (lf 125905692565637) (lf 963870384271835190) (lf 125905692565637) (lf 125905692565637)) (node (lf 1827023) (lf 137999044263958) (lf 1827023) (lf 1827023)) (lf 2023603) (lf 954848888546983964)))) (node (node (node (node (lf 286731) (lf 819740900128636956) (lf 286731) (lf 286731)) (node (lf 126456052375686) (lf 16643981370) (lf 126456052375686) (lf 126456052375686)) (node (lf 6107619411) (lf 1130512368456482842) (lf 6107619411) (lf 6107619411)) (lf 8523800679)) (node (node (lf 918828892453732493) (lf 100059450884136) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 91882494582086001678942224) (lf 126459138850916) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52233044189211) (lf 138001997692998) (lf 52233044189211) (lf 52233044189211)) (lf 3211529)) (node (node (lf 117110136348821) (lf 8486322023603420708908) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094074909) (lf 117654858448982) (lf 4094074909) (lf 4094074909)) (node (lf 15504007331) (lf 6494001601647080685604) (lf 15504007331) (lf 15504007331)) (lf 3178821)) (node (node (lf 14966595743) (lf 7822338320538517733428) (lf 14966595743) (lf 14966595743)) (node (lf 14564253893) (lf 1130480481410842632) (lf 14564253893) (lf 14564253893)) (lf 16175177957) (lf 3375485))) (node (node (node (lf 1089541) (lf 10469851164) (lf 1089541) (lf 1089541)) (node (lf 57727112224777) (lf 1035953265466703930) (lf 57727112224777) (lf 57727112224777)) (node (lf 117112149942421) (lf 1130494776941264932) (lf 117112149942421) (lf 117112149942421)) (lf 1153058410315284696)) (node (node (lf 1695903) (lf 15033172008) (lf 1695903) (lf 1695903)) (node (lf 1482805) (lf 8265096220299510841420) (lf 1482805) (lf 1482805)) (node (lf 6510321741) (lf 7010510420318724866056) (lf 6510321741) (lf 6510321741)) (lf 3162391)) (node (node (lf 118757994430600) (lf 11543756844) (lf 118757994430600) (lf 118757994430600)) (node (lf 12819284126) (lf 1080981566769725526) (lf 12819284126) (lf 12819284126)) (node (lf 61029942616135) (lf 7969849215037097885734) (lf 61029942616135) (lf 61029942616135)) (lf 3359063)) (node (node (lf 1335331) (lf 12214288438) (lf 1335331) (lf 1335331)) (node (lf 58829979639883) (lf 1130484879725854732) (lf 58829979639883) (lf 58829979639883)) (lf 110621361578709332299202606) (lf 100059450884103))) (node (node (node (lf 11074183301) (lf 8486457122796149047324) (lf 11074183301) (lf 11074183301)) (node (lf 11544125602) (lf 13691076684) (lf 11544125602) (lf 11544125602)) (node (lf 103367511432038939215151126) (lf 137999850209318) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2105581)) (node (node (lf 11879587985) (lf 116556688949288) (lf 11879587985) (lf 11879587985)) (node (lf 3691307031) (lf 1026932872340865100) (lf 3691307031) (lf 3691307031)) (node (lf 69825498701911) (lf 765688909446594572) (lf 69825498701911) (lf 69825498701911)) (lf 3227941)) (node (node (lf 18143888236565) (lf 1026915280154820652) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161633475) (lf 9150621011627589025888) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720617126) (lf 8781623053369664536624) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3375461)) (node (node (lf 55528088969251) (lf 131953610063926) (lf 55528088969251) (lf 55528088969251)) (node (lf 13758931085) (lf 137998641578004) (lf 13758931085) (lf 13758931085)) (lf 974931) (lf 16644104312))) (node (node (node (lf 1122437) (lf 810742494416699432) (lf 1122437) (lf 1122437)) (node (lf 8707709976289488486540) (lf 126458199326806) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101272279) (lf 96765278486576) (lf 15101272279) (lf 15101272279)) (lf 141303889133792)) (node (node (lf 46732801187861) (lf 1080990361923141672) (lf 46732801187861) (lf 46732801187861)) (node (lf 1405189058061565992) (lf 8412724220483030745172) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 1585320401457348696) (lf 1071947978161569814) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3424565)) (node (node (lf 8117414157133615939732) (lf 8486322028001467220020) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 117111747289221) (lf 9150666050922397696102) (lf 117111747289221) (lf 117111747289221)) (lf 61030076604459) (lf 3408241)) (node (node (lf 1026915284114751620) (lf 100062672404534) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714443) (lf 138000118136854) (lf 16040714443) (lf 16040714443)) (lf 1859795) (lf 6641602571436743295004)))) (node (node (node (node (lf 77978150488493595035746308) (lf 819740901202378780) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 1117004865827602490) (lf 22542605918217) (lf 22542605918217)) (node (lf 14295916691) (lf 137999044902938) (lf 14295916691) (lf 14295916691)) (lf 16712130791)) (node (node (lf 385041) (lf 1008906378532012072) (lf 385041) (lf 385041)) (node (lf 11879678096) (lf 15301853284) (lf 11879678096) (lf 11879678096)) (node (lf 52232909840411) (lf 138002266128458) (lf 52232909840411) (lf 52232909840411)) (lf 3178765)) (node (node (lf 10256777031044682629126) (lf 1035922479140782124) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12684992669) (lf 8412724221582542372950) (lf 12684992669) (lf 12684992669)) (node (lf 59930162274341) (lf 765702103586127908) (lf 59930162274341) (lf 59930162274341)) (lf 3260743)) (node (node (lf 999903581619609754) (lf 8265096207105371308084) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 14564253833) (lf 1130491476527284232) (lf 14564253833) (lf 14564253833)) (lf 15906480301) (lf 3473789))) (node (node (node (lf 4630585349) (lf 7822338307344378200092) (lf 4630585349) (lf 4630585349)) (node (lf 7046766601) (lf 126452293746746) (lf 7046766601) (lf 7046766601)) (node (lf 9003002017000365523092) (lf 1130512369127571492) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1040507)) (node (node (lf 2214731789) (lf 16107044904) (lf 2214731789) (lf 2214731789)) (node (lf 4094074901) (lf 8855392030659290234956) (lf 4094074901) (lf 4094074901)) (node (lf 6241755165) (lf 7969786148149640167432) (lf 6241755165) (lf 6241755165)) (lf 3293463)) (node (node (lf 50031738724379) (lf 8855355984270085161004) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 1117015860944044122) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 8191246172719034187814) (lf 61029808136231) (lf 61029808136231)) (lf 3440987)) (node (node (lf 3422904355) (lf 1026920777309962294) (lf 3422904355) (lf 3422904355)) (node (lf 99740291233317385855918090) (lf 1130493675819008012) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 16108085454) (lf 475147))) (node (node (node (lf 73735) (lf 954848891365916700) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 117661971955796) (lf 26941055131661) (lf 26941055131661)) (node (lf 1108007568621101266) (lf 1130511270018580522) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1941693)) (node (node (lf 1543675923) (lf 1117010363385823272) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841255) (lf 8855473095452583051340) (lf 105015642841255) (lf 105015642841255)) (node (lf 105785658223678075989245982) (lf 7969849200743446724620) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3309863)) (node (node (lf 51129237069837) (lf 8855473077860397006892) (lf 51129237069837) (lf 51129237069837)) (node (lf 11953940561512599404548) (lf 1080987064327864416) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 57731273498665) (lf 972881980096708670) (lf 57731273498665) (lf 57731273498665)) (lf 3506533)) (node (node (lf 55528894341157) (lf 918834385582129206) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302214727) (lf 1130494775867523092) (lf 5302214727) (lf 5302214727)) (lf 811059) (lf 126452897726554))) (node (node (node (lf 614411) (lf 918828887084204072) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 14362329174) (lf 3288719399) (lf 3288719399)) (node (lf 1777879) (lf 1130511271360757822) (lf 1777879) (lf 1777879)) (lf 3227907)) (node (node (lf 14295408787) (lf 8456585256) (lf 14295408787) (lf 14295408787)) (node (lf 34638576115755) (lf 9150593983432754987092) (lf 34638576115755) (lf 34638576115755)) (node (lf 123710025179297) (lf 104460584468502) (lf 123710025179297) (lf 123710025179297)) (lf 3227961)) (node (node (lf 1302559) (lf 12080070708) (lf 1302559) (lf 1302559)) (node (lf 12027664488512300269574) (lf 1117024657439916144) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 109412288167125515646877738) (lf 3359091)) (node (node (lf 30239321546787) (lf 1026920777712959542) (lf 30239321546787) (lf 30239321546787)) (node (lf 1843407) (lf 138002265882646) (lf 1843407) (lf 1843407)) (lf 991349) (lf 8412490002516081475612)))) (node (node (node (node (lf 1597573) (lf 1035913683047759900) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 117653784674362) (lf 57727649128487) (lf 57727649128487)) (node (lf 1744981) (lf 1130496975696117792) (lf 1744981) (lf 1744981)) (lf 16577781943)) (node (node (lf 647199) (lf 475176) (lf 647199) (lf 647199)) (node (lf 3691421747) (lf 15436071014) (lf 3691421747) (lf 3691421747)) (node (lf 104576584825608357357895706) (lf 138003608305758) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293453)) (node (node (lf 14563942549) (lf 116559775957036) (lf 14563942549) (lf 14563942549)) (node (lf 69823216705583) (lf 9150593984532266614870) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678076771388835266596) (lf 792723701350400036) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244363)) (node (node (lf 10625756950164884652048) (lf 963869283418030132) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1777801) (lf 1130500272620437512) (lf 1777801) (lf 1777801)) (lf 62129856929871) (lf 3383707))) (node (node (node (lf 4630814725) (lf 8486421093999130017820) (lf 4630814725) (lf 4630814725)) (node (lf 58827831877675) (lf 131949851967546) (lf 58827831877675) (lf 58827831877675)) (node (lf 52232775720983) (lf 1130534359360454692) (lf 52232775720983) (lf 52232775720983)) (lf 893021)) (node (node (lf 3288604689) (lf 1008918473160097832) (lf 3288604689) (lf 3288604689)) (node (lf 1098981675319574692) (lf 1008918473160212556) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14832803997) (lf 855758702970912776) (lf 14832803997) (lf 14832803997)) (lf 3277083)) (node (node (lf 85232590957989897477251082) (lf 9150539918246993887276) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 6644392003) (lf 1080990361923141722) (lf 6644392003) (lf 6644392003)) (node (lf 131407143526567) (lf 7010555475006696325162) (lf 131407143526567) (lf 131407143526567)) (lf 3244383)) (node (node (lf 12013838499) (lf 112162400469046) (lf 12013838499) (lf 12013838499)) (node (lf 13691871426) (lf 792710508485935116) (lf 13691871426) (lf 13691871426)) (lf 62129856913457) (lf 14228185172))) (node (node (node (lf 1122439) (lf 8855446047466539712540) (lf 1122439) (lf 1122439)) (node (lf 90673421238059478307651620) (lf 126458065109076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1777753) (lf 1130525563669954602) (lf 1777753) (lf 1777753)) (lf 69826975227967)) (node (node (lf 5570256915) (lf 8456454184) (lf 5570256915) (lf 5570256915)) (node (lf 135252212596902) (lf 1117004865827848268) (lf 135252212596902) (lf 135252212596902)) (node (lf 1008928926440472734) (lf 7010555462912068419604) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3260715)) (node (node (lf 85837127663780156267462668) (lf 9150666019036560490540) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 125907840311491) (lf 9150621013826612281444) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642341) (lf 999917871512141912) (lf 66528037642341) (lf 66528037642341)) (lf 3457383)) (node (node (lf 125905692565667) (lf 8265096208204882935862) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731143) (lf 1130512368053829652) (lf 7449731143) (lf 7449731143)) (lf 2007219) (lf 774704900767809564))) (node (node (node (lf 80999653353768227677749252) (lf 1116987273641295912) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 868442) (lf 4228243499) (lf 4228243499)) (node (lf 16711885013) (lf 1130525565012131902) (lf 16711885013) (lf 16711885013)) (lf 3293443)) (node (node (lf 10537312389) (lf 6715425585324827770924) (lf 10537312389) (lf 10537312389)) (node (lf 94905178124558541550665770) (lf 1035944469642133588) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1859683) (lf 7453250302382673575962) (lf 1859683) (lf 1859683)) (lf 3473723)) (node (node (lf 2080595991) (lf 12080332852) (lf 2080595991) (lf 2080595991)) (node (lf 14430036163) (lf 137999447662624) (lf 14430036163) (lf 14430036163)) (lf 7315742797) (lf 3375481)) (node (node (lf 88859811084653856798556166) (lf 14227767354) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16174915729) (lf 138004682096662) (lf 16174915729) (lf 16174915729)) (lf 2040053) (lf 7527082315773431414812))))) (node (node (node (node (node (lf 286725) (lf 100066027552796) (lf 286725) (lf 286725)) (node (lf 100066766635142) (lf 15435874362) (lf 100066766635142) (lf 100066766635142)) (node (lf 1728595) (lf 1130500273828397082) (lf 1728595) (lf 1728595)) (lf 8121147495)) (node (node (lf 774704907479523460) (lf 1008905279020367912) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1450033) (lf 15033253984) (lf 1450033) (lf 1450033)) (node (lf 16711950553) (lf 1130534361507938372) (lf 16711950553) (lf 16711950553)) (lf 3514795)) (node (node (lf 14295670933) (lf 100067101294636) (lf 14295670933) (lf 14295670933)) (node (lf 4094124077) (lf 9150666041026793046100) (lf 4094124077) (lf 4094124077)) (node (lf 15369789635) (lf 7969741125347505913888) (lf 15369789635) (lf 15369789635)) (lf 3277119)) (node (node (lf 6375858207) (lf 131953475846196) (lf 6375858207) (lf 6375858207)) (node (lf 127008023109831) (lf 138001460928574) (lf 127008023109831) (lf 127008023109831)) (lf 7315693645) (lf 3506553))) (node (node (node (lf 1597587) (lf 10469720092) (lf 1597587) (lf 1597587)) (node (lf 26940786647049) (lf 7114276922) (lf 26940786647049) (lf 26940786647049)) (node (lf 102762974726248130400632852) (lf 1130525562998865952) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13872496543863466164312)) (node (node (lf 1695889) (lf 14227767336) (lf 1695889) (lf 1695889)) (node (lf 12148170899) (lf 16107159664) (lf 12148170899) (lf 12148170899)) (node (lf 6241869901) (lf 6125057697579801018376) (lf 6241869901) (lf 6241869901)) (lf 3293455)) (node (node (lf 14496825492) (lf 11543593004) (lf 14496825492) (lf 14496825492)) (node (lf 96114251522628260181950494) (lf 9150621006130030886998) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 9003074083391570215076) (lf 7969786164642314584102) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3424597)) (node (node (lf 10805813393) (lf 1035926878798266420) (lf 10805813393) (lf 10805813393)) (node (lf 50032947060803) (lf 1130525561388253192) (lf 50032947060803) (lf 50032947060803)) (lf 61030076833871) (lf 94561892663303))) (node (node (node (lf 10000375941) (lf 954848888949997596) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 123158993305676) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 52232641372183) (lf 1130512369261789222) (lf 52232641372183) (lf 52232641372183)) (lf 2056429)) (node (node (lf 10805715081) (lf 1026937269984591912) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 8855446073854818779212) (lf 1499191) (lf 1499191)) (node (lf 53332690034767) (lf 792710503452557324) (lf 53332690034767) (lf 53332690034767)) (lf 3244321)) (node (node (lf 10470252690) (lf 94565114265644) (lf 10470252690) (lf 10470252690)) (node (lf 13624729795) (lf 131949851967578) (lf 13624729795) (lf 13624729795)) (node (lf 1108016365720846502) (lf 855780693203468336) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3440993)) (node (node (lf 12013887651) (lf 125356540198966) (lf 12013887651) (lf 12013887651)) (node (lf 13758980293) (lf 1130525561656688652) (lf 13758980293) (lf 13758980293)) (lf 1153054011731837104) (lf 868359))) (node (node (node (lf 1188959098322862084) (lf 85770363551772) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 97318390243469) (lf 14362034262) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709622509781) (lf 1130512369932877872) (lf 123709622509781) (lf 123709622509781)) (lf 14093884496544902398014)) (node (node (lf 14161240211) (lf 1117018059967332392) (lf 14161240211) (lf 14161240211)) (node (lf 8120623145) (lf 9150548947436481200212) (lf 8120623145) (lf 8120623145)) (node (lf 1843297) (lf 972868784883023894) (lf 1843297) (lf 1843297)) (lf 3178801)) (node (node (lf 88521223348365) (lf 7896026217641687826484) (lf 88521223348365) (lf 88521223348365)) (node (lf 14295801989) (lf 1080990361923174502) (lf 14295801989) (lf 14295801989)) (lf 59930565173323) (lf 3285391)) (node (node (lf 125906229436549) (lf 1008906378532306998) (lf 125906229436549) (lf 125906229436549)) (node (lf 1958095) (lf 137999446966294) (lf 1958095) (lf 1958095)) (lf 2056419) (lf 1008892084880736284)))) (node (node (node (node (lf 286739) (lf 8264961085922410414108) (lf 286739) (lf 286739)) (node (lf 1035927981061849222) (lf 1032250) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5839151123) (lf 1130514567479771162) (lf 5839151123) (lf 5839151123)) (lf 8523800663)) (node (node (lf 918828892453707908) (lf 12214255656) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11216124826914795126800) (lf 15301689444) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 51133398212635) (lf 1130534361642156102) (lf 51133398212635) (lf 51133398212635)) (lf 3227913)) (node (node (lf 117110136283269) (lf 819749697295401004) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094009373) (lf 1080981565830021206) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 7969741127546529169444) (lf 1876069) (lf 1876069)) (lf 3162439)) (node (node (lf 12819095707) (lf 918833287144243252) (lf 12819095707) (lf 12819095707)) (node (lf 13356277897) (lf 1130484879457419272) (lf 13356277897) (lf 13356277897)) (lf 16175177901) (lf 3391869))) (node (node (node (lf 872488965) (lf 131951865233436) (lf 872488965) (lf 872488965)) (node (lf 3288670217) (lf 1117018059967332410) (lf 3288670217) (lf 3288670217)) (node (lf 9003002018649834406084) (lf 1130496975964553252) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136905708437720)) (node (node (lf 113260302041222) (lf 15301640232) (lf 113260302041222) (lf 113260302041222)) (node (lf 3557187621) (lf 8412670172889455689804) (lf 3557187621) (lf 3557187621)) (node (lf 6510321693) (lf 7969741112153366380552) (lf 6510321693) (lf 6510321693)) (lf 3211543)) (node (node (lf 1269787) (lf 7822338316140471222316) (lf 1269787) (lf 1269787)) (node (lf 12819284126) (lf 1117010363788755030) (lf 12819284126) (lf 12819284126)) (node (lf 61029942616103) (lf 8191210143922015158310) (lf 61029942616103) (lf 61029942616103)) (lf 3424599)) (node (node (lf 2617548835) (lf 963870381587251254) (lf 2617548835) (lf 2617548835)) (node (lf 58829979607107) (lf 137998104707084) (lf 58829979607107) (lf 58829979607107)) (lf 132507192058063) (lf 12214255623))) (node (node (node (lf 13221666949) (lf 954848890023739420) (lf 13221666949) (lf 13221666949)) (node (lf 1400994) (lf 131955086458956) (lf 1400994) (lf 1400994)) (node (lf 122610110881991) (lf 1130534359494672422) (lf 122610110881991) (lf 122610110881991)) (lf 2105565)) (node (node (lf 1319057) (lf 1008923970718318632) (lf 1319057) (lf 1319057)) (node (lf 34638307680279) (lf 8855464088253328293964) (lf 34638307680279) (lf 34638307680279)) (node (lf 69825364451415) (lf 7010555458514021908492) (lf 69825364451415) (lf 69825364451415)) (lf 3162407)) (node (node (lf 18143888236557) (lf 8855464070661142249516) (lf 18143888236557) (lf 18143888236557)) (node (lf 8338874188302428700867) (lf 1035951068054077536) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870067985174806694) (lf 999895881279586352) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391845)) (node (node (lf 29140078370853) (lf 136351656640566) (lf 29140078370853) (lf 29140078370853)) (node (lf 121509793800333) (lf 1130488178797658132) (lf 121509793800333) (lf 121509793800333)) (lf 1007715) (lf 1106046))) (node (node (node (lf 106507) (lf 819749693805658152) (lf 106507) (lf 106507)) (node (lf 8707709974640019669132) (lf 14362165334) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 136904298930391) (lf 138000521297968) (lf 136904298930391) (lf 136904298930391)) (lf 3187075)) (node (node (lf 10182836931262867980292) (lf 1117019159478976552) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 34638710399019) (lf 8486511196778003169364) (lf 34638710399019) (lf 34638710399019)) (node (lf 12986944728738600517664) (lf 792726996127137814) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3473717)) (node (node (lf 8117414157133615939724) (lf 8855256909476329340980) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 125907840311429) (lf 1117019159881777254) (lf 125907840311429) (lf 125907840311429)) (lf 58830516477995) (lf 3441009)) (node (node (lf 1026919682161262724) (lf 100064014581814) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14966972615) (lf 138000520839190) (lf 14966972615) (lf 14966972615)) (lf 1859763) (lf 94568469331996)))) (node (node (node (node (lf 1106053) (lf 10469457948) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 116554273030202) (lf 57727112241189) (lf 57727112241189)) (node (lf 14430134467) (lf 1130534358689366042) (lf 14430134467) (lf 14430134467)) (lf 16712130775)) (node (node (lf 647185) (lf 1035927976698888232) (lf 647185) (lf 647185)) (node (lf 16107577516) (lf 15435907174) (lf 16107577516) (lf 16107577516)) (node (lf 50033349713947) (lf 1130534361910591562) (lf 50033349713947) (lf 50033349713947)) (lf 3195149)) (node (node (lf 10256777044239291965446) (lf 94565114003500) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 103915929829532) (lf 8486511197877514797142) (lf 103915929829532) (lf 103915929829532)) (node (lf 107598678076773038304280644) (lf 7010555471708161441828) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293511)) (node (node (lf 1318945) (lf 9150539922645040398388) (lf 1318945) (lf 1318945)) (node (lf 1777861) (lf 1130493675550572552) (lf 1777861) (lf 1777861)) (lf 1957999) (lf 3506557))) (node (node (node (lf 1409392645) (lf 918820091930968092) (lf 1409392645) (lf 1409392645)) (node (lf 1400875) (lf 131948912394298) (lf 1400875) (lf 1400875)) (node (lf 9003002018649834291348) (lf 1130514568150859812) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1007723)) (node (node (lf 3288473613) (lf 16643981352) (lf 3288473613) (lf 3288473613)) (node (lf 3557072917) (lf 9150539935839179931724) (lf 3557072917) (lf 3557072917)) (node (lf 15101305045) (lf 8191147077034557440008) (lf 15101305045) (lf 15101305045)) (lf 3162395)) (node (node (lf 50031738707987) (lf 9150503889449974857772) (lf 50031738707987) (lf 50031738707987)) (node (lf 5033746499) (lf 125351439925338) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798918) (lf 972868785957175334) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3473755)) (node (node (lf 6644129827) (lf 1035927976698921014) (lf 6644129827) (lf 6644129827)) (node (lf 99740291233317385788735498) (lf 1130494775330652172) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 131957436235982) (lf 9060433978))) (node (node (node (lf 188423) (lf 1116978477548650524) (lf 188423) (lf 188423)) (node (lf 59926672416811) (lf 14227816532) (lf 59926672416811) (lf 59926672416811)) (node (lf 1108004270019068102) (lf 1130512369530224682) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1810621)) (node (node (lf 1812111379) (lf 117656200593448) (lf 1812111379) (lf 1812111379)) (node (lf 104465887019174) (lf 9150621000632472748108) (lf 104465887019174) (lf 104465887019174)) (node (lf 123710025162959) (lf 972854492306014220) (lf 123710025162959) (lf 123710025162959)) (lf 3162411)) (node (node (lf 18143888187405) (lf 9150620983040286703660) (lf 18143888187405) (lf 18143888187405)) (node (lf 14295802051) (lf 1117015861346893920) (lf 14295802051) (lf 14295802051)) (node (lf 66528037642343) (lf 972886378143219782) (lf 66528037642343) (lf 66528037642343)) (lf 3359079)) (node (node (lf 88253503491431971867082756) (lf 8265060179407863906358) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6375989323) (lf 1130496974890811412) (lf 6375989323) (lf 6375989323)) (lf 679987) (lf 7114276871))) (node (node (node (lf 1155085) (lf 1035922479140667432) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 15033172058) (lf 4228259887) (lf 4228259887)) (node (lf 16711885015) (lf 1130512370872401982) (lf 16711885015) (lf 16711885015)) (lf 3252619)) (node (node (lf 99516339626131) (lf 1117024657037197352) (lf 99516339626131) (lf 99516339626131)) (node (lf 34638576115739) (lf 1008922873220038740) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101321377) (lf 1071961172301299734) (lf 15101321377) (lf 15101321377)) (lf 3359035)) (node (node (lf 2214846491) (lf 112162266251316) (lf 2214846491) (lf 2214846491)) (node (lf 12027736546106338197510) (lf 137997837049864) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1941613) (lf 3391859)) (node (node (lf 56627600613411) (lf 1035927976967716918) (lf 56627600613411) (lf 56627600613411)) (node (lf 1974479) (lf 138003205521430) (lf 1974479) (lf 1974479)) (lf 958565) (lf 8486276978811053899804)))) (node (node (node (node (lf 1204359) (lf 85769020981276) (lf 1204359) (lf 1204359)) (node (lf 2751782921) (lf 1008923970718318650) (lf 2751782921) (lf 2751782921)) (node (lf 48933972369477) (lf 1130500274231050272) (lf 48933972369477) (lf 48933972369477)) (lf 16577650871)) (node (node (lf 647215) (lf 126450682773544) (lf 647215) (lf 647215)) (node (lf 3959857203) (lf 16107044970) (lf 3959857203) (lf 3959857203)) (node (lf 104576584816600607743361050) (lf 1130534363252768862) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3162383)) (node (node (lf 14563844233) (lf 117659287601196) (lf 14563844233) (lf 14563844233)) (node (lf 69823216705567) (lf 9150611998930776129622) (lf 69823216705567) (lf 69823216705567)) (node (lf 107598678076773038304034852) (lf 7969849213937586257956) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3260747)) (node (node (lf 10625756950164884652048) (lf 1008905279020679220) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 118760544960648) (lf 1130507969201946632) (lf 118760544960648) (lf 118760544960648)) (lf 62129856929839) (lf 3408255))) (node (node (node (lf 9463472261) (lf 918820093004709916) (lf 9463472261) (lf 9463472261)) (node (lf 58827831894059) (lf 136347898544186) (lf 58827831894059) (lf 58827831894059)) (node (lf 48934106488855) (lf 1130496976098770982) (lf 48934106488855) (lf 48934106488855)) (lf 892989)) (node (node (lf 9731940489) (lf 1080976068271767592) (lf 9731940489) (lf 9731940489)) (node (lf 1098981675319574676) (lf 1117004865827717196) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 14832738461) (lf 972852293282758664) (lf 14832738461) (lf 14832738461)) (lf 3490077)) (node (node (lf 85232590957989897410068490) (lf 954857687458938924) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13356277955) (lf 126452293746778) (lf 13356277955) (lf 13356277955)) (node (lf 127008828350631) (lf 792726999885283370) (lf 127008828350631) (lf 127008828350631)) (lf 3277151)) (node (node (lf 15235063971) (lf 116560447045686) (lf 15235063971) (lf 15235063971)) (node (lf 13826089154) (lf 1130500272888872972) (lf 13826089154) (lf 13826089154)) (lf 1657386792662171752) (lf 14362402902))) (node (node (node (lf 1368199) (lf 9150593952646429409308) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307602444) (lf 14227947604) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 53332287348821) (lf 138000118644778) (lf 53332287348821) (lf 53332287348821)) (lf 69826975096895)) (node (node (lf 10403094675) (lf 1117015860944044072) (lf 10403094675) (lf 10403094675)) (node (lf 135252682399910) (lf 9150666036628746534988) (lf 135252682399910) (lf 135252682399910)) (node (lf 123160269340830) (lf 855771894291628054) (lf 123160269340830) (lf 123160269340830)) (lf 3309867)) (node (node (lf 85837127663781805736230924) (lf 1116987274044571692) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 125908377182403) (lf 1080989262411546724) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129454227497) (lf 1071978764487688286) (lf 62129454227497) (lf 62129454227497)) (lf 3359083)) (node (node (lf 125906229436579) (lf 8412670160794827784246) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449862223) (lf 1130514567077117972) (lf 7449862223) (lf 7449862223)) (lf 2056439) (lf 810733698323644444))) (node (node (node (lf 81000833945388945089052676) (lf 94566456066088) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 16107044954) (lf 7449468971) (lf 7449468971)) (node (lf 1777877) (lf 138001460822078) (lf 1777877) (lf 1777877)) (lf 3318163)) (node (node (lf 12147990677) (lf 98967589650476) (lf 12147990677) (lf 12147990677)) (node (lf 94905178124558541550665754) (lf 8855473099850629562452) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6913040483) (lf 792718203792261146) (lf 6913040483) (lf 6913040483)) (lf 3506491)) (node (node (lf 4228112411) (lf 123157382692916) (lf 4228112411) (lf 4228112411)) (node (lf 15503777987) (lf 137999716098084) (lf 15503777987) (lf 15503777987)) (lf 7315742765) (lf 3408249)) (node (node (lf 88859811120682653817520134) (lf 14362001466) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1974497) (lf 1130491477735243802) (lf 1974497) (lf 1974497)) (lf 2007269) (lf 7822230220953321111580))))) (node (node (node (node (node (lf 548869) (lf 7527091322972686172188) (lf 548869) (lf 548869)) (node (lf 126455045701766) (lf 868410) (lf 126455045701766) (lf 126455045701766)) (node (lf 5839167571) (lf 1130507970409906202) (lf 5839167571) (lf 5839167571)) (lf 8121147479)) (node (node (lf 918820095555379332) (lf 1116991671687872552) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 62125695672361) (lf 136354475212896) (lf 62125695672361) (lf 62125695672361)) (node (lf 2040025) (lf 1130514570432561222) (lf 2040025) (lf 2040025)) (lf 3383707)) (node (node (lf 99516339626117) (lf 7527091331768779194412) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094124061) (lf 1117009264277127252) (lf 4094124061) (lf 4094124061)) (node (lf 15369789603) (lf 7969849211738563002400) (lf 15369789603) (lf 15369789603)) (lf 3350935)) (node (node (lf 10805829787) (lf 136351522422836) (lf 10805829787) (lf 10805829787)) (node (lf 8486466157489704943750) (lf 138003608412254) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7315693613) (lf 3187075))) (node (node (node (lf 1597603) (lf 123155772080156) (lf 1597603) (lf 1597603)) (node (lf 2751766537) (lf 8456454202) (lf 2751766537) (lf 2751766537)) (node (lf 102762974726246480931749908) (lf 137999447556128) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1153058410315284696)) (node (node (lf 1302663) (lf 14362001448) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 16644030584) (lf 12282388643) (lf 12282388643)) (node (lf 6241869853) (lf 738665112659066888) (lf 6241869853) (lf 6241869853)) (lf 3326223)) (node (node (lf 14496727176) (lf 131952938975276) (lf 14496727176) (lf 14496727176)) (node (lf 1564854) (lf 1035945570495938646) (lf 1564854) (lf 1564854)) (node (lf 1099008066820014244) (lf 8191147093527231856678) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3490133)) (node (node (lf 15100813469) (lf 1116991671688314932) (lf 15100813469) (lf 15100813469)) (node (lf 58829040083011) (lf 137997836943368) (lf 58829040083011) (lf 58829040083011)) (lf 69826438324303) (lf 11543085063))) (node (node (node (lf 11074117765) (lf 8265096193911231774748) (lf 11074117765) (lf 11074117765)) (node (lf 11544125602) (lf 125358016593996) (lf 11544125602) (lf 11544125602)) (node (lf 65427317907479) (lf 1130514568285077542) (lf 65427317907479) (lf 65427317907479)) (lf 2056413)) (node (node (lf 11879456905) (lf 116555346772008) (lf 11879456905) (lf 11879456905)) (node (lf 4228309031) (lf 9150593979034708475980) (lf 4228309031) (lf 4228309031)) (node (lf 69825498701915) (lf 7010501415318493364236) (lf 69825498701915) (lf 69825498701915)) (lf 3277089)) (node (node (lf 10604470418) (lf 1116987273641672748) (lf 10604470418) (lf 10604470418)) (node (lf 14161600707) (lf 136347898544218) (lf 14161600707) (lf 14161600707)) (node (lf 1071983720075411622) (lf 8191264192615101841456) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3490145)) (node (node (lf 15235113123) (lf 126456051843126) (lf 15235113123) (lf 15235113123)) (node (lf 13758980237) (lf 137998105378828) (lf 13758980237) (lf 13758980237)) (lf 1007735) (lf 1106026))) (node (node (node (lf 9740061023700435124228) (lf 9150666010240467468316) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 103915728511117) (lf 123159664394326) (lf 103915728511117) (lf 103915728511117)) (node (lf 14564384981) (lf 1130514568956166192) (lf 14564384981) (lf 14564384981)) (lf 17249018097)) (node (node (lf 945853788618653843) (lf 125352782102568) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 8120606761) (lf 1008922871206723668) (lf 8120606761) (lf 8120606761)) (node (lf 53332690051161) (lf 999890383049900054) (lf 53332690051161) (lf 53332690051161)) (lf 3244337)) (node (node (lf 6936696433977169445004) (lf 819754094268170292) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15369543813) (lf 1117019159479009382) (lf 15369543813) (lf 15369543813)) (lf 59930564976683) (lf 3309935)) (node (node (lf 810742502000967812) (lf 1026920777310224438) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13893198023) (lf 137999715434518) (lf 13893198023) (lf 13893198023)) (lf 2056403) (lf 1026906483658653724)))) (node (node (node (node (lf 548883) (lf 8412535038512355262492) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 112156226453562) (lf 26940786663461) (lf 26940786663461)) (node (lf 14430150867) (lf 1130522264061280282) (lf 14430150867) (lf 14430150867)) (lf 8523800631)) (node (node (lf 139271) (lf 954863182198259752) (lf 139271) (lf 139271)) (node (lf 11216124826914795094032) (lf 131956697071716) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232909905995) (lf 1130522267282505802) (lf 52232909905995) (lf 52232909905995)) (lf 3260681)) (node (node (lf 7822230220957683957892) (lf 11543199788) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685058221) (lf 1117010363385856086) (lf 12685058221) (lf 12685058221)) (node (lf 59930430971973) (lf 747687705076613156) (lf 59930430971973) (lf 59930430971973)) (lf 3211591)) (node (node (lf 14966579355) (lf 8855355988668131672116) (lf 14966579355) (lf 14966579355)) (node (lf 1777863) (lf 137997836271624) (lf 1777863) (lf 1777863)) (lf 15906676941) (lf 3416479))) (node (node (node (lf 1409359877) (lf 136349911810076) (lf 1409359877) (lf 1409359877)) (node (lf 7046832169) (lf 126450951569466) (lf 7046832169) (lf 7046832169)) (node (lf 9003002018649834406036) (lf 1130500274499485732) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 140754200461528)) (node (node (lf 1187857) (lf 15435874344) (lf 1187857) (lf 1187857)) (node (lf 3557187605) (lf 8486457149184428113996) (lf 3557187605) (lf 3557187605)) (node (lf 6241820749) (lf 747672311913824264) (lf 6241820749) (lf 6241820749)) (lf 3227927)) (node (node (lf 32437539397651) (lf 8412634126500250615852) (lf 32437539397651) (lf 32437539397651)) (node (lf 1597507) (lf 1035951066443415642) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 855775195645329446) (lf 57731273252903) (lf 57731273252903)) (lf 3359067)) (node (node (lf 2885984291) (lf 100061598400566) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 1130488178260787212) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 131957436235982) (lf 12214919222))) (node (node (node (lf 13221798021) (lf 8855392004271011168284) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 136353133035596) (lf 1417261) (lf 1417261)) (node (lf 122609976631495) (lf 1130500274902138922) (lf 122609976631495) (lf 122609976631495)) (lf 2105533)) (node (node (lf 1450129) (lf 1026938369496236072) (lf 1450129) (lf 1450129)) (node (lf 34638307581975) (lf 9150611993433217990732) (lf 34638307581975) (lf 34638307581975)) (node (lf 105784551419033653416149022) (lf 792710507210866700) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227943)) (node (node (lf 51129505521691) (lf 9150611975841031946284) (lf 51129505521691) (lf 51129505521691)) (node (lf 1613893) (lf 123153758896224) (lf 1613893) (lf 1613893)) (node (lf 62129454243941) (lf 8781650074967428808752) (lf 62129454243941) (lf 62129454243941)) (lf 3424613)) (node (node (lf 55528357437477) (lf 12214845494) (lf 55528357437477) (lf 55528357437477)) (node (lf 8707854107422429315212) (lf 1130491477332590612) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1007699) (lf 1032203))) (node (node (node (lf 221195) (lf 94561892663336) (lf 221195) (lf 221195)) (node (lf 8707709976289488437388) (lf 131955757547606) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101272279) (lf 1071953476190060592) (lf 15101272279) (lf 15101272279)) (lf 3195139)) (node (node (lf 10537312403) (lf 131948912394280) (lf 10537312403) (lf 10537312403)) (node (lf 34638710399003) (lf 1008922871877861460) (lf 34638710399003) (lf 34638710399003)) (node (lf 1585320401323098144) (lf 972881979022753814) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3522869)) (node (node (lf 8117414155484147122316) (lf 9150404814656219037748) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125908377182341) (lf 1117024657037197418) (lf 125908377182341) (lf 125908377182341)) (lf 109412288176133265261609034) (lf 3457393)) (node (node (lf 1026919682631049348) (lf 8412724203990356328502) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 16040714439) (lf 138001460477974) (lf 16040714439) (lf 16040714439)) (lf 1728691) (lf 7895981168451274506268)))) (node (node (node (node (lf 1204357) (lf 918820090991296540) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 1008922871206674490) (lf 3288670247) (lf 3288670247)) (node (lf 14430134419) (lf 1130493677161185312) (lf 14430134419) (lf 14430134419)) (lf 16712130743)) (node (node (lf 385035) (lf 100062672109608) (lf 385035) (lf 385035)) (node (lf 16107577488) (lf 131956831289446) (lf 16107577488) (lf 16107577488)) (node (lf 104576584825608357357961290) (lf 118755511042136) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3244301)) (node (node (lf 84023517546408279781031942) (lf 1116987273641410604) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 1008923971389489238) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280612) (lf 7231916400593078714404) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3342663)) (node (node (lf 53328528777233) (lf 954862085505450036) (lf 53328528777233) (lf 53328528777233)) (node (lf 1613961) (lf 1130494775062216712) (lf 1613961) (lf 1613961)) (lf 62129856929895) (lf 3539325))) (node (node (node (lf 2483134469) (lf 8265060165114212745244) (lf 2483134469) (lf 2483134469)) (node (lf 32438747504683) (lf 8456585274) (lf 32438747504683) (lf 32438747504683)) (node (lf 1761367) (lf 1130525563267301412) (lf 1761367) (lf 1761367)) (lf 1007707)) (node (node (lf 2214731785) (lf 1032232) (lf 2214731785) (lf 2214731785)) (node (lf 93091568025196665124454420) (lf 954875279644983372) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101304989) (lf 792708308187611144) (lf 15101304989) (lf 15101304989)) (lf 3195163)) (node (node (lf 85231410240267290920763402) (lf 8486457131592242069548) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 6644359235) (lf 1117018059967332442) (lf 6644359235) (lf 6644359235)) (node (lf 108203214782563847118798886) (lf 999890383721447462) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490139)) (node (node (lf 11208532131) (lf 100062672142390) (lf 11208532131) (lf 11208532131)) (node (lf 113263389532354) (lf 1130496974353940492) (lf 113263389532354) (lf 113263389532354)) (lf 16040902862) (lf 9060565050))) (node (node (node (lf 319495) (lf 8412724189696705167388) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 123159530176596) (lf 24741897609229) (lf 24741897609229)) (node (lf 1108007568621101254) (lf 1130514568553513002) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 9445858999802391134396)) (node (node (lf 1812127763) (lf 7114276904) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974220161190) (lf 1035940072937799756) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123710025162911) (lf 1071933684510949388) (lf 123710025162911) (lf 123710025162911)) (lf 3195179)) (node (node (lf 51129505521677) (lf 1080958476085968940) (lf 51129505521677) (lf 51129505521677)) (node (lf 15369543875) (lf 1035953265735155812) (lf 15369543875) (lf 15369543875)) (node (lf 62129454243881) (lf 999907975907491910) (lf 62129454243881) (lf 62129454243881)) (lf 3408231)) (node (node (lf 88255274378863047984037892) (lf 8412634131997808754742) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449731147) (lf 1130500273425743892) (lf 7449731147) (lf 7449731147)) (lf 111830139851395718072385586) (lf 9060728922))) (node (node (node (lf 24740152582149) (lf 94565113888808) (lf 24740152582149) (lf 24740152582149)) (node (lf 7449485359) (lf 15301640282) (lf 7449485359) (lf 7449485359)) (node (lf 15101272277) (lf 1130514569895690302) (lf 15101272277) (lf 15101272277)) (lf 3260675)) (node (node (lf 117108525670547) (lf 131949851967528) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638576050203) (lf 1026937270387376212) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272225) (lf 118754235842582) (lf 15101272225) (lf 15101272225)) (lf 3391803)) (node (node (lf 2214846487) (lf 116560312827956) (lf 2214846487) (lf 2214846487)) (node (lf 12027736550504854511622) (lf 137998105485324) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 7584194667) (lf 3424627)) (node (node (lf 56628540153895) (lf 1035927978309894198) (lf 56628540153895) (lf 56628540153895)) (node (lf 1843405) (lf 138003608223766) (lf 1843405) (lf 1843405)) (lf 958549) (lf 9150359765465805717532)))) (node (node (node (node (lf 1335431) (lf 112160655638556) (lf 1335431) (lf 1335431)) (node (lf 7046766631) (lf 117656200593466) (lf 7046766631) (lf 7046766631)) (node (lf 48933972369429) (lf 1130507970812559392) (lf 48933972369429) (lf 48933972369429)) (lf 2039929)) (node (node (lf 81605370723245044590002182) (lf 136347495383080) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959873587) (lf 16643981418) (lf 3959873587) (lf 3959873587)) (node (lf 1810525) (lf 138004682096744) (lf 1810525) (lf 1810525)) (lf 3211535)) (node (node (lf 14563942537) (lf 11543461932) (lf 14563942537) (lf 14563942537)) (node (lf 11732412989545260630046) (lf 1026938371241181270) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1099008066820260036) (lf 972867686445547556) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3457357)) (node (node (lf 1297089471455674384) (lf 98963160776756) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1663051) (lf 1130512367248523272) (lf 1663051) (lf 1663051)) (lf 69826572574823) (lf 3441023))) (node (node (node (lf 10000343173) (lf 8855355975473992138780) (lf 10000343173) (lf 10000343173)) (node (lf 90067113590792198824411146) (lf 116561923440716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232641470535) (lf 1130500274633703462) (lf 52232641470535) (lf 52232641470535)) (lf 761917)) (node (node (lf 10805715085) (lf 1117004865827602472) (lf 10805715085) (lf 10805715085)) (node (lf 1098977826827436180) (lf 8412724216084984234060) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1008927826794610844) (lf 1071931485487693832) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3522845)) (node (node (lf 87421711769747) (lf 963864884297777196) (lf 87421711769747) (lf 87421711769747)) (node (lf 13624713411) (lf 131948912394330) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 7969849217236121141290) (lf 131407143297191) (lf 131407143297191)) (lf 3318163)) (node (node (lf 11476983971) (lf 117659958689846) (lf 11476983971) (lf 11476983971)) (node (lf 1679437) (lf 1130507969470382092) (lf 1679437) (lf 1679437)) (lf 13577312605488510992432) (lf 15033491552))) (node (node (node (lf 1630343) (lf 9150611967044938924060) (lf 1630343) (lf 1630343)) (node (lf 97318390292645) (lf 131955623329876) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526426882133) (lf 1130534359763107882) (lf 66526426882133) (lf 66526426882133)) (lf 69826438225983)) (node (node (lf 12013707411) (lf 123153758814248) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220161190) (lf 8412679184486756958292) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 123160269275294) (lf 765702099425329174) (lf 123160269275294) (lf 123160269275294)) (lf 3440941)) (node (node (lf 88521223397525) (lf 819754092120686644) (lf 88521223397525) (lf 88521223397525)) (node (lf 14295867589) (lf 1117018059967381604) (lf 14295867589) (lf 14295867589)) (lf 66527500738601) (lf 3391851)) (node (node (lf 99517413499013) (lf 963870381855916086) (lf 99517413499013) (lf 99517413499013)) (node (lf 1695947) (lf 1130525562193559572) (lf 1695947) (lf 1695947)) (lf 2023651) (lf 10469310492))) (node (node (node (lf 81000834017446539126980612) (lf 98959939239976) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 16643981402) (lf 4228243495) (lf 4228243495)) (node (lf 16711885013) (lf 1130534361105285182) (lf 16711885013) (lf 16711885013)) (lf 3350935)) (node (node (lf 14295474325) (lf 7527082324569524437036) (lf 14295474325) (lf 14295474325)) (node (lf 94905178115550791936065562) (lf 1035944470984310868) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 7181475939) (lf 7969849208440028119066) (lf 7181475939) (lf 7181475939)) (lf 3522875)) (node (node (lf 6375596059) (lf 125356405981236) (lf 6375596059) (lf 6375596059)) (node (lf 15503843527) (lf 137999850315814) (lf 15503843527) (lf 15503843527)) (lf 7584194661) (lf 3424633)) (node (node (lf 88859811120685952419553286) (lf 737338) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1843345) (lf 1130493676758532122) (lf 1843345) (lf 1843345)) (lf 2007253) (lf 810733700873879580))))) (node (node (node (node (node (lf 548871) (lf 7822239228152575868956) (lf 548871) (lf 548871)) (node (lf 1035927981061849222) (lf 16107044922) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107603027) (lf 1130511268944838682) (lf 6107603027) (lf 6107603027)) (lf 8121147447)) (node (node (lf 918828891648401540) (lf 98964502642728) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11215841098488869093392) (lf 15033417824) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52233044189259) (lf 1130525565549002822) (lf 52233044189259) (lf 52233044189259)) (lf 3178761)) (node (node (lf 117108525670533) (lf 8412535047308448284716) (lf 117108525670533) (lf 117108525670533)) (node (lf 4094074925) (lf 1035945568885227606) (lf 4094074925) (lf 4094074925)) (node (lf 15504007363) (lf 972865487422292000) (lf 15504007363) (lf 15504007363)) (lf 3547567)) (node (node (lf 12819112095) (lf 12080627764) (lf 12819112095) (lf 12819112095)) (node (lf 1630405) (lf 138004682154094) (lf 1630405) (lf 1630405)) (lf 7315497005) (lf 3219847))) (node (node (node (lf 873787397950718084) (lf 125354795368476) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 7046766629) (lf 1117015860944044090) (lf 7046766629) (lf 7046766629)) (node (lf 102762974726248130400518164) (lf 1130534359092019232) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 140754200477940)) (node (node (lf 1695879) (lf 737320) (lf 1695879) (lf 1695879)) (node (lf 12282388627) (lf 954875277229064268) (lf 12282388627) (lf 12282388627)) (node (lf 6510321749) (lf 6494001586253917896712) (lf 6510321749) (lf 6510321749)) (lf 3178773)) (node (node (lf 14496825480) (lf 136350985551916) (lf 14496825480) (lf 14496825480)) (node (lf 1564830) (lf 117656200757334) (lf 1564830) (lf 1564830)) (node (lf 1892455) (lf 792724800862027814) (lf 1892455) (lf 1892455)) (lf 3539285)) (node (node (lf 1008894837821505680) (lf 98964503085108) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 58829979623499) (lf 1130534357481406472) (lf 58829979623499) (lf 58829979623499)) (lf 69826438324271) (lf 12080701492))) (node (node (node (lf 13221601413) (lf 8412670146501176623132) (lf 13221601413) (lf 13221601413)) (node (lf 1409195) (lf 126457528238156) (lf 1409195) (lf 1409195)) (node (lf 103367511432038939215151174) (lf 1130525563401519142) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056381)) (node (node (lf 1187977) (lf 1117009263874179112) (lf 1187977) (lf 1187977)) (node (lf 4228309015) (lf 1008918475173527628) (lf 4228309015) (lf 4228309015)) (node (lf 53332690034719) (lf 738667311682322444) (lf 53332690034719) (lf 53332690034719)) (lf 3195173)) (node (node (lf 1286173) (lf 8486529189186280128556) (lf 1286173) (lf 1286173)) (node (lf 15235342531) (lf 9150612004428334268512) (lf 15235342531) (lf 15235342531)) (node (lf 1108012517094375590) (lf 972874283515314224) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3514795)) (node (node (lf 1351717) (lf 12214681654) (lf 1351717) (lf 1351717)) (node (lf 112713566560397) (lf 1130534357749841932) (lf 112713566560397) (lf 112713566560397)) (lf 974947) (lf 16643981319))) (node (node (node (lf 1188972292932182022) (lf 1116978477951549468) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 8707709976289488486564) (lf 125358687682646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14564384981) (lf 1130525564072607792) (lf 14564384981) (lf 14564384981)) (lf 17249018081)) (node (node (lf 1220629) (lf 126450951569448) (lf 1220629) (lf 1220629)) (node (lf 171531867439156) (lf 1117009263874228308) (lf 171531867439156) (lf 171531867439156)) (node (lf 53332690018337) (lf 91266444738582) (lf 53332690018337) (lf 53332690018337)) (lf 3309873)) (node (node (lf 8117288054694580748428) (lf 8412535051706494795828) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 125908377247941) (lf 126452293779558) (lf 125908377247941) (lf 125908377247941)) (lf 61030076801099) (lf 3375473)) (node (node (lf 1026919682631049378) (lf 1035927976699183158) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 14966972619) (lf 137999849668630) (lf 14966972619) (lf 14966972619)) (lf 2056371) (lf 1116978477548240924)))) (node (node (node (node (lf 548899) (lf 8486322014807327686684) (lf 548899) (lf 548899)) (node (lf 2751782949) (lf 112157300195386) (lf 2751782949) (lf 2751782949)) (node (lf 14295916739) (lf 1130525562596212762) (lf 14295916739) (lf 14295916739)) (lf 7986798679)) (node (node (lf 253969) (lf 963870381587218472) (lf 253969) (lf 253969)) (node (lf 132503030833297) (lf 136354743648356) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232909905947) (lf 1130525565817438282) (lf 52232909905947) (lf 52232909905947)) (lf 3293449)) (node (node (lf 10256632915856606773254) (lf 94564040261676) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12685058205) (lf 117656200626262) (lf 12685058205) (lf 12685058205)) (node (lf 57731139018789) (lf 7010528450110397169700) (lf 57731139018789) (lf 57731139018789)) (lf 3227975)) (node (node (lf 14966841503) (lf 7896161325630509187124) (lf 14966841503) (lf 14966841503)) (node (lf 1630345) (lf 1130488177992351752) (lf 1630345) (lf 1630345)) (lf 15906676909) (lf 3441021))) (node (node (node (lf 2483101701) (lf 10470015004) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128457) (lf 1080990361923141690) (lf 57727649128457) (lf 57727649128457)) (node (lf 9002984002601856041108) (lf 1130507971080994852) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 2056315)) (node (node (lf 1140957193) (lf 868392) (lf 1140957193) (lf 1140957193)) (node (lf 4094074917) (lf 954875278302806092) (lf 4094074917) (lf 4094074917)) (node (lf 6241820701) (lf 7010555456314998652936) (lf 6241820701) (lf 6241820701)) (lf 3277079)) (node (node (lf 50029725442067) (lf 918828889097732140) (lf 50029725442067) (lf 50029725442067)) (node (lf 4765294659) (lf 1080987063388209242) (lf 4765294659) (lf 4765294659)) (node (lf 56631493189671) (lf 8781505954281794551846) (lf 56631493189671) (lf 56631493189671)) (lf 3391835)) (node (node (lf 2886000675) (lf 1008906378532044854) (lf 2886000675) (lf 2886000675)) (node (lf 99740291179273090748661770) (lf 1130491476795719692) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16108085478) (lf 12214255627))) (node (node (node (lf 7231862348606289805445) (lf 9150539909450900865052) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131685) (lf 13691240524) (lf 26941055131685) (lf 26941055131685)) (node (lf 999917878962176198) (lf 1130507971483648042) (lf 999917878962176198) (lf 999917878962176198)) (lf 1941725)) (node (node (lf 1204243) (lf 1035945568885194792) (lf 1204243) (lf 1204243)) (node (lf 65425170161687) (lf 1035940071595622476) (lf 65425170161687) (lf 65425170161687)) (node (lf 105785658228184424664121374) (lf 8781442889593360089100) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260711)) (node (node (lf 15944730714125) (lf 1026915281496997932) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 9150666047623862812768) (lf 55531042086981) (lf 55531042086981)) (node (lf 66527500755045) (lf 1071953475720249392) (lf 66527500755045) (lf 66527500755045)) (lf 3457381)) (node (node (lf 55528894308389) (lf 7822338321638029361206) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695823) (lf 1130493676355878932) (lf 1695823) (lf 1695823)) (lf 811091) (lf 1035945568885194763))) (node (node (node (lf 352267) (lf 11543085096) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 136353804124246) (lf 3288719403) (lf 3288719403)) (node (lf 16711885015) (lf 1130534360165761072) (lf 16711885015) (lf 16711885015)) (lf 3219847)) (node (node (lf 12147925139) (lf 136347495776296) (lf 12147925139) (lf 12147925139)) (node (lf 33539064422427) (lf 8855446078252865290324) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101321433) (lf 999903577189629974) (lf 15101321433) (lf 15101321433)) (lf 3178809)) (node (node (lf 8117414157133615890572) (lf 819754096684089396) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630279) (lf 136347898544234) (lf 1630279) (lf 1630279)) (lf 109412288176133265261609002) (lf 3482023)) (node (node (lf 1368103) (lf 9150593966940080570422) (lf 1368103) (lf 1368103)) (node (lf 16040845519) (lf 138001997414422) (lf 16040845519) (lf 16040845519)) (lf 9224480056518695862450) (lf 774704903854850076)))) (node (node (node (node (lf 1335429) (lf 85767947239452) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 1117009263874179130) (lf 26940786663433) (lf 26940786663433)) (node (lf 963886882651390098) (lf 1130494776672829472) (lf 963886882651390098) (lf 963886882651390098)) (lf 16577781975)) (node (node (lf 647179) (lf 100064014286888) (lf 647179) (lf 647179)) (node (lf 1466419) (lf 136354877866086) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357961242) (lf 1130534362850115672) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3260685)) (node (node (lf 10805747849) (lf 112161729380396) (lf 10805747849) (lf 10805747849)) (node (lf 69823216705591) (lf 8855446079352376918102) (lf 69823216705591) (lf 69823216705591)) (node (lf 107598678058756990325784612) (lf 7969786163542802956324) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3195211)) (node (node (lf 1297054836638056464) (lf 8265105214304626065460) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14564237449) (lf 1130496974085505032) (lf 14564237449) (lf 14564237449)) (lf 69826572574827) (lf 3359103))) (node (node (node (lf 2483200005) (lf 8412634117704157593628) (lf 2483200005) (lf 2483200005)) (node (lf 58827026571307) (lf 1117024657037197370) (lf 58827026571307) (lf 58827026571307)) (node (lf 52232775721031) (lf 137999715991588) (lf 52232775721031) (lf 52232775721031)) (lf 1007675)) (node (node (lf 3288473609) (lf 954875276826345512) (lf 3288473609) (lf 3288473609)) (node (lf 103915996881045) (lf 9150548943038434689100) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832804045) (lf 7969849198544423469064) (lf 14832804045) (lf 14832804045)) (lf 3244315)) (node (node (lf 85232590831888008332066826) (lf 954857686116761644) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 5570650179) (lf 126450951569498) (lf 5570650179) (lf 5570650179)) (node (lf 108203214755541699262988326) (lf 8781650069469870669862) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3539291)) (node (node (lf 11476967587) (lf 100064014319670) (lf 11476967587) (lf 11476967587)) (node (lf 13826097355) (lf 792710508083281932) (lf 13826097355) (lf 13826097355)) (lf 1974385) (lf 9060728890))) (node (node (node (lf 581639) (lf 8486511165991677591580) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 125358553464916) (lf 26941055082509) (lf 26941055082509)) (node (lf 1108007568553951430) (lf 1130522265135022122) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 69826975227999)) (node (node (lf 3422773267) (lf 136347495645224) (lf 3422773267) (lf 3422773267)) (node (lf 135252682399922) (lf 1080976068272013388) (lf 135252682399922) (lf 135252682399922)) (node (lf 123160269340878) (lf 7010510426915794632724) (lf 123160269340878) (lf 123160269340878)) (lf 3244331)) (node (node (lf 85837127663781805736280084) (lf 1116987273641803820) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 117111747289283) (lf 8855473108646722584676) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500754985) (lf 8781650087062056714310) (lf 66527500754985) (lf 66527500754985)) (lf 3424615)) (node (node (lf 99517413499043) (lf 8855355989767643299894) (lf 99517413499043) (lf 99517413499043)) (node (lf 6375989319) (lf 1130507970007253012) (lf 6375989319) (lf 6375989319)) (lf 2056437) (lf 126452897923174))) (node (node (node (lf 42334217805837) (lf 1080958476085461032) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 15435874394) (lf 3154468903) (lf 3154468903)) (node (lf 15101272277) (lf 1130522266477199422) (lf 15101272277) (lf 15101272277)) (lf 3285391)) (node (node (lf 117110136283283) (lf 136347898544168) (lf 117110136283283) (lf 117110136283283)) (node (lf 32439015923739) (lf 9150611997831264501844) (lf 32439015923739) (lf 32439015923739)) (node (lf 9445746397716005191840) (lf 7969741122048971030554) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3440955)) (node (node (lf 4228128799) (lf 117659824472116) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768159698950) (lf 16845283350) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 7315742821) (lf 3252619)) (node (node (lf 88858040197222780681601030) (lf 13690830906) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1974477) (lf 16845176854) (lf 1974477) (lf 1974477)) (lf 958517) (lf 98966515908636)))) (node (node (node (node (lf 1597575) (lf 116558702215196) (lf 1597575) (lf 1597575)) (node (lf 57727112241161) (lf 123151745499194) (lf 57727112241161) (lf 57727112241161)) (node (lf 48933972254741) (lf 1130512368859136032) (lf 48933972254741) (lf 48933972254741)) (lf 8121147481)) (node (node (lf 1187975) (lf 8456192040) (lf 1187975) (lf 1187975)) (node (lf 12282405043) (lf 1032298) (lf 12282405043) (lf 12282405043)) (node (lf 6510321755) (lf 747672307484508168) (lf 6510321755) (lf 6510321755)) (lf 3244303)) (node (node (lf 10738630792) (lf 123156845821996) (lf 10738630792) (lf 10738630792)) (node (lf 11732696719070832476190) (lf 1035945569153761366) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1099008066820260004) (lf 7969759143044550311974) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3375445)) (node (node (lf 10805829789) (lf 1008905279691817012) (lf 10805829789) (lf 10805829789)) (node (lf 50033081294923) (lf 1130514566271811592) (lf 50033081294923) (lf 50033081294923)) (lf 69826572574799) (lf 3506559))) (node (node (node (lf 11074084997) (lf 9150503880653881835548) (lf 11074084997) (lf 11074084997)) (node (lf 90068884478223274941366282) (lf 117661435084876) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 52232641470487) (lf 1130507971215212582) (lf 52232641470487) (lf 52232641470487)) (lf 14020074998952721350716)) (node (node (lf 11879456909) (lf 963886874261880872) (lf 11879456909) (lf 11879456909)) (node (lf 9002857884217955877012) (lf 8486511192379956658252) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826911) (lf 738667307118805004) (lf 1826911) (lf 1826911)) (lf 3178785)) (node (node (lf 86871888846994) (lf 9150548925446248644652) (lf 86871888846994) (lf 86871888846994)) (node (lf 14161584323) (lf 136347495776346) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 7231979457584931782704) (lf 135805189808295) (lf 135805189808295)) (lf 3375457)) (node (node (lf 12013854883) (lf 12214550582) (lf 12013854883) (lf 12013854883)) (node (lf 42336231399437) (lf 1130512367516958732) (lf 42336231399437) (lf 42336231399437)) (lf 1657386792662171696) (lf 15301927012))) (node (node (node (lf 1122313) (lf 9150620974244193681436) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 136353669906516) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526963769431) (lf 1130507971886301232) (lf 66526963769431) (lf 66526963769431)) (lf 14093884496544902529118)) (node (node (lf 14161191059) (lf 1035953265466703912) (lf 14161191059) (lf 14161191059)) (node (lf 3691421737) (lf 8486466160781729382484) (lf 3691421737) (lf 3691421737)) (node (lf 1008928926440472734) (lf 792723697592205334) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3457325)) (node (node (lf 88521223397517) (lf 100067638165556) (lf 88521223397517) (lf 88521223397517)) (node (lf 15369609413) (lf 9150666049822886068324) (lf 15369609413) (lf 15369609413)) (lf 66528037642281) (lf 3441003)) (node (node (lf 125906229502117) (lf 9150548930943806783542) (lf 125906229502117) (lf 125906229502117)) (node (lf 1695943) (lf 1130534358286712852) (lf 1695943) (lf 1695943)) (lf 2023635) (lf 918820090991149084))) (node (node (node (lf 95118293049477) (lf 12080021544) (lf 95118293049477) (lf 95118293049477)) (node (lf 7449468967) (lf 1032282) (lf 7449468967) (lf 7449468967)) (node (lf 16711950553) (lf 1130514570298343492) (lf 16711950553) (lf 16711950553)) (lf 3449251)) (node (node (lf 12147925125) (lf 810742498040643628) (lf 12147925125) (lf 12147925125)) (node (lf 1548349) (lf 1117009263874359380) (lf 1548349) (lf 1548349)) (node (lf 7181492323) (lf 6494001599448057430048) (lf 7181492323) (lf 7181492323)) (lf 3211583)) (node (node (lf 4228112407) (lf 126455917625396) (lf 4228112407) (lf 4228112407)) (node (lf 15503909063) (lf 138000118751274) (lf 15503909063) (lf 15503909063)) (lf 7584194637) (lf 3449251)) (node (node (lf 88859811120685952352403462) (lf 15033172026) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1974417) (lf 1130494776270176282) (lf 1974417) (lf 1974417)) (lf 2007221) (lf 8264952078723155656732))))))
set_option maxRecDepth 524288 in
private def p29256 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9d403680d500a60f6c05c809d0d3e19cc35686b90649001e32386430476099c01c8017004200946ea86ab064e02840548171031e061c043808307760ef40a3823500423754037827b10e6001c1108c0318ce319406a83db092215a41d88237026d19be13d806f07aa15a44a1823f0daa19bc34e809d01722fec2488c22800f30b45fe8c15186a30cc06a80b9000d226e1108225173121ce5f5822117c908d611a8be88d57005c32386430476099c01c832504021aac44d887317d237b404383bd1b6a00941dd80211baa08ec6008179002e016c04180ab028e063c0c382349137005c47388f10b3a23b40608de690e708e444f85a111351aae43a887b0b4221ca11acc19189a300462c8c55017209d403680d5000f0f6c24880068073191c32182351bc236dc01c8267047706f41254039864a08d411d8de11872097c62e81ad05862fe402987ed184e374c6fa810f0d5619bc336806f1bf637f401c802f19060e545d34dfd80220cb41dc8c9306620ccc6418387191537ee0d6806f07920f146418c9300720cc40084df98a4e0dda6fbc18b064d37d606780d51baa304a6f9c27100aa027434f8673064a1b3416181f69bc308ec11a826104c63174637806f04de0c9c0b8818f030e326c5fc8c271b86014c05c809d0d3e19cc3668de1189608546e88df185860c926f0c32702e208ec11a826118ba01bc1318c6f04de063c64d8dc317f2014c0c38c270172027434f86730d5a062c60980d5014a06d4431c2030d730b0c08741ed83da373a0afc15f02811ace1be854084772f1c3f68c27016201ac32386450d66317435c8327014a063c0c58c9b17f2304c0b5814b01aa014c6e18dd31bc2027413b8c4b04060b0c08786a90d5619ac33786bf0d6a066409b8135098a08ec43146b9864e2f1c11a87ed184e00846ea8c1302961acc62e86470c8609ac0da8c4b04ee015401280b11ba601ac054818f0776326c5fc8c931b86035424886b88d672f1c11a8def0fda309c0588dd300d6093412e824b1872008401280351baa304c0a580790d2219ac35983270152063c1dd8c9b17f2324c06a8491026d37be32386431bd609a26f6c0a1064d37ae136871b836e092a0f6cdc303d908d63f682348d7304dc04e86b50cef1e1c34e4007826e1ad435c866f0cee1a7438d809d000e0eb23f6c187064d08d63f6824718ba01bc6138dd3064e02840c7818b19362fe46098dc31b8e035411a80b1016a2f1c5d3803b010e0ef41e283c91926320c2488331026e0eb411bc6b90ec61c6a11ac0d500a601bc6f0809d046a08dc51a813514461acc262866b0d7e06626f0c0d500a637826f4c06f04de02e40cb809d1b921afa6f3c3f7010d36fe2f385db00b60b646df4de58cd61a1c0304de381aa02746f0c69b0d3a1a7c335866f0ce61afc35a86ad033204dc26081109bab062c0a249418d16019a49ec6af0ec61b3a3f7c10f00c21aa43c286868fdb0c9c3f787ed12811fbe6ea85e50bb602840c7818b030e326c5fc8c1301aa1fbc64983431916115c221893c9b6f36dc1924ddf8f321dc24a0c5e50bb6063c0c58c9b17f2304c2488c930686322c22b8443128137761e283b69bb71ac40d781f70cf61b423f6c6470c8a17942ed80a10152063c0c581871936304c61384cb0922371c6498343076e115c3f683c502d537661a184568ebb1e343ae4dd78da2027433d86a283db35ec64d41e783ce005c0f64dd582e20c9a6e9c17517f137460d781f69b9f0a1c6e6c09d1b971b8c6e4c7850d351fbe6098c271b8e370c03686470c8a12443f7813702d605a435c8043010e19dc1de871b075a0cc41e48c829b8f051c0a4814b17be2f1c6e2c0430105370e1eb83d31b83322c1a18c929b7f02941954dbd88da11426ddc05b1b7306d4101476d80b606d410246818d021db26b5c6010cc21d9e6b586228d0b006401281e48cff1e5c3ce86850cfe1d9c3ab85bd042a14d26dbc5e70bb60b626dac0a9064d36ce2fe835d096e10aa6d8c1bf038217ba6d7c5f908f21892341c6830f0536b609881569b5718046cd4da9861e03ec6d3c5ff053e0aea6d2c18f064d367e6cf84ea9b4717e43328624837306e40134da18c1a198a6cfc7210f1a1d026cec5fd081a119c25c80fd0859366e31886628eeb1dd42ea47238efe1c8a396c7990e59366606482909b2f17e431247298f321ca2374c77f0dd13656318865f0b761e5c3cc87669b2713a46c8c77d0efe1d0a1f2c5fb0a3a193c215434387ca0d0c1dd462d8cce18b26c7c6cb0f0a1b8a6c2cd850c5536363888d8b8ec61aba6c4c57d1b0f17cc28d81bb8c7e1d343bf878e837306e40dd85ee9b0b184c26b4d8381be105a26cc18909b13606308862a9aff027c05281a69afb17e4316445581de075c013444f88aa177c22744db973e12445d143b5867a0ed226bc4db0152135a6bdc18909e60f8426e43b587860f741da4d7983c6076c0134d77892a18fc3968d758f321e22122c1bd048935ce3bd874b8f1a1d2a6b8c2591adf18fc36f876f0f2135b624f849687fb0fc41fe80aa9ad71de46b4c7990f2d359e2f485df0406151a570cae115de117458b4ae188be11845704d6590560c145034d63861624926b0c40f0822009a2cdc5990b3602726afc49f0c6a130420484949abb357417189bd08be27026aec8a508be22a2311c5f10c45) (ReplayFast.packedGroup 6 0x2a74414847d01d2296a711c0bf04c6388a74bc5e70bb63a563f682d69d27175c2ed86410c522a72748c0e70bce191c2eb82bb130119e636d80110e7a19e2747c0a9031a16c45fa865d17f13a3631f877b0f1a1e2a745c5db0bca115a744c09d046f08dc0314e87802a00ec0b78142964f1d8c3504b158872139c58a49a786660dc24d2c46909ed266673a8998933f17042d846838d061c924cec6470c8a02840c2899f052126664e389a7064a301432385d70bce26644ce82ba933f098c0b7499d81de03ec0a14999915e175c2ed862f0c820b8c16f899d134a18a423984831332267c20484cb0cc635b43cd872f8f1a1cba4d3c8af134e0b8c5b749a7968222bc32385d70bce176c32082df0c52269c239848305762c9c26b8b4d01de03ec2608143181d1df63bf877c8e431e343904e85877631d2741c24b189d39d673a8a049d030b5473a4e7f80aa37440fb8e05180139d673a89c69cfb149c73dc28d0b6e16b2331c60b0992198a73ccc7507aa31f273bc03100c939d618b8a9e9ce306140af4e6f805600b45de8bd702c3036c0b08142979f0a7418b82fa82c702f40b1487b8792021a3cbc7990f2e36aa43ac2831cde00e4738887b10ea165c5e788769ce730042b48c0a9ce30a0c7378007042a08b46244e6f9cde0c9a26dc4db171d39be2ed85e50152063c2da8db70a7a115c494886f123a246c2658e6d845a3262735c5e30bb639a62a385b49ccf0f8c0554e6584de09c461d4e6387de1372730c05300ce2e5a723c3d707a6391a72fc2231851397605d8e18975302846e2414f829e39745d48149175939760a9814b1795053e5e68bfb029e2eba71ece3d17c205cc5f14e4f821e03540688bca8cef08fc04e86770da938e67278e391769396e62a834318a537ce0d78df29cb30edc71f83bd005601ea72bc0551ba207f42988c529cab043c5f44e53816e02cc5c44e51841a085c5c94e4f84ae09446154e4d8eee1a2a71bc055042e38da725c569188939261ea83d91c8f31141a18c429c8b014c04e89430229390e21a844309c2311a379c7990de5390616489f29c7f0d0c1db83c5177d2d8e2948b6298c302e405b8b9095272a4c630859d153d38f60ba817917f538ee21c8b089c73093c5d84e37805a018271ac5e70bb6061c16c832a9b9b31142988c84851337341444e338a6214ac6444e3197fe302c2988343181138be6218e2d8a5231226bac5d50c7e35d43b84e299c52198a715c5f11b5638a631f8d750f2d389e6b487489bbf17546ef87489c4b0304711c045010538861c78b9e9137226c3664e1f8b2e2cea70ec1730296027403d8e1b8d361e143484e198076020a70bca310b2e28b270ac6470c8a00ec01e816c92a3165c4a84ddd87ba377233ec3d507b2321233dc715013a19f4352466b8d961b44335867b0d0e1c4c3d24e1380ca000c0fc46738ce61a7c04e4e11813a1a6c34f866b0ce61a1c38787a58f4a0192707c09d06e61a7c706c7770e1d382e13082469c13316c3108c569c0f015402b8c429c0b06a41254e03835e07e2700c0071b6d37fe199844306ed37f62958c6a9beb00841254dd582be306a6e9c3d507b223c6632834318c519be6bd8c1a84eb0d0c6434007800e37bc12380390cde2ed43f682748723033c06a8dd5180109d662680b300d609d460c832702e2063c0c58be918b20e44600466f8072001c6f786470c8a01bc13d8dd30fda0c9419382c302e2063c0c5816b11e209446fe83db016609443378be31bea2f826fecc23181e37d60a587ea8cdf014c13d806f013a1a7c33986ad021e19bc06a8c0e8cdf014c087811300160354221866f18120d0c60548f1975e2eac5e18bad0172014c1ed80d511e1379e02980b70456027434d869f0cd619cc34386ad1bc70184000810e85170a2c04e4dd38072001c5dd87ed1ba537861ee80aa9ba709ec0378c1b064e02c40b8818f03162fac6338c0307230f6c0a586b8800f001c01c832702e2063c0c58187064a0b0c1c84dc992860272478c8f1013936d63bb86ac9b1716e4630caa31536168454a43918722190432185c3115e22d42cb88b0979f190c32085c292871ab444dc7770d3d0e4611d81b5008a016c1028391113523c63508d8b021d0e462f185db0a820e44473c22b045a2e921c8c6430bc6175c1bd83910716009c091851d01de07aa44dc2350bc6176c60d8c03189a2fac633827b00a603541ed810f0d5a19cc34f809d016a2e641c785408dcf110c584428b8d460a2c33d86e690e705e40be8bf48f4b00141b946d38ad22fc211ac06d00de3002003c007064d058e0b18dc4811b1e143544007800e191c321823b04ce016c01c86450bc6176c0508171031e062c0c3823500de09ec369808d040a226c01d808302d203b4013837b0a811b4e6168be517fa305461a80b907b61ae40a381490106010c5e7408d807208ec11a827b00de061c0c5818f02e20284323864304ce178c2eb808d1836300c5f58c6707b61aac5cc803b010e0f141e48c650a4631842b484911666143c63546b980a6378a355c053005e02d4030809d046f3724343408d807208ec11a81ad030e062c0c781710152191c3218267049e08dc04680b90cde3774610423784f601bc11b86e30cd61a6c369823f0f4a24a42d2809c846f09ec1434235830e062c0c78171189a30045f48c591832)) (q (ReplayFast.packedGroup 6 0xbc76f8c1d016a01841148c7a9dc30a0462e4edf858e054a76ec5691d993b6e0a9818b1db60b1c6174edb858602946dc4ed98476190432185b70b8614f46298c6318e609e476bc0b705193b561638c749da70fdc1db4e8f8586054c0c580511d1e0b1c6fc4ec7815201446198343077630c4196844306e137e605480a518ea0d0c1dd8c73004a0cb42218df904153a3e11d815302562f2c0c58e8f0ad23af61638c4e9d1f0b0c0a9818b00a23a3c75e8ec70a4e37fc768853d058e31ca768c2c718f93b1e05480a5041616d40da8c389d7b01c411d8153030a062c0b880a91d8e16d4038823b00a2149c6ff853d18e6307c75e8c529d8f31f46138c5d1d7b09e43554e8f814a01441018209036a149c6ff868d187208a464e468d8a7a30c41148c8882a702540958bcb030a06340c5817100a22f9c5f18bed17ea08ec05a8e5917d201bc13c809d0d361a7c3c287770d0e1c3c0a982c31d1e2fc42b48bf90d1a1e92747c0a9014a01441a183bb17de0094196820b133b149c1b94153831a2fd472c818b17da02545f3823b17d209e40c28be3016a05c4028806f013a1a843b187030d3e1ddc387869b0f0a1a1c0a987a51d8e2fe23d8c52704091e9605480510b6a14f429387a517dd054e0a98beb045e2fda0a9c18d17ea39640c58bed012a2f9c11d8be904f206145f180b502e20144037809d0d461cf43b280a9014a054c5f281b5040a149c75f80a10cba16a42db82948d1b02545f380a51b722f940a9c22917ed02560958bcb030a06340c58171015201442f385db03de0b7404a868d17c62fb45fa80b504fa39643d88ebd133a02745d5869b0d3a1a7c01587850f0e1ddc348866d0d9a378c1088be504ba2fa40d7815303fe050c29381470b6a01e45fc82390cba26da6f1cdd103ee38145f447b183161a345f6827d030a2f8c05a80950bce176c0f782dd02562f2c0288beb042e1ebc747468d830a017c3d8868d127b02d46308c1a8d1b1ec404a812b179606140c681710152014434682170422306c38d8c2d0ec61abc36281f08d1b02540b8868d04fa1f323f7cdd103ee381460c47cd80a21a3c39e86d103ee002c00187ee8f6302540c6817100a21ec4346827d127a1f34347873d0da237440fb8e0518b11a3e028868f0d62378a49ec7b10d1a09f404a818502e2014405a80af175e058412f8bcd183203446e8893d021d1f363d8868d04fa02540b880a900a21f343b186a10d9e07dc0fe80090a4e02742da8ecf87b6370a3e6c7b10d1a02540c585e70bb607bc16e87cd1d923b3c44b489b913607f2767c18501521974766c99f184d1f3604a818b0bce176c0f782dd137d1a3604a818b0bce176c0f782dd030a06340b880511cde307463c80b500c21a1c345868d0f0a1ddc3b186a90d863b24087811313d6033c26487cc9d9730841a18c1e9d931b14357817100a2043c08980cf09821f360a1814703311ec60c28211043e1f343d88ec59d8a30da763c65d06413b1612e8c5a9d87027419086a11d831d8c3814eb99832097460a47cd816a30923d8c09502562f2c0c2818d02e202a40288c2d0ec61abc3628c2503e305c4028810f032e033c75c4095831607c41668095043e31ea0f8c12b179606140c5805117c62fb405a827d03e23adc10b8e8f0f620c5c3e64e8f83162fb40c68bf51cb205c404e8dcf0d3609343c282470dc62fa414682390b6e3a3c5054ebf933e2fe20f8c99d175600ac0c68bf51cb2062c5f6827d030a2f8c05a817100a23af404e869d0f0e19b434d87850d0e1a440958bcb014201840f881530286051c03c83a5849a0a420a9c18517c602a401180cf01b60eec0088bc917e20e940a9807a933b06345fa8e5903162fb413e818517c602d40b880511d7a027434d87850d0e05845e4802d00c208445f2899d1c453af6037806b17d23aee12f8baa9cb30f4c1eb8bf106862fba04ac185031601441668e6f183a02d403086870d121e143c3869b0d521a4c72c809504e209dc62f8c4f048e097c125824d177a008403c8eb9828e050a72cc18b030a307405a818d18f205c40288e5917ae0344088844318e60d0c63a807107a6027272cc18b030a307405a818d18f205c4054805102c2036c5de814300d6051c04e83d307ae396463a4eb798be0b345f5499d933a2f92616c277035e01bc35086cf013a07fc29385a30b6a370c64d46db8d4608f439e86da8e3730b438d8c4c8e2b1c54609425d836e097238ac2f518b91c161dd8c648d4b1a941ba87050e29097e12f82469c37386c04e4e71816a02bc60b8e7117653ad60688be69d67313417a8c5e84bb09741244eb1809206d40f24eaf85ea04d2755c051015e3aaa756c0a105213aae03c80631d53393434a4ea781aa043a752c2f504793a8e24f84090982125a750c06f04792c9e593809c8d6716ac2f185db0d653a4e32386450522028405f8141028a036c0b74e918c8e190c6fbc24b04d51bd63c686f49b6b014405a8175032e043c6da86c297972c544cc85e70bb637dc16b4b159d222f2c4cc85e70bb63a4c08d8b1505ad3a4e7498b8e9d3f1abc3b1871106e93a763878372962b303432285db0c8217943f68bfb064e063c5f08c0f08a213dc58a4e939d26304274dc73d0d313a665fe8e97817e098c1484e93846222ba748c0e7133222bc32386451d220b947498e9702d2) (ReplayFast.packedGroup 6 0x1ac438081150642132c5e84e9b859a086c13e81710f991fbe1ea83d91d9507b60a986971d720b342f385db062a0b7410d8e7f04fa014405b8d8f03da37643f78c9a9bb30b3410d8dd91cfd1fbe036827d0fde316417a89ad136e3a6c4da47ef82e202a41258247004a09341dd8dcf07aa323a0f6c05104fa0b3410d80b71b1e39fc036809502e21fbc4d581ed0cba0f6c76141ed83da1c5476bc24d048d363e05485b50b62149c2db8d8f03f939fe13e809502e202a44d78e7f0d961b343c287770dc61c04190865d182616c42db8ec51dae300a762c0a9133d26ae4d589ac9d731a5c10d80951d8a301475c8696952709fc02880b7013a1a6c34f87850eee1b8c366828d03f216dc2ca852715253b3613880a90b6a16c429385b703f2363e6c7828c9d8b054c34b80951c6a2fec10d8ec49d9306240c78c1c9d730b2475c47738f1a1dcc2ea4eb99cde05c40288ec91d7207da764c0a904e209fc7648c5e9d8b1a5c0a980a91c6a0c9416187ef04e209fc7668c1a8fdf01440b887ef1d731b4439e86b11d4d3a6e0b880a91d3607f4368873d0d4602741d485a5191e326c1a18e6a9d3702a429385a10b6a326a74cc0791d361b426ecc06d059a09f40b880a100a2062475386af0ec61b3c36c87ef042e084460d8eb9052206bc17a8dbd849a08f24d7cc0f03122fea4d5c4bf0bb617944db84c5099626bc6de89aa8d2f054c60b8189188e38d461f85e70bb60b7404a8bff01521a5c61d824b004a0eec622849117a326fc53f831713f91a5e0a98c170312311c71a8c3f012a2ffc2ed85e505ea282c4fe8491099631146ec89fa82a736dc0a9468f80a20844017806082a71a5c34781528d2f1a3c0c98095032202d40b8805117fe30fc06a8ea70d2e36d43568bb3028e05243bb8bd10e022ea474c8c3b04f23ad617a831c8d1f0b243474e99849a014412f8261187a30a41398223005e0a1c0308e4d9c9a1b9234bc09517fe01b405a817100a2052c0cb8e710d8a0bd43b18c3b0d2e091c126802b00f139c606a806d0d8204d2737c1a9035e3a0a61bc3c901091b0635b86b50eee1e1c35686c102221c6e0cc843509c6135a347c2c7187d07ee017822500c107c60158c3682a702d404a81711902054c60181f117fa097460082770f9a087c60841f1816a02540b880a900a208440d587cd0d1e09fc39e8c130da207ea0a9c1711902054c05a805100da3a9c35486af0f0a1d8c34386a10d9e07c45dd871b005608440304c81816a085c13887cc83e301440b88ea70d5e1d8c36786a90f0a1a1c05a80a903e232043e6806104fe000c0178c2d03f707ec29385b49903084410f8ec4986f052c03c4c2d98ba097461c41f180a205c475386af0ec61b6436786a100da02d405480a1035e09dc04e81ff0a4e0a442da824d047e08f461685a305ea063c63e4153816a05c4028815300da3a9c35486af0f0a1d8c34386a10d9e07c410b8211043e1c6c74b8c368e3705c4054871b035e09dc04e81ff1ba6149c385c5b518dd07c605a8171015201443e6806104e209dc13f8003005e1c6c0fd825f0a4e16d462e4153816a02540b881530f9a09c413b8c0304be30020a9c095042e084474c8c02812f0144031409582e202a40c68185012a054c04b81f1188e305c3858c3b048e092c1268021004a050c1dd8147188a01c41148e71032e36d43628eb50ec62f4434b816100f22eca0f8c0a90476320473781f107a60f6c1eb8dc30b6a16c476ec53d1d573b4c6424e6f80de01ac0388bb5127b377462a41f1847606140c5817100a224f46278c19016a39bc0f8809c9cdf08ec054828104e631745e6c99f189907c60a981850476306405a809703e124f65e6809702a6062c0b88051127a0004737810f04f2372249ecbcd1902025c0a9818b02e202a40528051127a050c0108023019e0eec08786af0ec61a84388809d04f209ec1028c7518fa149c29e8dff18e52f360c2805f016a31840578edd183524f60c2805f1dbe24f40c58edf1dc6051c640809702a604ac5e5818502e2014404e869b0d3e1a845e687850eee1d8c75586bf0d5a1c0c12882390226306c62f819909920c8a771c27904de317a76fc1471902062c0b880a900a23b7c76e8bcd013a09e413d8ec9933e31f25e6c09702a606140c5817100a2179c2ed869b0d3e1a843c287770ec61afc356810f022603445e68ec90332132416b89ea979b2ebc0b08bcc9dbb04ac5e58185015202d45d78ddd1dba308276fc147030a3aac1268e92990308ec04b8153030a06340c5817100a231e46118c59016a01bc13c8c81013a07c634d869f0f0a1ddc35f86ad03e1320611d818d18b201bc0548edb191e0d0c1dd8c8700460cf41ec81431902326c0a380311bba16c45e185c11d560944633409782a606340c58097058e31e276dc0a907a20f546438c9b1d1f14f42da4e478ad2323a04bc095030a062c0b880a900a2025c7388c3f182e391c114870b1876091c125824d004200940db8143077630a40a38c4500e23a3c3c3869300f22ecc12f8c3d04e6088c6e74e8f8d82065a385c0950452391c0c58c3f1ce205c4028806f04f23a22114c02b005a2ecc0b08bd0812f02a411d8229012e0f4c1ed83d71b86396c2da85b10a7a32141dd8e3f0b82008c0158c63028609440a38eaa845306140c580511d1e1c2c3c286871db6))) (q (q (ReplayFast.packedGroup 6 0x1e1c35a80a91812321c6298bef19120bd406a822f02760a2424882511c7e32121edc0a907b6321c1e98eaa87b702a41eb83d11da6323a033c2ef04e602a412985b1029a16d429e852700ce025411d823502e2309460f822f06420f447698c208643014470842ef84a6053405485b50a7a149c0338095047608d40b880511d920bbc60c8c1f184609bc1eb8be3013a110c35242ef80ce3b24129814d015216d429e8527012a08ec11a817100a2061c5f68de318e631e422183d70cf60dd2129c067012a053411d823502e2014431780071bc60c847648c05170631f46278c79059e2fb404e80d50d3a167c3c3856909221ad436a8717027604dc1d88b4107660bdc17784b10cae003c19c833704a608fa190c14d0476001c6f18067012a08d40b88051088a0b3c04e83210d3e2fec60c877705ea282c502870f0ad20f6a167c3d5059d0c860c48067029a001c11d8de3088a025411a817100a2027435087630e060c8432e89af18b22fd417a82c706390c8604a814d047608d40038de302e2014404e86a10ec61c0c18f832117d20bd45f04321812a053411d8235000e378c0b88051013a1a843b18703058e0c82222c095029a08ec11a817100a2309c38a818917f2326c6e1809d0d421d8c3818ed106390f6e16780a900a219742d08445031230841a183bb07b6307a222c0a900a2323c1a183bb190e0f6e1968372859f1fbc1ed88e685970b3c1658d74887f197406a84910ace158409d8137099e134417984ab088a10fc6ba48e787b2062413a47a58686323a129c2531ae9167e0b88dd7013a1a7c3bb870f18ea37e41a182c318e6110c7224599829a08ec6278095046a02a4028802f035a004411f832d0ad23a12033c067029a02a42d880070c8e1e94473823b1bc6025411a817100a2190c2cf85991826317438a8ddb13fa2814134822b1546373a2ccc095029a08ec11a817100a216622cfc095029a08ec11a817100a231f42ccc5990456373a2ccc5990b3e2a7a473c0a90b62239c63e85b918f5239e14288af049a02a42d8814d047602540b880a100a2239c4fe8a0b0b2e304c62e8dc704a22f1c6f48aa39bba0ea464948e7815216c404a814d04761c5411c85b918b51e960a680a900ce16c4003823b012a1e945518a7b140e2a6c11c8c01189e04cc09883171b6a2fa23d2c14d047602a403385b1000e378c04a817100a208d41458aa3140e2a6c2d2871518f919f633e8c8b07a2324a372c69b0139019e02f88e700ce1e9413785b70d161ddc372828c9bcb377463a406780a2019a3d2c14d0f4a16dc11d805f18b2316c0c7822f1bc62fa41468e4d1cc1376e17a890c8f4b053405487a507b60f4c1eb8dc31dba16d23d2c5b7012a053411d823502e201443d280071bc608ac6e547a5812a053411d823502e201446ed87a51b96378e7718273189d1e962f2814d015216d429e85db097e115c6ed823b064a0b0c3d2826f17d2314c22188a48f4b02540a6823b046a05c4028809d0d361a7c3c287770d0e1c3c6f387a49bb7017c4734dd9816e170460d4dcb813a372c1464dd787a60f5c63a8c41868631ca5bbcb7704fe0a0461f4b77989609f463e4a939bba2f1a13ac275191d26ae32e849114fd1c4e2488c648d33379434d45a3871a315a2cdcc4f18aa19742488b3a80f701b46208bb30062052c03d41ed8cba0bd418f41538ad2288a0a6c1ed02a602540b8805117c22f9c5fa806d0b3639640a68be9049606dc5f282110b462fe413f869903e202dc0578ebb17d51a662958bf68b47054c04a8be103da2fd4054814d17d2092c5f381b717ca084472c859b00da05c402885b50b62149c34b81f104e2168a0f8cdd703f105360a981ed17ea39645f3859b012a2f8403681710152014413b814d17f216d42d8852703e207e4368873d0d46027434bc0b70b4717045f5414d82a62f9c13b81ed17ea39642cd809517c201b45bb817100a218bc2d18bf1092215a45a08a230cae197417782f717da38d45f180b5013a1a743c386b50daa1c5c11f83b10766161c0068337067235d40a681368b47166c054805106860eec5f7832d0a620dcc389873d0da2086c0fc41ed82a62f9c0f681f1843e2fda0f6c15317ce166c04a8be100da063c5f6827d03122f8c05a85e70bb60b740b880a900a207b40fc85270b4616d45f58bf90a622fbc1a18bf107aa027434d869d0f0a1e1c34886d503e22fa417a85690485168e2cd809517c201b45f180b517da05c40288e751d9a2fe42d18a928b3706a40d7824b17d107b60288153031e2fb404a8be117ce06245f180b503da01b413e85e70bb60b740b880a90da21b2c39e87850d461b8c34b8eb7051a39d42db859b0b622fe234bc15303122f8c05a809517c201b45f3818f17da09f40b880510da21cf4351809d0d9a1ddc38086d70d3202a40f88be9035e0bd418f82430b4a3afa0f8c09517c201b40c48be3016a091c12f824d03e22eaa0f6c06d04fa05c40548de30da21b2c366873d0f0a1ddc35186e30e02027418e82f517d2092c1238025049a0eec1438bf117d60f5475f41538bce176c0a986971d720c5416682dd043639fc0f68e9b015e3764166827d02e201444d58c671786097c7538ddb18b126ae06a82cd04fa02a402889ab05ea3b0c0fe81f70a4e06a42da824b18ba19744e64ec382e21b44366873d0eee) (ReplayFast.packedGroup 6 0x27434f87770d5a2fa475e8ea68d57051c0968067012a053411d823502e202a42da8e8f183e2fbc6298c73029609e45df8e230d1a1aac618459f825a019c04a814d047608d40b880510392169c0c887ef007209ec04e869f0eee1ab42cf8df117e9167e2cf814d047604b40e4809503221fbc01c827b00ce169c11a81710922239c1a18c210d722fc2473c12d012a053411d823502e2307c35c8bee8b3f02540a6823b046a019c09685a702e201440e481910fde00e413d809d0d3a1e1c36a81470262239c2cf8c8691cf04c40a38095029a08ec11a8067025a169c0b88051039206443f7803904f6027434f87770e1e1a743c386d50922239c1a18c2117e205240a58bdb1782388c5d4824d1ba5239e24880a9183e3214388c14b1c7d169e054899f1d9e321c76d87a48b3f308c1a181490296323c5ee8bc30ad22ea412682408b3331cc63c8343092231d20e4ce5b09223162096c095029a08ec11a817100a21fbc473812d182630046de827b013904b60e487ef029a08ec2d3812d0b32288c388818f189e31f42cf8e858ad231d2388c5a7025a16645118a250fde0dbc04a85e30bb6064401c85a10a8228822ccc5a7025a07240b880510b321c440c78ec91ce22fb2388c5a711ce1fbc04a814d047608d40b88051032200e4742809d04f61c4474fc0d517d13a162cc85a71d56035474f45998b4e239c3f7812f0b32063c3888e848b4f07243f7836f029a08ec2ed85e50326061c0c483db189e31f42cf8bed08ae110c63a856909222c22096c12d0392239c3f78095029a08ec11a817100a23afc763809d1d760dbc2ed85e508ae06442d380389d8f02540a6823b046a05c4028869b0d3a1e143c386870d6a04dc762c00100c53afe09681c911ce1fbc04a814d047608d40b8805102663aac04e87111d77063c75ccc4f04f631f2388c14d047602540b880a900a2064401c827b17d2316422184910e12315435783bb0ec60cb438883709d5707240b8869b0d3e1e143bb86bf0d5a3aac0c78ec90e372fb438d87089d571a7c3bb86ad012a05c402881911d3e37c66f88ea69d3f239c0a680a9014a2fd424887b117e1167e04a814d047608d4473817100a207243f78c7d189e09ec04e80a9014a1ec2096c1c90fde0dbc04a814d047608d402885db0bca04c40968e9f0326061c0c483db17da115c6278c7d088609ec58485690b3d3a7e2cc818f0fde166401c836f029a08ec2ed85e508ae3a142d3c27b17d231642218b090b4e2c3a742c067029a051c0e488e7012a08ec11a817100a2027434d869f0f0a1ddc34386ad1d0a052c0fd870908862f0c7118c351d37089435541fb80a22eac71181fb17c93a160b8805107b62f8c73fc443022116660a381c911ce1fbc0338095029a08ec11a817100a2313c63e8c1d04f605240a5809d17ae2ef434e8e2317521e1c617824d0cda1b542cc4dd3812a053411d8235047a09040d68c39186a15a47634dc385ae36e26dec8e70fde053405480a51c6a1ec63d883ba98a3374c60c4c37877a0eda612cbe917562f945d48a9f835a36f2384c0510221072604a814d047608d4473817100a21fbc551809d0d421d8c39d869b0f0a1afc54f8e351cfe317462a8c251832370c0e48dd286a311046ba41c986661a743c387170cda1a6c3c287090d0e239c0338095029a08ec11a80a100a2051c0a48e2317a630ac021802f186e021462883bd075a0d44032812f0392004273fc7ef153e38d404a814d047608d4473817100a22a8c04e869d0f0e1b5417a8e85047a093473f4e858fde05341b780a50352178c2ed8541040939fe7568066874b014404e869f0eee1c3c34e87870daa0cbc1b98527040a06a41d2823c9cc306cc0d88e598b0e35d2726c5e5097e176c1b78457144a2874248844317e138d60a6823b012a38465e58e73182537e65e08bc709220ece2b483b2986f028461b4de785e60bb46ba4dd382e2065a6e1c14d0476306404a8c0102e22ed40a58196984b05c40c48be918b2110c32e849109a12a8e13c8ee0953f239c3f78095029a08ec11a81710152029402883bb154631741408a9e9547239c04a814d047608d40b880a500a209e454fc09d0f631a7c3bb870f065a009402887b106e5239e3f7836f029a08ec04a817100a20f641eb867d1826317401c8c9b1bba31f40c48bc705ea309c5fc814b1ce11fbe76280668e1710d4382c0d502211a961dd8c5487b73b2463c81871845019e0a6809502e202a4028806718060f6c62f818f000e2fac63385b51d1e03542938c6307ae110c74f811087b7053403380a907b6374c63785b11d1e318c1e88ed318c90f6e0a6823b00ce313413c809518060bd45c0823502e202a4028862f013a1a743c386b50daa1c5c1ed8c63068631942228e8f18de15a451a8a23048609041d786590916124c00581b30362161c09a867b861635d2222c27905ea0034007813b0756090a1edc095029a08ec11a8067189a09e40b88051013a1a7c3bb870f015231ac1ed8373065a0ccc38243db8152149c294870a863f0354163810e85df197418f42538886197450e4067812a053411d823502e202a402882530b6a16c4293853d0b6e0bbc139806703120f6c04e869f0eee1c3c222832119322fdc6ff844319220ddc19683ba864308bc1904445812a053411d823504e605c4028809d0d3a)) (q (ReplayFast.packedGroup 6 0xce417a8253025a12440488c6684a72a4c12983919bba2f0a096cc93191e19747264091829a08ec03380af0136062417b818706720bd419b80d504c6024404a82350666124464d8bc30ad204b474b8c34867331e45de84911bc90cde1918ddd17550bde62c8bb5092224f2131c5e5013606242ed836f08ae061c03380b7029a08ec05485b10d2e098c2e08eb318ce110c50c426380ce02dc05485b10136062405781fb8b822eec6338ddd0e2505262e08c4c8137019c05a805f0136307c1c681268137019c05a80af175e3774610814d0476306404d8c270ad2176c2f2836f0666052418a818f07b62f8c22b84910dcd052603380b5015e2ebc6ee8c21029a08ec60c809b184e15a40488095046a02942f385db183a0bd45f180d5025a370c60a412d80a200bc0d686790485026e03380b5015237642d84067829a0254054812d00ce30241a18e8f1c69019e0968067012a053411d823502e202a4028809b0292061c0c4868b0b4e027434e86a10f0e1d8c35a86d50e2e1cec1318e8f03f604dc3468e9e83f7098c1a1862f072207ec38d80d502760c1417a82f7170631e463a856907660ec45a0800f066e0ce425886571cb208fa0fdcbf903f631f21c8c62f16fe313c72d8be918b2317406a865d02762d04182843e84c72fbc6298c7303f7035417a813a8293026c0968095029a08ec11a8171015201440a4818f0d1607ec1c8826306860e7c34686b50f0e1a7404e86d31cf20bd45128a230d821694613468d826e04e406a82f517d90e7e054814d025a063c3458095047608d40b8805112820e7c04e439183f605240c7809b025a02540a6823b046a05c4054805107221a3438883430da639e406a82f5144a288c09d85a50d6e1ddc3568ed11d4d1c4660f87110cf91a361c881fb015205340968149031e1a2c04d8067012a08ec11a81710142014404e869b0d3a1e143c386870d6a1b5438b8a0f0d1a0d0c38d80d502760bd463a8c2507651c6e5f68bf10d7311141d9468d98e60bd4473439183f602a40a6812d0292063c345823b12821ae20fdc0a9029a04b40a4818f0d1608ec7478c5304c631cc17a868c8293026c0968095029a08ec11a8171015201443f781490d1600e413d8be9072207ec09b86b70eee1ab46f841fb829a08ec0a487ef015204b4345803904f630645f4806702e201440a3814b176a388c615802f044a018434387850d5237c20a4c7ef029a019c09685a70136025411d823502e2014404e869d0f0e1ad438b8149007207ec09b800d01aa2fbc5f4834307662fc20fdca9f0686019c38d8095029a08ec11a817100a2027434e87870e2e1a6c3c28687013607ec6108c51076507ee1a18147012a053411d823502e2014404e869d0f0e1c5c34d87850d0e026c033814b03f631441d98bc11c463a6c6194c5180a230960028062953f051c0968067012a053411d823502e2307c5f7814b177e388c74d8c308e37051c04a814d047608d40b88c1917d2052c5da8e231d3630aa0a4c69d0f0e1c5c36a86b5046a05c40a48139026e003438d82f518e631f41a183b318e91c6e35087630e76313c6298c1918b2317432e84cf09ce168a0a4c1710142051c38d8a0f153e31cc60e83430292052c63a8bd7177a15a402183b1077a021254fc2f511ce289451183430cba391a507cc2718fa371c17a824d0276002c11e471b989e3164355cc5d0267197453f409b825a019c04a814d047608d40b880a900a2026c0c381890b321a2c0e485a705ea027434e86a10f0e1d8c35a86d50e2e1c0c3f7813306860b3c19186ab01aa04d2355c2f50b3e0bbc647459f894a0bd431785690922124c2228a350482090c1d78b850cb20c2c730432397ea12445f842cf993612446e041338476072417a8c8b190e2fbc32e82c70645026e096814d02e202a42cf818f01361a2c09986ab04c60d0c7478e7905ea1b4c36082ce8da72fe41ea8bf08d8301447384263831e04b404a814d047608d40b88051183e2fbc13180d50d811aae11d8c531d1e2502345c68b04f209ec6398e8f18f91a2e11d8c4f18a63a3c55141338136167c0c7812d012a053411d823502e202a4028809d0d3a1e1c35a86d504c60d0c747839f026604d400580d504861b4c5fc41338b3e026c1cf869f0eee1ab434d87850d7e063c0b8813305ea1c6c60e439f8d361e1435f814d04763142131cbef18a631cc06a8eae813704c4355809b0d1a098c167c2cf184d098e0a6823b025a250404d8131028e019c04a82350152028402881490296098c1ea8e3f17b62f047118ba91866093401781ad047a1b5c3bb868b00c5098e0a5809b025e04c46e08dc7178e0ea41cf824d04c6283c1208c391bf61b5c338c7770ce1250672d83d518b91a360a3812d00ce02540a6823b046a02a402885b51d1e307c629814b11ce2efc36b8e230eee1a344a046ab8b3e063c0a6823b0d562a7c5eccaa31d712a7e2cf818f0d5604c40a3812d00ce02540a6823b046a05c40508051013a1a6c34e869f0f0a1e1c3bb86bf0d6a1b5438b86ad0d72239c1a18a9f184e3b2461084450ad20ebc12083bd00ee09340448bae953f04bc098814700ce02540a6823b046a05c40a4814b153e1c2421a84d709c6067254fcbc91756388c61248e7828e307c0a4814b17b22efc7118ba9153e30c235cc095029a08ec11a817100a2) (ReplayFast.packedGroup 6 0x4bc62c856905ea06bc121412f800e311c0968c9b07aa01b40bd8051050202740978c67042e07242dc8c9883930a046e5412f8d3a1e1c336869b0f0a1a44003806d00a2097c123824b178609340d4802b012b0d4403c83a300f704bc0084007825a019c04a81c900f60bbc1e380af067209fc00343c7839204b404a807b05de16a413d8ecf02fa01b4028809d0d361e1434883c7000e317c27a8338891f094424742ef82fa01b417a82ef00ce016c0568de085df09e47678051013a1a843b1870309120bbc767827900a2027434d87850d2231bc54984f584a20f74247cc3706a10ee6051829480f70254033807b04fe123a03dc1c9025a0ee42d4827b012a0d0c767817d00da019c028809d0d361a7c3c287770d220f1c27a8ddd076a0f741db83bb077a007c19680ab0d32032c298807b182d13d66398c430e26318a1e3c48901290ee609685db012a0d0c2f1854b039205f4036806705ea0ee432e8a31146a165451c83dd0b450ee61dc80af15250ee662581af04f23b3c028809d0d361a743c287870d0e1b5411e848918de0cd4128833d178e0f1c1dc448980ce09fe1ee80cd09ea0eea0e4c067039209fc11d8327189d09fe13f8489012916a601c8c7c84ff072404a8343025a3b3c0be806d00a2317461d8c4f04fe0e7c33986cd04fe019c19582c30436395a247cddd0d490cd60288c4b18de320c10b8e76839302540968ecf02fa01b4028839f066a016c11d81c9154602741ee87b0873f019c05680af05ee092c00e8de0866b04b418a8b77012a3b3c0be806d00a2027434d87850d220e7c19a8489849600941e2c3dd07750d46015807c866b19740968ecf00da05f418a8b7700a20274351873d0eca1a7c3bb870f0bb602541a185e30a961224247862f03922dfc61d853116ce28c42d482f305da15d402886e706ea0cd41a8439f80da3174123824b049a00940db83b918720ef41e2802f00fa2f1a04ac12d0922324c767817d00da019c028809518aa09ec1cf867918ea0cac16187b7013a1a7c3bb86ad0d811ede05a87ed184119e662a82f50cba1edc05580cd0cf10e7e09684911926025462a827b1d9e05f403680510bc6176c1ef839f013a02d461087ed18ea0bd432e8a350fde0f7c64286b3192214a4518439f825a124404a8c5502fa019c028869f0eee1ab40f6839f18e907b635087630e0607b464947ef947216542a08a30812b04b42488c931d9e05f40368095016e02bc632825f17811c4e10b8df283db09ec0be81ec873f0cac16186c0859f0b14622409580a208ec1258c45036e09fc04a412d80ce04b4137c3e90776007c16785b0825b0f8c1cf8c8f025a01b403385b10b82319c1318c9918b221cc137822f016e16d429380510e22321c7478c47035e380c0f886cd07521ddc36b82428e2302dc1e883208dcf01441b946c19d4e0c8a048c0510476092c62381b704fa024461a46a5816e02bc5dd469980a23a7234bc0b707ae14b4190468d842e07c21cfc49100ce1a341f185b10b460e7a346c49100ce0f8c2d885a30d17019c1f185b10b82098c33c80ab00b60174735426384960074131467998ca3154323864301822f04134833784a2376a167c337076d098e3238643048e092c05581b704c504b60968067059e0c9c63c46578b6e0a32167c2f5059e316400e824a825b0f8c03385b1025a168e1db83bb07f213d600f80aa825b04b42488067073f0c9c63a412d89220bd4096801d003e029c12586a4859f019c323864305ea3164123824b036e0f8c167433787f202aa096c49100ce191c32182f5025a0724123824b036e053464283df059f16c405585c104c70304136414d849600941f483ba825b0bd4033812d0196399a096c3d706de1244036805107c6026c62a8c1905ee0edc05a802b077a38741398bcc81370f8c2f185db047639a204acc3301230274108802f0d31019e054809500ce02dc057809118062eb46ee899f1c69024603380af016e0534054809b030e06240488e3f025a094c167826318f2323c64d82f502a5098e167812d00ce02bc05480911c7e026c0c3833714462894131865d1d09098e0968337144a02a40a68067016e0244129809b17f2098c50c84390992325c27a8a1e84c7053404d80a900ce02dc0488253191606241314337859e02a40a68067016e0244129812d015e38fc04d8189030e176c2f282f517da31f463a8569066e114471d8c76866f026c0c38091059e0bd41c68c72859f02a40a68067016e0244129812d013606240c3823b189e314c5f48c5918ba19741678b0f0872168a167c14d012208ec04d818918a6098e2ed85e5071a1142129c5b11d1e1704631412d80ce02bc05480911c7e026c0c48187016e053411d85db0bca16640e4833705ea04b41678253191e19741318451191a10e450e4263812202a403380af1c7e094c1c68c8484a7024404d81890152053403380b7015e04b4167823b0392061c2cc81fb85ea15a4502412d83f616c2048c09b0312061c03380af029a08ec2ed85e506de115c1318091073e10fc17a8a23143228942d385690cba04b41298bf48b4f326c2218bf8887f17942ed836f08ae31e45f68c7d177a110c6ee8e8516110e7e2f285db06de115c6278be918b23174221865d161d024613185e5013606242ed836f08ae061c03380af016e053411d82f7066e)))) (q (q (q (ReplayFast.packedGroup 6 0x1ee5de825f189d001e033800700f6066405680b511ce0f843f7419980ce0c9c4d38199047613bc0d9807b18e6317c1a18e8f1bc639e449e49a78332019c0d980cd0f6d06666db81988487035438441998332164c277807b18e6269c1a18e78833301ec2d481c9000e01ec0d9806709c213744cf84ef09c610d40368c3f18e6317c473834304c639940b98c7517da313c49e83a901aa06bc38486a90d5e1e143b186bf0db206640988242943b11a422949a796ee24f600380670366138421a807b00da01445f680d502f223b604e89430221239e6bd8c1c89df0dbc0038067036613ba439c12b1c7913be26e84e10bb617942778452812b0f641b7806709c210d40288095065a0ccc1dd8dcd06e91fbe6df80aa812b0f6404a42418b6e28d42ce82408f6323a447685a111e9090670b8a2e80f7001c03385e70bb60c5403d80ad016a02dc057866f0d820bd43d883e10f6e38fc6bd8c21183e305c02e824105ba2f8c61387cd859a1ed62b489b48f63001c03d80b5015e1ed405b866f0d820bd4056806703661edc6ee87b08f6f016c05547b59af62eba3d8c36f0bc6176c735854b1af630846138c170ad20bba360cd7b1832097c5d7467998ba097c5e341b387c2001a03dc07b0e26001a03dc17b000e019c02881b3079e138426e843509c601ec5f880d502221aa43c286bf1af60674610407b80f606cc17a83a914090a0e3548d7b0f0a309c35f819c8483178c2ed85b50ce6151a117c36f07a21a2c33e41b380f609e40bd800700da019c028809d0d3a1a7c3c387770d6a1b5438b86ad048208bc0d98c8507d61b045f8422f848201ec13c806d02f6014404e869f0eee1ab434d87850dc60c5400383af0e0a19e474785b10b6a0a0c6318c89045e3b62382c067075e138421a80510e0a2fe2141c28304a519e60038067075e1374270843500f609e4036817b00a2027434f87770d5a1c2c0d7809117f219e437383fb0b591b9e028852703e2085c10f8c6a812305ec03680908cf30ebc033899f1916017433943af87d60fbc645424180f609e4036817b00a2027434e87870d6a1b5438b8679036601b40bd8051013a1a7c3bb870f0d361e143438c510dce14a464841b385ea09e40bd806d0c5e124c24584450ad20ebc1218241146a0ef42c3800b035a06cc0d8824d0cb204d40a3830b00ee35d45ba8b7b0ecb011404546798cf21a2c649467980f609e4036817b00a2027434f87770e1e1a743c386d50d6a001c222867880f7001c03d871387ce019c347c4dd04f70fd41db407b82f6001c033812d04f601ec1ec867d07aa250402e823b0da635ec72482cd184232043398c6480f709ec140817b000e01b40338051013a1a7c3bb870f0d5a01ec11d8c550d1e314c1f586c117d11a3e199867987c2025603380510cf101ee13d828102f6001c1d1807b012a001c0bd828100da014404e869f0eee1ab4347870b80ce014462183eb17ce1b0638584e08d4710d4088468f85020144347809c850f092412682868d33014475b811317d51a3e0338247049a1a3c1f582628d1f1a6c3c286e30502318c10b8286812b0a04036817b00a2027434f87770d9a1a6c3c2868706de02546228dcd18ca085c709409580da014404e809509ea30f233cc4e1086a0dc227ac69b0f0a1a1c028824b036e30a4017822300c902561998051013a1a7c3bb870f00ce13d203dc06d00a20274003806704ba097c123824b049a00740d4807b0ce60254642467387d6167e06680aa812b1a743c3866d0d361e14348806d00a230c45df802f012901ee0368051013a1a743c3866d0d361e14348859f005e168c6228bb3066601ea2d1c0510a6208440f8459f8d3a1e1c336869b0f0a1a44036805118662ec4199802b00f701ec03c43a3850201b40bd8051013a1a7c3bb870f00ce315461d859f18a60fac1d18be88b3f019c028833309eb14c41bb843507c2138213dc007025a0c542f385db18ba324c11d8c4b04f60ea416e8bf91af603541668c27136a04c46da427b98ba08ec625831516ee05ec0368051013a1a6c3c28687029231bc10b827a8747138406a82cd086a391213dc05100ca00ac0178bc71c1630e20a4c69b0f0a1a1c62e823b18961a3c616412d82f601b402883ef025a08ec74785b118a60e8c13d870f0eee1a7c04e8273029104b603383ef02f604b41c88263187631345f48489842e0f1e16687cc874704bc04d8c52825f0dbc1e8812e872309cc13e8c3c84f7019c1f784e1086a01444d3836f025f026c62a412d87de267a048c0d5059a3912003c12d000e04bc1a18c8701220e441cf8c7904f605cc3f68c2284f7326c13d83d900da019c028809d0d3e1ddc356832b05863a9c5fa439f872201b40bd839e872302bc1c8439f993609ec1a18c8707b2014404e869b0f0a1a442448c671bba0f742478bc2812304b40038c9b025e0d0c64383d900da31641cf81c918f205ec048439f873e04be09680071936019c2f185db191e04bc05680b5016e02bc6118c6717861fb463c825f18b215a417a87b501560f7c643854119320ce62948a2c85df14c4516412f800e323c0978c790393019c193412f825a001c64d83d500da01440bd8281013a1a743c386b50daa1c5c097823b18b215a417a859f0486002c09a412f825a001c64d83d500da05ec0288281013a1a743c386d5188e) (ReplayFast.packedGroup 6 0x1a7c3bb86cd0d3a1e1c36a86b50d361e14343809506de026c19a82f5187e16a410b85311c050cd62ed85e30a96035c003806d1446289409d81391442002c06981470b4208f45ef8335049a09440258bc705130304041409b8bb60a042f1836f0a962ddc34c8095000e01b4028809b187e313c2d482170a622cdc0f88b3b0352165c0ccc249049a0a2204dc2810d3201b40288b77013a025404d84f51875026e140869900da01445bb809d0d361e143718095042e026c32b85db0bc60dbc2a58007033214c4382843c833301b4028809d0d3e1ddc356870f012a066464d86971939026e14085db0bc60dbc2a5869900da01445bb809d0d3a1e1c38b809507c20f74267809b048d133e62e839f0a62166a140c699012a035c03680510502133c771809d0d361e14343852f0dcf31cc61f82170d730e1c73b8c708a5f01b4028809d0d3a1e1c36a86b507c6025406b800705ea04ec09c800b028e08f41268251049e14bc028809d0d361e1437182170dce39ea267c3e301ae019c2678263189d133e34c83e3012a035c13984ce8d3305ec0b988e702f914be5d98e251851134617a89fc85030dbc1f18e6a813709343e840958392035c003806d00a2317c0bd809b18de0a0404e869d0d3e1e1c3bb86b50daa1c5c356809518c623c4268823b0d723132268c3df18be31bc0bd80070c82190c61e869918ce111632e85c31682178c2ed8b430b2a150c59d409581ae317c0bd806d00a2026c6378281013a1a7c3bb870f000e1114637852f07c2025204dc0d718be05ec04d84458476134204dc0d707c6317c0bd8b81000e01b403380510c5e0e4461e809d0d3a1a7c3c387770d6a1b5438b86ad013623c41318699189a3acc2228c668137035c62f817b06de026c268c4d118990eb617a82cd13590016032806d00a2027434e87870e2e1ad40038029000a000401583ad026e1f445e383bd028e093404547d180da1cee02882171b9d1a6603384e1086a1a62267c4cf00ce098a382ce1f166d14be1b785db0bc6152c62f8c3d18de319c32e853116751346036805101ae3b8c04e869d0f0e1ad434d87850d0e08cc0038eb3145d133e0368051013a1a6c3c286e31876085c73e80028883319c2218bea887b2d0c59e85a11671054662f81ed18dd035e033815100b6035c1e7859e81af035c43987ed1af605f206bc067064e035c0a8823b00b6001c033859f076b0f841f180d902920e940f68152874b0f7c63941ed85ea1974512414987c60f7c64540d987be314a06bc1c902a2035c02d852e81af054411d806d00a2035c1f18bd9013a03641f08c7881b31a743c3871707c6054411d83e1073d035e0a8823b000e01b4033805107c62f6404e869d0f0e1c5c06b8c4f0b5209fc33d8c7481af01b4028809d0d3a1e1c38b86d50d6a028c0a8805b000e18bc0a482f5144628941d2813b0272197432d8c83001a002c06c80d7170e0ed411e81ed061615ec2b587050759052635087630e761a743c3871702a208ec003806d00ce18bc0a48b7f0cba134413f8a251682133c220843d18aa0bcc17685670ac20ccc1d684a91ae91e962708a1d09b9054e6438c5919360d0c17a8153191d0e7e003806d193631641cf8c8f0cf70ccc1d94283944a287c2648a1880c700b4031417d82f605f463c415180ce0c9c0a84243913602720a8c00700ce05440668243079e267c73c867b1881090e0a8806d00ce01441418c7911ce0f840b9899f09c22ddc21a809d0d3e1ddc5f686ad04850a0e0a880cd000e019c0be8283133e19ec639805d01551c162588d748cf716a461f85e30bb60dbc298854b0fa202aa141c151187e01b402883dd07be0f8c63a8c7316ee16a419985311c1d054600380670bce176c0bd8151079e19ec26e899f09c61e9413d834305ba1b4c1418e49059a27ac2d289e885070a0c382427b879e019c13d84dc8f4b0f3c03384dd06de09ee13d867c8cf70f3c33d8ecf19360f641ea87a5145919ee1e7899e82a305ec036805102a20f844cf8b77013a1a7c3bb870f0d5a066404a870b02a20f840bd806d00a2019c4cf8b77013a1a6c3c286bf09ba138c2708435012235ec0ce8be28333019c270843500a206643824151800e019c33d899f02a2311c625865d019a1f54055415182f601b4028867b133e2ddc04e815100ba14be033859e82a32ddc00380670bc6176c2a58a2d02a214c43e88b3714422cec17a865d0b2e31644d38b3882a31a743c386d50d6a05ec003806d0c5e326c5c38149019a0bd40d78a23144a04e409d823d1442196c50780d301b2035c126830b0af614bc6ba8bdf02a2058c5e3467b87c62ddc33d83df11b119ee00385e30bb60dbc2a5867b188e312c32e8e2d167519ee0bd806d00a2027434f87770d9a001c33d853114422cec17a83170cba316470281fe8cf705ec0368051013a1a743c387170daa1ad4003862f19362e1c0a483dd03da0bd4222c1af088a288c5128139027608f41d685650ad6196c25880d901ae19ea517cec5027528b62f185db190e322c2a5865d167628945a087d50b2a0bd45a189a718a5000e028809d0d361e143438065000607c24d3c247051e02aa49ec0470109134632e84d091b3001c6438c431916197451282f518a60974618821111b113be61d825f176506ce2968c9c83330dbc1b88375065a0ccc1dd8dcd1925)) (q (ReplayFast.packedGroup 6 0x2bc60c815f176904e60038067028a033c0288c5d1936098c0378ecf0d5e1d8c3508139013906ae0008bcb00ce01446048c1317fe302c06c805d00e20f5412e825f134e19cc5fe8bad000e303c0d58211015e19740f8859511e9052606b80670292138426e836f0bb6179450e4149811e035c0338093029104e605a80af027105262ed85e306de152c000806718262ffc60780cd0cba14c43eb80aa8127191c322809281b3000470840d780022f2c03382750476035c06c814881af029c047823b04f6019c0a2802101ae178c2ed836f0a8109ee0008bcb00ce304c13f8e7284eb00041f08bcb00ce09d40a4827b028a008412580d981b215a413f83df190909ee1ef8c0884eb019c13f8001000e023c5bb8bcb00ce179c2ed8275028a0b7401080cf049600e405a80af026604e42b48c2102be2f02099c5db0bc60dbc2a58c59026e04ca13ac3cf00022f2c6098bff181639cc038825d04be092c5fe8bad035202bc2d14039879e00045e58051007201bc04e869f0eee1ab41318569188a05445f8426380a22fe40a88c4a80730f3c028803918762fa403882cd013a250c72a425397b601bc0168e88845f0b5c10141ed82fe2fe45f881538ad22fa20a8c2cd021d04e6613815f178d04de62e8531187504ce62e8c3b17d204be32e82cd13e9035e2f385db05ae082a056c27d187502662968c10812705040a2801b01b602ac05f80c902dd023e1f1899e801f00040338c05001e313a01cc00100ce302c62a800f9bea0512003c17f03062fd2002cc5504ba30ca000c067000202b400280071c020f8c3f74007800a000405780b50126023c056800700da019c02887ed04fe0cac6108baf0586097c6df80ab18320f7c1f18c1f007219ec38c87770d5a3a9c5f14005800202dc05a8007000a003c04c866f02a2319a04cc00f00ce001c00285e30bb6026402d827f01ae16a42cf8c7507be0e942b48c7b0a8214a459b40d780ce001c000809904fe003c05682f514461edc1f080d703da391a06bc0670002001405680990f6e0f8464d83df07c2001c74583f1050502660078007000202bc002812f177a16a46ee8c750ad229e2007c007000202dc00280b5001e19bc62f8c6f189a319c11d865d187a02646fe8b3a8133000405b800f000a313411d8132801f019c0038001015e001405a85e30bb619e4360807b025e016c11d8c5904fe167c1ef83b518b61504294859a800b019c1f1899f000202dc0028c5f05ea001c05687b3015500060e48007001e134400080991d9e39e463c834304f502660078001079e019c04c805b1d1e09bc06b8c7307a231d206bc3cf0b62019c137800705ea1a2c51183a101560fe45064099826e000404c83cf00ce014406b812f1bae30fc63c8c73042e138421a8bed01aa1c2435487850d0e1ae206bc137001e00041e7806707a20f5c06b8c790d1e31d206bc00107ae0f4406b800705ea04e4389822e827308cc3238643191e37741348bc304a2243a09bc001079e035c033813704a609bc1e88c64826f035c62f812f800e04b62f385db0129003e00080070bce176c0078ecf01360f641ea8941047609d413d834305ba2f4463a409b8bce176c2d48c5d0476025616a8bd0801f000406b8067001a313c0078e5b073a0f4c0968c58801f0f5c097871318b100361e78262800b098c62640018392025406b800700da014434c80010476378c04e869d0f0e1ad436a8717000a026c0a981390b5231cc1a18c750ad20ecc1d8800d001e0ef409b823f028e09341288bbd050303040444139876a378c34c806d05ea04ec09c800b01a603540a3823d049a09441278e3f0e360a020a9c09b000a1a640368051012a035c000823b1bc6027434e87870e2e1a6c3c28691000e054c2d4867b18ea37741ee848f1779054e04d80050d3201b4028809501ae000411d8de3013a1a7c3bb870f0d3a1e1c38b86d50d6a001c03382f51446289409d8139001a002c0698147047a0934128824f02a60a040f685a1073e0ddc21a84e085032f7c5e38c3900920a220a9c00705ea289403680a307c20f741cf8df90cba020c5ef80491871026e002869900da014404a80d7000208ec6f1809d0d361e14371800718ba378c1158a7914fe165c14640058d3201b4028809501ae000411d8de3013a1a743c386d50d6a001404d83e30b6a3a3c2938c73064231ea04dc05b000e01b403382f50276002c11e825107c609bc2da80ab0d16149c0608bc51d1e1c445df400584760f8c2da8e8f0a4e314c1908c5a80031a6404a800700da01441408b77013a1a6c34e87850f0e1a1c35a86d50e2e026c002800118e616a41a18c7507660cc41c38c708003001c11983b516ee1a6403682f5144604ec005823d04a238fc0008e4b1895000634c806d000e0bd409d800100a2085c030400581361a64036805105022ddc04e869b0f0a1a1c04a80050dcd04ce2f185db0a85001604d869900da01441408b77013a1a7c3bb86ad01ae001c3208643000a312c3858445188d001604d869900da01441408b77013a1a6c3c286e3012a035c00386410c86085c0998287000a054c5a085950b862d0a0a9c59d0519001604a821700da014404e869b0f0a1a1c0028dc08267026c140800718ba396c1ce83a30266054a143c09d0d361e1437181f103520a1a04dc69900da01441408b77013a) (ReplayFast.packedGroup 6 0x138436884350e7a1ac408a40298bce176c16e800706de0bd404c80c50052020e16280b480eb124419182cd188d00a617a87a9135a26d41d4849102a615a41d580d51896326c1d781af09c210d404881150d5e1ab43b187770cea1b6435b8011047a04d40148075049a051c0418bc68137024c04785e70bb60b742f1854b013631d461f8c730b522fb429885691c81026e2ed808f0bc6152c0498e110bce0b7417a809b188a2fc46498dcd059a26ca04dc093011e38442f385db05ba0bd404d85db0bc6152c05680b5858e2f9a056c2cd17de2fe40a982ee8137176c2f1854b136a26cc2b48c4b0366322a04cc001172a2e343e68ba68127023c70885e70bb60b740008b97189e315461d8be9059a0e3c03240678cba27aa032cc5d16fe178c2ed862f18a6152c09b89b313ce27d44f982f305da124c24586590ace15846ba40638cb60bac17883208063179c2ed82dd00022e545c68b9b09b60eb2016c569048228ca007cc59001712440964007800e09e413b8c3e800f02b46274003847a002c0d7813b188a12446234001839200040338003180a051401180d70002000c5f68c0500ce0514067801b0042003c05a8bcb00e2001c61f823b189e05242b485a9007200b40288031013900e61e783d11d1e31ca018c0510d3e1ddc3568862800f000c5f68007005b06040ba800991ce31e2003c00f0006317c0008bed180a019c0a280db17ae02d471b86870f0a1aa434d827100e2033c028809d02220f3c1e9843509c231e2001c00f00ce00b41a1800304760524137800706860004033803100123022018c06700120004033805118062f8411a8c13016e0f6404e869f0eee1c3c1ee83bb065a0dc421a844309c2303a001c02d0686000c003c00707ce09ea001c00f072200b41a1839d000623c462180b7042e0cd2001c00f005a019c0018009828a008c1e24003872200c41ce800100a2304c6018bff1c620f6405b8217000619ac00481f880630d0c000806700a20fa40a683bb00460cf40a28c07180630245ff8c01006202dc10b80650d0e1e1436580991c0500b60008bcb04c6026c11d81ed04c6026c11d80d900ce051406d800f016a2a8c01c805100be018c6428bdb18aa00b40378151013a0f3c7678093191d0546028823680c7098c04d823b01b2019c0a280db001e02d4551805100be01c4031809d079e19f41e983d51936024e2708d7b08960482031c001179608ec028869b0f0a1a1c03185690125018e34d87850d0e01440318bde813700e4131800f00ce2ddc0cc8141013605fc0bb800717de2f8c1f581a509b9026e007826300722ddc0cc80b501360a0c478409b84c62ddc007819900022f2c0fb823302a20f541d4809a82a3091c126807100ce05140678141028e02d4028809d0d361a7c3c287770d221a1c3568151042208a403c8bb300c2098472f421180e20cc20a8c05117d6054461e41f780ce05140678211043d06660008c1301b2300c6058bff00e20f540d58217016e00045e58051013a1a7c3bb86cd17c20b3412181f70b2a06a40cc403984c6003c0008bcb007208ec06c80b503da0364033814501b62a8c1b7867d00a209d413f825318a909fe0338145019e2a8c0008bcb00a201c40a9809d0d3e1ddc35683e10d46138213ac0d900ce0514067836f0cfa00045e5805104ea01c404e869f0eee1ab40a9827f0ad2169c088427f80a239fc62c415382a62fe213ac05118aa2fc4647806f088623b209ccc65189a15a4637403986de00e400383e104f500e6007826316ee0a1c0338145019e00842ed80b506de179401c87a504c62ddc0078287016a019c0a28021019e00e41b7867d00a20cac04e869f0eee1ab413f8263001e2ddc143832b00ce051406785e70bb60b7405a836f0cfa04e413a82470663093439d432b8bca176c1b784570bc6152c0388c9317e2323c6e684430f9d09d66328eb717d611040388e4482730a1c05a8067028a0084067803906de19f40288275026604e4632806f035e37343464039849600e2143c36f0cfa00046098c0b17fe06ac29880710002300c10b80b700a20b1412142638002019c1f182630656016c7478c090282051405580db050d0cae1f1800f00ce0cac0a081450036036c1984335878e2fba198c06701560a1e3238645050d0cae1c8800118062ffc05b821717c205fc1e34321891a121c6ba426387c6019c323864504c605040a2801b01b602ac143c0cb018205ba141cc4509122fc213dc0670bb617940bf8177000e2f8c27084dd09e2114a05ac067016a02dc6ea86a484eb0ccc1e880710722019c0a280cf00a2027434d869d0d3e1e143c387770d0e19b435686cd04ea09ec13fcbe71c86044213dc067028a036c0678051035e00440168bd51792085c1668dd084eb019c0a280db189a2f4c71b8c3a84c70f8c00780011806302c13980710b6a149c6088711035705dc0038d7b17f505267718de31899024e0318bd2801f00045e58067011e024c60285a9028a008c007856901af0f1463a400f801e024e047806701ae052411d809304f5052606b800100ce05240d58343077630240118144835705240478b7701ae019c04981aa843f01445fc8c5d189605fc16682630d5e1d8c3678dd1043e3272108c067028a033c0008bcb00a201c41ea856918762fa4166810f0d5e1d8c350809d016a))) (q (q (ReplayFast.packedGroup 6 0xb2c1768a0a816b39d402a828b1b9e165c10689cd059a2f92049cc4b187201541068dce8123179c2ed82dd187a2e046378eb700eb2f4424584930c5e01d473a400d8bce176c16e8391001a024460b8c19184e2f8c166809281232f44245849302f601b431780b91cea0ea40a98053013a1a843b18703016a15a42b3856116fe30ec1668091135227343058de6816b05ec6258c5d059a3ad204dc9fd140a12442b48c9a80eb159c2b089a901362732033c4e3017600ec0cd814707ea0212032c00b193500c632386431bd6091a00ec001174e00460fd8b96801b04e47598a048007001c32386430006091c125801d036e09b400680bd1cce001c001824b036e00340d483910bce178c2ed80a90b6a0b74293801100ce06240008b95174639445c6805503f203541668ec2801b001c001824b036e06a42f185db001a02a42da801100ce00045ca8c611ca2015476640118002178c2ed8067173100363218647048e092c0db826d003a0934006839102f601b4018801100022e546308e5100aa373a018c0011732004605d8e668007000c05485b5000e179c2f185db0022062416e806500ce00c2032c1890a4e0e446268c3b18b22fa402a80d5059a316c761821903f9004600180a90b6a001c2f385e30bb60b7400882f500ca019e1c7854680cb00045ca8b8d059a26a2008c391189a30ec60c8be918b6015405c82cd0432363a001c5e70bb6000c62a82f505aa0b3c4d4400f8bc6176c1c783fb00c900264fe8a0b0c8a190464784cb098a27ec4d289fe8007001c0338d7b001e02d400480d7025a0bd40658d7b072205ec24880030f0e1bfc6bd817b00ea3ad2001c06d0d6a1b54008800281af35ec00084db0259002617a8007072205ec03686470c8609a400482510166243c3d1891309220ea4623809d035e1b6a05acd7b0169003e6bd800e80cf0f8c0338c3b05ea28144fe83a7092227dc62383f509b9019e003805500ce0f8c26e80d705ea036409640d787c613742718391189a306405c812d01ae036650283a707ea27da06bc17b00da179c2ed813103361b143b186a1013a0ea474040d3872a0f32056c17b00da31345da8c19029602cc0cd882910461b141d48b2680cf0154003839102f601b404c80ad05ea02d40968491184602e450283a9013a1a843b1870300cd02d60058c66815b01cc17b812c8133191c322864304d205ac04c82f5015a27f42488337178502b660d8bbb18ce052c248881681332ed460c8c5902961244411407d80022e5c26d84d080f70b8c5044067858a3ad2032c5470b5900461268e1902c6051c5ee80d3026900260058bc2800f00042f385db0bca001c0b88009180a302c5c78bff00e2015413e808f1c22304c12e825f048e0f545fe8bad049a00d40088029016226bc25f865d07320b745f08c0d08a20b3421c89e0802300045c783bf072a301a004c009019e0042004c011000238840478b770022001c32386450bce176c16e80650312002412e825f02d60e3c0368001172a2e345d38b9117262e2402a82cd07aa00d40a580b1102238741d388088013179c2ed82dd011e00441c7800880cb179c2ed82dd011e00441c78001172a2e345d384db17460b340334005800a084c445401180da001c0b880a91c0e39ac33e8b7700ca31d461f85a918e639bc199853117da035403e8569189e01ec12e8c2f006a004433687870d3a1c3404e8dff01620f6a03ecbed0bce176c16e8c3f015239ac2d48c730a62178c2a58e4080cb176c00380a91cd6178c2a585e700ca31146498dcd0159019600380a91cd62ddc2ed85e30a9619f4703806d02e2191c32285e705ba02d40c480d700ca08cc12e825f048e092c0b5824d0352026406c8c4317ce305c2778c29066603540a580350162004403e807881b30b345f78be317ca2eac29880b117ee084c0f84099813238bc71980999366279c098880e80cb176c2f1854b00ca02646218c3b18920bd42b4833881af176c2f1854b0c8e19146258bf919160b3464e852d1366279c38a813104be05ac40740b58bce176c16e8007015239ac05a40ad85ba2fc416689c481330b3405682f517d10196032809385ea1ed2004c001172e0bd404c4007800e092c00e80d7000e092c00e800100122e3c06280ab011e304c5ff8c050bce178c2ed854b181214c416e8be1059a27d432e83e1181d0026003824b003a035c0038233012601ec12e8c2f006a30fc02a808f1cf216a463a806d16ee092c0d48c73066614c45f680d502f2004433687870d3a1c3404e8dff01620022049c0070496007404980d7819a0f7c0554093800e092c00e80930bce176c16e808f0bc6152c06b8c4517e2324c6e6812f191d035e04785db0bce0b7405ac0b500ea2f4205ac5db0bc6152c05a8c4b1886311c62484910a52279a05ac5e50bb6115c05a89e713ba38cc2d38c8a816b18bc24884930916326c5c28e3313e626cc4fa85670ac2026e17982ed0cb235d2049c0cd07c202aa03ec6710d2900a670d807c800f001c34c81ab1809001e00382350bce176c16e808f1c22024c04d802918ea30fc2d48bed0ad20b2405a40cf80020e3c5cd40b581aa06bc02a836f13d216641f584e1086a045435787630d9e07fc2958c7a8053179c2ed82dd000e0bd40148c4517e2324c02a81af01aa0b344db89b50cba168464781ff07d6) (ReplayFast.packedGroup 6 0x2422006c00d17a100b60008b9f172e15a40478ba6800b000c0028c7500022e6c60e8c3f17da179c2ed82dd0c8e19142eb86410bca00b412f824b004205140a1818d02de31e408d8c770c5213dc22882c91aba139c4f7402d8256179c2ed82dd1332002e6278569011e16a2004c00b17a1001600185e70bb60b7400480c502562664016823317a20a541fb8004805b000c2f385db05ba023c00480c5025626642f185db052a0fdc1c785430059007601e801c805b003c64982cf1b9a271200ec6470c8a3a1a008c13318a5003e5e88153074e26e41668c3b0ad2312a002c00500170e9c00582c71371001662282cf000a3242006c3a71371002e5f382c513710026095899900022e545cf8b91171a015413e807102ee0b340478ba707aa15a45cb824704ba097c125824d17262e2401080b1006a00a40a283a7031a27ac32e8ba28007000c004800b1806301402d85e70bb62f8416b82c70406222c0da822117f9002e00480030476023c70840098016000c00480011736191c2eb85e70bb619040078c2f023a045c63b862905722f5c1598c7b044e1884442400b801a0bd400580090bce176c16b8bd11af60c8c0088ed513510046248801118ce39b4444400d80120004001823b172e191c2eb85e70bb619045f482d7023a045c75e86290576272c44582e512bd002e0bd8009000608ec11a805b0bce176c0058bd9001a366412682d7040606a475286d70eee1ab400e81fb17e23b540298ea6803b05ec5fc8053063d003600480030476000432385d70bce176c5cb800f18562fa408b805301aa3af475382b905ae2f4c354803705661e144ae89650d4e04c4075400b80060024064817b047608d402d85e70bb6002c13c800d022e0b5c101820903520a4414a8bd1049a1acc75280ab0dae06243bb832300221ab40298e4e80230b1c191400f80b6179c2ed8dc2801b0bd4064800113fa136c0c483ef0f6d002e0018009000208ec5cb800718a6175c2f385db0c8217945f4811d1d7a315c314845305ae10ec70489de8013000c11d8235001e002463a8c4f001616a42b485a918be00045cd85e30bb61904321838f0b8631ec2a08c730b722d8a005cc5f183a02e40b9823b0292001c01c8c7300ae0ccc04e869f0eee1c3c1f1899d0b690026320800f000608ec000864300162e7c62a82f514162814004800d1926165c2e18a06801b001c1f7807d0b61002e0018011071e000c0078011003a00c417a8041005a004417a8041018e08ec32385d70bc6176c32185e5072a0d2c1cc851d00160244133808707ea0032048c05b0bce17940da81eb00ce009c22a80e4805b08ec04c86470476190c13482f50bae178c2ed839500fa150428e8067005a191c321826918de38e46ed4067836a07a2018c23b029231741c7823b189a30644d58c5901720f540bd82350bb617946298057013a1a6c3c286bf0122019c018409187aa08d40bd8c4d183202e402b809d0d3e1ddc387833313563164323864502d62ed4056814b09c620a441784d70b4210d41bb401d8006004400383e30b6201f400e40418c8a190c01e803b1c2a01040a783cd102e206c1d3881480fb176c2f28090803b0f8c063805b032202aa008c23b00022e5c03e82f5003a0fbc50289fd0b620e9c1fb89f6801f000c11d805b0002175c2f185db0c86023c0078b9b18ea313c2d48569071e31cc2a08c7b040a14a40da8395185e147c638850f16a9003e04780030476016c00085d70bc6176c321800f173e315464982f5071e32142a08c91040a14a40da83951866147c63f850f1451003e047800f0006176c2f28011071e0194048c39907f6003203ac37f08a501960628294802300045d3800104760042007c003047608d40be800f18ea313c60e8c7907a6124404785a917b215a43e980cf18e619ec38b87870d3a0274058843e801f000c11d800f191e315417a808f19261974505400f800608ec047800f00163162007c4910d56002e17a809a800f0fb47474003800e35ec0018bff180a179c2ed8c0f001e304c32e82d50015003e6078001171e2ffc60285e70bb60f8c16a812d058a2734262800f1381001e0018bff00aa302c0388007180a0e446018b1517f605dc05c80751c22304c1ea809d0d361e1437180651b9e0a341268595049206a40f84075980a2ffc58a85e70bb601d41d4809480eb01c403a85b700d901d605c817700aa027434d87850dc60194146406d87c616c2032c2191821000e0018c7500ca35ec63c85db092200045cd85d70c820e6463b862918f6188453e40658006001c63a80650b52317c2f185db0c82190c2e185431b1631ea032cc5f183a02e40b98c3f04e201540008b9b042a01b40328c7880db01b41e984911b9e27f453c824d0472091c627406587de176c2f2800f071e00c61cc800d88a6135a001c00d1af6000a005c2c51399000e00185e70bb6002c6498c8f0cba0b5416789cc8017000c2f385db00ca002c6238b8505aa0b1403a400d8006001c1c8817b00da179c2ed800d188a31946498c2100aa02e416e8bf11cea0b344d489cd05ea16942cb8c551dae0a2a006c0070006179c2ed82dd001a091c01882610122305c5bc8c2717c60b3403a4091849a179c2ed82dd17a2122c249839102f601b43178091017239d41d480930ace158405a8b7d17ce01d4029828b0b2e)) (q (ReplayFast.packedGroup 6 0xe4629a813b0e910dce2028372870b1324075837789d60dd60af879e86e7116c07581fb0e461e721b8c0fb00f90d46259808e868f18541a1c66500c50d0606d813e8673165c0d54337811e17a404e4335833205f43af43318182021a196c5eb01290cae0a981348647184c6cb43218e421d2c0cc85cf035d0c7e0ef80ce85fb186c22b42fb853e0b4a17cc40d01210bde1b0809285e7103405642ef853e034a176c475011d0b6e1b3809485a7186c16b42cf82a204d2166c61b08e21142165c61b08ce1142160c36107c90afe2828026857b131410942bb8e4607ea15cc5050a06009a15ac141025d07c625081f0851b03f405641b7825e0a6c37981b685173a343114287853606da141c10900f107c620381f084ff02f4055427d802a07920eac0cb03a909ee25a816e84ef16441e6427583ce0c3c0f381e9054201f2139c347068a17ba138c30f00e1082614f807083ab13cc0d34179835a08240bc81d484df11942068db284c70f7c0024261818221ea12fc341067e17ba129c6651af905e60bc86d6849304d40af84e884870b4c2f082da84831b64760831c847f18c4714423d81fe115211bc6311c5508d62fc8d848193032414a400b82ea002a035c06b06a108be31b8bce845318c46b540618c623682028c05100c1087e3198570843318cc2b742178c6615b2109c6350931084631a8494841b17cc28b420b8be61462104c06f047d015e02b8372840f015c1b8420580ae0dd2089c0530225043e029810e840717dc15a41ff8bea109a0fec5f5084907ee2fa842283f318c432f41f78c6e0be20f8c635093507b631a8496839318d46b641b78c6e0bf20d9c63705f506be2fa8420835718c433041a99ac620aa0cdc5f30a3506662f98512832f17cc28a40098bf200220c8c77f0ee906163bf875682ff1dfc395417d8efe1d32099c78d026505ee3bb86f082f31ddc36441738f0a1b920b5c7070df9059e38386ec82cb1c1c37041618e0e1af20afc7470e8905763a3873482a71d1c39241518e8e1aea0a7c76f0ec105363b7875882931dbc38e41478ede1d3a08ac799022905063cc875a82771e643a941398f0e1b1a09bc7950c7d04d63c9863e82671e2c31f412f8f1218fa096c7910c7d04763c7863e822b1dc42ea41118c6a3a8a075c6310cc503662fc862c81af17e46c040d58bf6147a069c5ff0579033e2ff82be8187016c10140b980b6081a05ac05b040902ce02d8208815b17f4216409d8bf6147204dc5fb0a4902662fd8520812b17ec29140938bfa10ca048c5fd085d023e2fe842a810717f4218407d8bfe0aea03cc5ff058101c62ff82b880c717e431340558bf218aa01cc6111b4500060008ba2806f00045d0403380022e72018c001173100b60008b96805300045c6401d80022e22008c0011749003e3b786de801b059c3298164801311bc3098624800b01741c240038bce176c00282d7000631945f88ed5111608b46484003800604ac2f385db05ae2664002800100e200240c2815f028205140a3815d0042006c0068bed1736317c5de8bd700a6030c0598033001e08ec627856904a216a403c800700721a54055820b18e61ddc1f785270e1e37fc63c400f800600240c2815f001a2ef40a0815d17ae00cc5f68053000a317c0a28021028e01c461f82c9042a3a0c13880b31ba2094474c400d80060014004818502be05040ae812b0bce176c16b899917a20ea41d3800f04760524008805500c60b1c00640118c8e190c11d826900e22fac5e48bab17d200cc0598251006224a4486831b0051003e001812b0bce176c16b8999000a002402a818502be1914321808301a60032004c003000a002401685e70bb60b5c5f68c1d18be014c0ba800f187e08ec03e8c4f028a050c0c68147006e37a2007c2c9042a222a004c003000a00b4007801d00b204ac2f385db05ae266432386450c860024006823b00fa05140a180a1040606d4133808702de046c163801080fb01640108202801f000c00780638c8a190c069402d8bce176c16b800117362e645c68273058e00b4445823b042a2e5202ac071030a05040ae814702be00045cc8b8d1ca62e245c5827300a605fc019805500f21a4c3c3869d013a0f4c6bd8ba280ab00041268251048e2e5a020c43909ce299201bc3d31db50046038800504760524001803100220f44369800717dd00c611d80570f862fbc0038152805b01c40008b9918c22e345c8805302fe00b45c580d1006206345d183d3013a1a6c34f87850eee1afc356819d021e044416184c117a100c60008b8d00a601c40a08147032e1b0c36287770ec61ab43508111013a10d41e783d309c22e8a016c001172e2e645b986470c5e190c0b080db171209a40a28251124624740c68929121a15942b58063174500465f18beb02ee02e404e869b0f0a1afc0ce819717e6139c0a38bf5031a0502005c0d1021d0016002805b0006179c2ed800b030a0514010822e8017001411d805b000604ac32385e70bb6190c16b8e93133236e4135800b001f05841cc81228017001411d802c800b000c0028185028a00841258003000a04ac2f385db05ba2664007800b18e9003e0c28145002a00840a0815d02be04ac4cc86470c8a175c2f385e30bb6190c15d802d0106023c6bd8395071e14741e68543002207ac0078e911866324c5e08dcd04aa) (ReplayFast.packedGroup 6 0x1c2626584c516311c1e38387ff094a266a383c49f09561ff2382cd730c451c0e411849f10490a2e2f8828a8dff12942558a728de31bc454246fd8b12123a37cc6010c062b52368c5770da11bc6255882c8dd71bac25484ab106d1bb63768a4309622092376c4a909562072375cabd09622152373c5790aee2aaa372cd9309211b8e249843f887e1d42370c40516191b7e0e881cf10dd1aee35d87f68d930c2436446c7895e1b1a36dc58512451b662c1834f07e119f633e8aa48daf12842538a728dab0d3c19046d3894212b42538ab88da315ec49043dd87ba0eda367c4c903f11b36253880a857f026c06a836b057d1b2e30c82d889c3132427043f18bea0fc2364c3070fd51b1e25388248d8b186c22846c18c32018a10bc12d029e085a35fc45d08c22c4235bc5770d6d085e27f85a1042d1af62bd857911f9033606682908d770c2c47d46b98d7216142c1892e8d7325242c38ac88d6f15ec2bc892c8d6b2954255881e8d631ac435a88310952211235ac4ab09622aa2358c4ad094e12bc41a46af808a0212355c5310d551ab642784b115651aae51e84b1103d1aa652f86798cf225d2353c5790d4b15dc52246a385ca22a22dcc5b913011a862ab897e81830304042469f8af215dc41b469d85c2273234dc95f05c621fa34cc2e511411a5e243809c86570cac0ff46958c2e1502349c63309fa15dc348c1bb032d0f0e25b83c307ba023c20783ba89f313e404e468f8c16132c11f468d86ea13a2275c4eb1b22188a345c30113f91a1e1808a088d070b94453467d85ca22d233dc01903d519e617089ba8ceb0b844df467385ca2322338c413004d19be07383a88cdb165c2dd466b8196067c05545498a9216b2331c20f0a6908366ef820c8cc307f432fc1530ea1196632c89848cbb105401344978aa6125a32dc35f091d08a62ce855304511966184882c8caf18242ce81f88c8b033414a463f861220aa317c5970b422682316c4150bdd18ae2658b128c530b8c457428786020a1a270c0eb06ea1382313c1530f061242312c36b0bf3078404a45db8be217d44c941758b3a0f6a029c05302e9175e22c80548bab18c4099877b092116e654e82e5115d16de3bd86228b5b25c418287f68b53048c1cb811e8b4f0b844e141b7860218dc0db454986020c24409451585c2271a1c8c54d072110be3048514885b10bc21645258aee152224ac3050a4912262fe8494875715d41d542bd893e0af211ac0d904690bb625982ec877f15dc1df43c78aea12221b8c30f06e10e662a683c68663129c1cc41d581820cc20c6c18903a9002e029800a81c7063407144418cce11022d2c4851af9168e232808e889f11c42274265817e09922cfc1b50171166e2be81988b3317ac2a345718bda0b622b7c3ef0adb063c26e456b809204322b3c9f9060a207a2b0c305104114c625085308a930d3c1df45458a8a15242bf857d159115262a28b5b0b062b5a2a2c5750af215dc5654531895e12b4419452f896602b2296c60f0c0a182c5b5452b8afa0f1c0cb84fd159d14a630c85010a8114962528dac8a47142401345218c021d9c0fc40e381c60512196c30d0659072e29081cb0fd2073c3f841cb8396073440045218fb21f940e887da8a3f26f44e0845b13750e4627d83c70b3a0e4228ec5830331146e25b80828a33128420381ae84cb099414845178bd2020a28ac59d0a65109e25084268a2713f42bb81968a1f140406a44f58bd2177422944f18a9217742a244ef8c0207e2270c4a709d5136e0738193023d13462c4809c899f10140d7449b80ba103422940a5890a015424280a50c2235f4332849b0f81029605380a509b9126e053805d00b6149c2d9849b1a6a34c42948d368937126c6aa852b1aad126e29685311ab50ea618883a8865b163c0ef832d00e112662808546803f006400f80251ac20242234cdb101850ed623483b507f9125e3018622892b103430d85ee84c7098c1cd449389fa0662248c6010c450dce2538372891f140404e43358afa165c27e8335042d122e15180f7019d12262ca84ff042d121e1aa8365004d120e0be876a88ff0d34048446b99e60b146744455894e17d414e8317029510962bc8424889733bc1648d2a82bf057c275444588fe365a220c46b064510fe0a981ae887b0e9c6af443b88f602b221ac1470dd510ce30b8074886312cc23182f2885f09541278cca885b33141288d12885713f40cb4211874e0842213c40703f5109627e8239074e087a211c14f0df10ad60a78218838b13fc2bd8239056a08620a5c6370606071204bc4c503d901ae67e8d0502963342015c02b012e3aa403544218d0607ea1fcc1910f390aee15d811c87e30cac0d743e98be2188c3bd874b0266172c0cb43e7837a02d21f2c6310af61684099879b07b507162bd8239025e1bcc0fb41c3838607142f743e18e5e1d04275433186620c4404243db8c1206aa1eac18701550f3e1e78cb50436349a1e7c22d042a08ac65643c78afa0e7a1e2c7970ef10efe27e820a877b16f43408780876b0174227415f82be04d2070c0e102890ece02680268763141c1d7c6190bdd0eb605185b080af0f64294805682eb05d46e48112875705743cf8733029e165c10b85c703f10ea625d808102dd0e966b481f88747120c06c43a1858e338a1cfc4fb032d0e66202845b03f5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x81e32980ac83e705d4713839883630c14099418389fe165c30086330be20b8c33f833306721d240c182f10b7a1da43b5875d030a0f1c10c85330a6a09e421b81f3036208e418e82070e0106c613c818303621dcc24683bd02660bac12043bd886e0f4c27284cd0e72081e706820685e318042cb84ff042a14d40c2876b0e4906c617881b104830904750433389fe165c30083bd0c4608543c042b58be60ad2103c3d10666081a309c3610b1e123a205c40b014b1ef43e480a50c261eec26487ca88171e9c17287a081a303442058448851b12e4146411182620442412c4b91049287e14d830103652876202844694330d842684a0f858e0b146724a05895e07fa4ffc29702291086210862293fb1c8426749f58c32243c2f582dc8387070c12549f38a7a02d247ac1eb03d21f3e1868da6872318241c84277810209da3cec30f11e91b262bb87ce8d8f0c3c3ce46b58d8e1ad235dc6c90d7518962c88624892715dc24942db8b1a0b6a0ecc58f03b127be01f81b893d713a41ba8d9a910b128c08e44f988ee14ba1f8c55311090ab608e872303f60fc4156834d09f235d21e2c3c50921018626280608d8b1b142f682d293d3177c2f080e4817702ec04349e78a060d6c04e402d805a29042568a528e3b1c744bd49e38bd6177416b49e188da13d21cec6010739277e3f6811e86770cec496490f8c32151a0ecc50503b20352384c709121e2cc24eec505133d1dc6209834a8a5b14b43b849b781fa069423b84f7001a038c056494383c6250a4dac69912e526ce0f289af836a1fc24d6c68312f126ae14f83b0934f08e412c402d8942128c51e401d806200b400e49a58c6a18dc51249a18b0e15ec524462d8c2e18b24cfc58901a923fe47f8af3095a2b1a4cec64d0b8521d604f8290848f37b4148402d848e21d4128802c84fb008413e43bb8776000a4cdc5ed00f9176e2fb85da873b14b41ce4943861e250a4ccc0b50fe104f609e80e4929325244ad4837937e13144e046e1906e1b8457349439af224bc4a149938c3224b42f741c58b4207124c5c92b111525964bb895d85ca22924aac76712e925466a08d1b049e34f24a4cb6f047228ea4a1c0f300f9250606a85eb00e124de06a85eb0a061414067893181e6009a497c2a10546009a496c2a5125909860238260925b0a9c013492b862e2262489ca09062e272a487c4c91619122e24580cf0542009a484c6a312f523fe25384a9156919f633e8986828b05bc0b6819f028923d607d807891e317b416a41b78bee06da476ca7d098a2a121e7c3cf046208b410e8ca691cf037406f85ee84ef12ec13b48d98f921e842ab87c091370b9445846a38d462a12442c57f05151dc63018b248edf1a6c3b889848d371dbc34d4233880e1284333421f8466087a1cec6091645087e1ce821e90f70284194487383a2073c43c45158a2a2602431c6190a851e7e318863316011b8e20386e2877b165c1de84908ccf1e7c09744458c2a199c2224837880e1024571483588be2b722d3c5a712f920ce25089e2904b03f421d481b893e29f240bc6170bde148e28385228e171c2c013472b869a1caa40ac357010520462e981ec9017039c405480f88b2202e1a68092900315dc21542f388ca0bca3fec34d0e891a7634e89868fe3186c16c47ef88260ec23f4c5850aee255a3edc3f7149919d633a89788857188c6b9842a8fb31d2c390842b0fb207ea1bbc3771b351b0633286c08fb3039c0e380ce8faf17240e447d5838e01c2237c61308dd1c4638885750af615dc4a5420b869a082a3e9c48500a91f4626284c916151cce26287328f9f13f410c47cd8b4225423e1c6330376124a3dbc61500a91ed631a863316650ad609684fd05691ae61ae87448a3314643c446b78d6e1ae2349c5f30d251b8e2028a6289bb0d3c371445188a2114c1f584dc8f670d3426847a98aea15ec49247a585c6240a3d1c28511451e5e3a087968f331c8c3cc81fa8f3f1cb40f6479d820a078c067479981ce01f228cc7310e4614623cbc4c909d11e561b280988f2712b4561446f88de01523c8c1330f3607e23c0c781029a14d234ac5010d291e3e3a38a5e8f1b140404c469586fe1a523c5c5890a1d1b4e36987868eb31d642c38579126d1d66557857b12551af635e875911fd1e2620381c88f0f1e1c254849f154d1e1e55484a315c91e162e483f0875f17ec28083ae812f101c04b478386b20252386c70d13091dfe25384a116611dde3018afc8eeb1dbc3b8c9cb05be22ca3b7c2e505c2222a3b3c2e511451d8e24f8ae68ec3140c04e475f89fe165410c475b8b2e14823acc5871315068e0d1816f017604823abc6070c0a26f23a9c6350c662cfa3a7c6350c6629e23a6c4a9093e27423a4c59709dd168e20685a28e271c4c2bc857b0aea24c23a3c3610e8b12e407e873d88f6024a39ac7350e7715e42bd89168e6b248c2c38a488e671324531472b8806023a392c59d0aa616ea38eca8505c2270238dc3610df9196e2c6865a8e330d9c04e471793c6128c4e9447388e6035a38ac48501ad125e3098054885f13ec1cc8749028e35a409d87810cae10bc21b84968e271c4c56b858712a90e96304859d09920e92389c57f0b0224ba388c7110b0215f44a4471196b616144aa470f8b12026a2e8c6e90ba2080a386c307124d1c2e30c85090bdd) (ReplayFast.packedGroup 6 0x19340044ac995922a420e1c5e10bb2179c2f681c290231c245a2410181e2040401346d58b061b521eac0cb07a90c261848b6287af182440840758c2e01d2102c3d704091b3e30586ce91e715ec47942118946084221bc603086d1e062be878096e711ec5b94acb849a2b2a40ac4b7102900766f7801c8177119c05d452d8c3a14b21f8c60307e127be02c89ee926f0c3c49b4b7d854e0b625bdc58b1bed13762bb84dc8bab17c42ea49b7896a26da296c6010a59025e2508096837301240dc45718bbe15c25bcc10701ea148a32fc4fb0a9e117432f432189520d3c230832095eb040c17948c5918a157457a4b77894e1e145ab42f788f60bda3d9c4030bd21ecc0d749eb899227aa5bacdbb070e13c232fc65f099d169633285a496e704045b8c36301210fbe28083ef0a812da62fa82ba96cf0d4c0474b6581fa04a2146c4770519199e25281310ccd1b5625686d487ab0f8c1ea465f8cbe0662502c0e914092d8e07484af02ad10d61ca8120832f065c21a8202957b260c4e482e1154128ce5198b690b422db2519c5970b3a2d9234ec69d1549283e5b58b710b2a2dba36dc5770db526ce1f480ff1b4d204627f85a10a69096e1858077096235bc12d46778b0e28ba241c59d090515ae25b808e80df01bc33b407380e62af466042138946084a13ec27d0ad5080e14d8301040514fe29f82d88a6704c429946858d0a2cb449689b28ebf18dc14e87728e17369c10480ff00cd138622d84e08857117c215420f941e083a364c5eb054e0a9424384d08ce336ac3cd86f50e5e20440d9432b8fd60c0c40942578bea0caa039c073157a337412b8cea817b344c1128cae811302f404441b18c6e06c2211c5970d91086611c875e81bf037c33841f78432108c0fb4495853e0bac385437986f2186c20685fd06c60e2c496801114661fc46d8802689170ae40ef8b14859f0c14167849481830c340ef848a8087010c060407588e201d21f0c49f098a0f840f64b5b8e122d4a507c21d141d083e507821b041e32925abc46105152d56010801503d12d0e15c8098856b15dc15a43d387a601525a0c30d125e033a59fc099013617ac32880ce967b0d3c28e4b3986d2146a3cac5010f292cde14f80ff01a52cbe188816888a711b4593820116662cbc209838108a52cce14f82d308da08241938a238c9a194c5114b2f91ea2cb6024803f024923d601380ef11e92ca606a865104112c9e14f87f0863f0dfc24c4251861a0c7a127c251199a331c1278cc8963313045944b07960e132459645bb965e1f445a143ab8bbe17b416b4213874e0eac10944838afa153427d85bb09060662584c05b161103ce18682a301e60c7a3afc5750ebd19fe1ae867e962b163c04a4b118aba232a587c239053a0c5c18181f6961711743bf4847897202b41c987bc8eff10141a784ad035d1d8e42384af09562bc212ac77f0ec62bc2119c6350bea08ca128c2511a76095468c425184ae09446884b09836a0eca580c45f08c22942579c48d1b7609aa29fcdb1016902de29d853f0bdd014605b805095cb36340894205888608121d9c25f07652b761978acb11f52b5e328807095ab2a042308a5695970cbc18189709593270c18b8a00958f240c486831712512b0e4898aa4886f13ec21b4a8794c22a1c2308aa4957b2af412a824f19852af665f825119bd27ce52f882d01d2261229ec919123e1184493432f860e0c044864057865e015a1f6c193024d00161f689f30a7a009400240af88b6297a015c0af0055012e025810c941f283c68682311945283e11282271959112e507844a9573068427b4ab3894e12ac3f04aab90fe1b7c4554aa9895e12c45564aa3870e027254fc35f14690ab620282ac9527101422e81fa94f30d843c64a7386c2168a51cc4b308ea0bda3dbc4850f6d16662f08598857f163415f43d38bba17841e9420b8806173c10587bc946b163404e4a3381e2119c0924517896e0d9c28b82da946318cc2bc84b10265216e334861506511c163828492908f213c253885a8e0712ac25388468dff1bfc38145f98b1e0db42fc4085817e0212517c30b095604ca514c0e7145128b61a78492945311c4091495d92ba29ba512cddf0331288e0d084d509ed1f0e2bb87c29443186416e49af8672389c28949ab8b2a16ea4d3c1cd0a2523ce18189a686430c842db48f18086022a475c2a100e123a62c781df0a1d237e2c780d48faf12dc1b3808e8177103430d8452807700ec05d43bb8446352a19ec3bb067a000a165c40d05950846204821087df0fbc2d847bd8972020a3c0c54d0b3a18246ca47398bfe01f432385ee8e4b177c47847018e0208b4113821d1a111c06380820f0442349a380cd19042a34320fcc4c51ad21cb43eb81f88cff12dc04945378bea12bc09942238a6e088c47188f30a9a23aa29bc5370cfe23842a988de8cff153c2ac88e88a6f155c2ae855f16ad088e1118b5f0aaa2d62111c5510ab62da2028c02f04460142299c29d0365139601f81eb03ca163c04e44cd85be25ea246c1bd018510de2a78536885f26e4170897287f3040c03c43e9925e009c077807c87a701c432880d487a3101422e862703f50f1e14f83bd935e2662199c5f307d2171c2e28690863b040c23d809085e30fe46cd41a3861e03ec0d142eb8bfe26aa0f9c391058a07ca120c553085d)) (q (ReplayFast.packedGroup 6 0xc3c4cd87bc805700ac04f805b00b21e8414a83ce80571e8401587c100b6017427880590b820f3a015c527014a187446c84e50f5a016c12180a70a4e029402c87a105ca083c1e787a710ea3a5c1e3824d061a077c3dd81c90f7e1f143e581030aee16843dc802b069e12b432f44e5814a0b8c3d044c7858e0b1467340a78a4e029c2da41d383a634b2052c7c90cca0e8c0528062898715dc3ec44898aea26aa23cc5eb0bc2179c2f684690a8d0cde1b084791b2e1924325833688eb18546d744738972024a160c5dd0bbe11e416044658a0a06d406a44438e6619f2102c5d50cf905960b288f2830306042218ae5040910ae50d8a93142910a6302860114e10bce2ad88b285a317cc2fa8af6859f0b3c42642bb8c3a1564119428788ea12cc049424b937a29bc17188a4808706d405a81b5072a0bcc2148043036a0e54179803f00b236ec1688287056e0aec1bd83e8808701b41ca838f07ee06d401f80590eda0bcc37e8067061a10ac6dd82d11b4e0dc4021824b0b820aea125c58b036a092c134442b836a0e543b682f30853030c20cc61907e1102e080809087e30a7c16b43e18812294a1e5ca6508ba29521dac60508550cee03a84130cb901ee18289a900f62262191c9c3151e0b8c45543098fba200c171882c85e700fc0f5850109c90bae1a482ea81cb17a40724287850e01f4328848e859f14c42588ab0857b117423088ca857718640da85290a82019c0f58507061a26ca143c1b500ce07ac186807c84f30b8c4e442579116226418b88b484672a34550855d1161080e2148d8283f312b422e83f083e30f2c49e41ed8c9a03342e141d3859233c20e4cda70649070635684af095a20fa0dbca33141d065e2c78a2303b2121a0bcc5e10bd6150a0b3c7e9129a15ec5ae41618b0a160c48b415d8fae17a416d410d88f619fa037c4590245006e00983b50c9a006c0048a848037006c32680130ce1006e0098b6300de297c3298a7300262d8c547806f14be006c2c1810c80372d8c009806f14be194c00d8a9705e6039c0ae85511165057600d8013152e13ec504815d032e05660e788b280df19340378459064610640ae8013076a0c441868a09105a04c40ac81b70f121cdc0b08309032603720acc01314120574188882d0262106418689f302f2287c1da8913150d01be0ae8013076a0c44186824d00de2d8c5048131105901be37f864d0012101c20c85f705fe282441687c713e605e42138159143e0a1c38f872704f21cb40b0816703da07c418482030986131c2b28195035a01ba0aecb6302b906ce2f987c282bb0c3400989848037004c1868b630036261201ac6f50e5e06cc2e981c880370ed4009831116c61bc400d830d0ca20bfc2fb8a0914fa2a1431b8131006a27cc52f8407036e1e24398815d0dd21c8c10181fd038e143c09a8511151d06de4768aa482f31bdc37d872302a20574213830909ce1e220acc407026218dc11982bb09ce0b3a01ac01316c6282400d8a7d02620ed454283110de219445528159006a2a720acca090c6e17dc17f81b7026a04bc0ae81f9057a15a454e410d84de293201ac5770af22a3c52685010e31006e188801308e620b2009c3b50c3a0c34329864700261dbc232840b0381004e01a810d076a0c4437f801b0c6e074c30e85f1061a0564009881f0d52295c06e8193059e15f42c18a5d07ee28f2009c15900260b841da83110dfe006c31b81d30be20c3432682ff080e118419d82bb0e421d04276819308e203744e1857d0b0627241fb8b8281bb11c409184890042105406e8075133105663418012806b004c1728035114d055e2bc8256806b194c0098a7305ca0ed418886ff021a006c0e982ff049a055c098803482af0c443ee403585ca00d437b87230676228a01ac2e50a160a6c31b85f103660a1c13c88a3080e118419d82bb0e4e1c8c0b0873103e2059c0ac8565040600d40bc410d876a0c3430e890880372dfc009c3b5061a0c440ab8013003601646bf811f024e119c0864157861a25c41f083b5061a0c4438381d30ca6191c17f847112f625e40988563038225d419d871f0e4e1cb40b0878902ae12fc0c982cd082a12222b1c3e1061a25e409883b512f618dc18887070c3a074c2f882ff12be181c14e85a30d52101c230833b05761c7c396811503e2158c4c045a38c3a0c341f08979026218dc1da83110e0e17c432982ff04de29cc4b9897d0b0604dc0b58b890d390cee23084268383103417985a316e60d4c19d8101125a07043f843e1861a0c443fb41d3876a0c44186876717220f840e987f687c31874484846112a9074e0e981931451074e5c8830d076a1d9c5c7897b12f225d4098840707c2261a09cc13903a51d9e188876701d20b943ee47678ece2e4632980e705e52e3e1888653061a039c409897101d20bcc4fc44f3898a13ca5c6c37f0175288e511809c8913048c093803d02190cee05d833b09112ae64e682e31169288e15c81e101351a5e0ec86968ce3002453e44f38262129433844d588da288a1dac64d08da194c2698ab90769134e27984d309aa11b40938059018e02aa5c5c40d06a12e264b8822f12bd039607285228fff129c3ff4b878bea17dc44042a78bd60a9c34b402b997a00ac66a4b85807e047a5c1c323093710bc526440b8816126a5c0cded034d2dfe172889896c7) (ReplayFast.packedGroup 6 0x19c42c4834a882f0e0c06a4037882e001401b80010ce216241a5800503b20ddc07380b504860c5430e867d12aa24241b9896486ef02d41bb4417800a00042c483ff870602721f9caeb0aae23021e5cadf0aae22fa1bbc5a902ff1fb41214037800200142c4867106960fdc35d86b10c3a19f44da85b90af205fa014c55705ca268a000c0050b12123c1aa878b0c3200042cd80ef0b521fb41f84001800a14042c4848f0c321e2c13e83f3000200a42fb83890d2e18840028589091e18643c5827d0ce200dc1bb83ae871303b40904377800a162424783650f160794232857080531884014427d8716010c24c418196020f2a014c0050b1219c430c85fb0a0200a434b80010f16012e16c8043006700dc473812480530014000871b0f16162424783650c32079413e846509320e2c0924001800a1c6c0258589091e140430c852707ee19c42fd82c308b20e5c1c484990402121c26b800111ce187436982d70b520c540c9867d0c3a1804484873306ed0006014803303020002134c6af04d10f564f3809d0bd2141420543838bd60e0a1cdc09b01aa0db415c43838bba0b6423280b48697266423287f0834f028c05481a6865712b441c42178af20e9c10b430780860e6a16ec9210606280215dc4a709522ab20f8c4c9094e0dcc26d837683db0dcc26d84e083d313243188248800b00140c5c15f1512155c455417f8c6218742f889090e6609220bbc32b060a0c2c4864019804a00640f4415f8a9e1574456402b80560c1c180886c821f16ac1c1854081e3278c2a040ab894e12b445c402b90fa0c0c43440058c3202ac2fe8005053e040c23d87cf05de369c5aa86470ca602b40498b090ae1001615d80ab171a057c0bb85ab08f60fdc1ea83b70056080429c800503da049c091856b072a0d2c080402b82be0aec055810f031611ec0bf81ed121e166429180f1005505fe15d80ab02be05dc23d83d5071e049a0bbc10f030e11ec30c812702460e3c03480f10a4615020afc0ab05762e340af817682f31f8c2ae885482bf0fdc1ee800302f227d4100853903da15ac0bf815e83db11ec0348363073505e61bd8005144217b45b985a282ef0aec055810f014205e4100847b0c3207b42a085e90a0e14240bb8b730816194c2e181f103d62dec75641ed815605e4100847b06f60e3c080812482f318640bc82dc82ff0d4c1a5402b8bd22dc401541778bd21ab4423415f8bfa15ac32e40ab815636a415d804b0e6e1ba41fd83f708320c540b8815f0fda05dc2c981ed01ce1c6435881ab0f361c9c4f5817e83db09ac177417f8e421ac42f88a9308561b9c0d8884482ef080430c85410a0e07b20b8c29f0d95057e100837b000a07b2087c3f30e0d03464fe879a80af18c425384c90be204bc09a823f02be35a4394815302ee015c36740ab8576012c39b82c307f60fdc1f983ff015605c430e86e90da624244aa867d088613a43a087430e7e1c840bf8d6909de1c9c02bca93080a133c06884470892043c6c68056816f0dec20b80b68e6f0fec19dc33b089a15742b7c83515d1113645f845f11810cee35f845d08c22c42025c61906fe11c4269844f00ea13d420a844d121e15bc731820105f6062419d806902420e6c07c804a8e6319444ce46e98c021ba2393c8a50aba299a38cc8b50aba2a42374c605163a1574469410b82161ba21b4c4b7081e15ac08083690125142628485e90a0e0404056444d8bd211342a041ed847a1a0c32881ec8a7728c404f884288af17a429d84568dcf1b9c46245c38c9e192c2e141b98372020a383c3ff01551bee25787fe8d930dfc30d847100ea113c27a83ab0ade15020a1c1a516c9036e06d81428467187411942bb85761b221fec12703420ff2269c37f09a6113a37bc58704b51ba607b80268d932a342af88aa8a8715fc04f437d8c32150c487837d0b61144638184af10a908f6186829f0f9e08f403844f38c9e023a030c4130cbd00d6182831700c2131409880350f35118e2318b8a87930c14279428d834a048a141c30f050509ae021811e81cb040c17740e38622144205fc26704d6011e05f8294801b12e44db828d01fa11dc0d2847309ee011c1e480e3001900ae01580e4881700ac205433b80560cea0dcc02b037104060158100832f00ac0cb469780561a5a153c02b054d1a1601586848d5b00ac5bc43d580560f52341c02b13650de60158378818300ac060467f80562d0a338c02b0d91114e01584528cd700ac5a0448b8056122a332c02b11e9037e01580de8a4700ac291465f8056205a24ac02b09290ece01583b28cbb00ac4c942b980560ae21f4c02b07d117de015866a8b8f00ac49b45c18056250a2dac02b125d168e015892c857f00ac15f44878056121a13fc02b04fd08f6015823c8b3700ac6bc40ab805602aa1fec02b07f9009e01580268ad700ac6b045698056359a2b2c1c70d25158e0e38512887f156431e834f0a5e171c2e4843f0b35147607d83a880b712b41a7805b0b8e172421f851c8a5f1b542db45118b22020413544f1861a01c2276c1c701a5139e31a8d7686af0d5c2b544e58056041449843218402218a0aac155051509360ef858f1281083e396811083ab029c0674169860a14da053c5ed0a5d02962f68082801b05a40ea800c813f18d4442405d862202042c8826c80b7160c19040598212))) (q (q (ReplayFast.packedGroup 6 0x92c03d84c901d608fc3cd850d0aee1c8426788c4802710ac0148013038a065c161c1df0a2a03bc06741c580520004009842b031611c41bf84330bfe11e42b481d700e106e62ec847882bf17dc444414b888e276a087c6bf0add015e381855d156500a61fd814b02be06e402b83f711fe043c32780288373162425c8a1906c206e42f482c30571015e1fd815f029616240e285150d8e171c0ed805700461702327c51506e118ae58384c50c5514562f582a10546085e24384d0838b2b741fb874f0002043c36985f1038a145433a8217085d052e1fd814a8ba72aa442445098a12209a0a5c14b02be28641b085e900020c7434d445588aa1fcc182891088ab0c2c181881882bf0004087861d02bd1136319879f08c22d321f2cafd08c22d2a197c4ef0fb907164e282e112fd057e0af83228297043c00083f715721ac40bb800108aa052c2ab89c4829717c4456898b112a0f94435401d872a0072014c74f000217c4226832f0052052c449889511120714435414b8002155c1728968805300040148896821f043c0a5842b0b87042418780590b5701f41b183530b69052e1fd83f70da6052a2ccc6a9094e1c720a5c3fb0295153e187827100f204142da44e5861e13920a5c10f08560c3c0a586fd0f160d542e0414b80021a0c0a544e58b6a139403e44e193520c0c481432f865e2b2c47c414b8296115655c82e30bee228c45788a908aa21ba0a5c74f000217c42a785ab0b861664350814b060604742e982970c421e62226c2e105c6113444044db89b62144256884089b712bc2588ab484b7200c25789ba82f3136c4ec84ab100d043e087825b0e360fdc1fd86eb0aba05e425584a90fbd05e6375855d02f212c445c425b821e0004270865b04b5138608780010c3a0c2419184af0aba228a12dc3ef05c60f8a087c0010c3a0c2455c810f09de0c2c3d2410f8be2193c38d865b0dfa0d34310842b0f16000430e810f049618c4357879b06121d5c0e386ad0b2606ac270822d04b51abe3908133099e1d6212dc6310be2262c56382e31342096c4dc46ad8002193c3c58b750df91a6634c89188d431a84483857712151a862bd858513e11a664fc8b0f14b51a5e36d86d115151a0e38c80010d06262a327c64f0e311a0e2ae8ac88c9f193c2fb85c28c9f000430e85f1064615744c5864f053a22bc0a5886e8c9f1574000888a8bef0b8c44c45ef80f20a8423c837b0215170e00088890aba26c21f7c3ef139e12c440343ef895e12b440243e387de12bc1f1431f8c2e0c7a2d8ca450962209a288c7030a222ba2279c4f3156623022d5c001120e157443545998002276c2ae888c8a9f00044f8855d11291506186824c8107071c041426984d2099a208c4110b3514e652584b1105514a625884a513a1149e103807c8a130c2c49045078c3a0c8a20bc9250606281a20ac4af095a20f2087c78b03b61bf402685010bf6185c20b810f064a0cf42f78415076513de2e681ae89e712bc25387e289df0c2c43744e1931606aa26dc4af0d9911364c08869110e21f422a888288930b844be444789422792215c0010d35105e2ff8479070216d21eac58907a910061b0808287e700ec0b743cb86b228d2022c045009205ba1d6c7dd113204c4453437d8df61fec2558990869717ac29f40838132026c2f485030a0a193c0808082868b2ca407782b8857b117453642bb953615e452540c785762afc2568aea800b001457784a915610016253879280030004002804b857a0eb2002c0050a02012c14f80011652076c0f180c70c8619441d783e9068a0ce6294834b0b61031e02580050a022ca40f181db0c32031c04e848100ae09f407781248097012c2af800113060b9402541e586721ec40d5404b80020eb41e580050096163c280800103ca0f2c06384811659012e1e580c7090200142478355009a168c2808619000217ec1be86970c42012a1bec48f009a14040f2c37d03c90e1e3c68393070d0fbe45b84b10fc10f8e25687de870f143c32786490f1a13dc1c383ee87970014000850f0c8614043c686190bf61e541aa865d06fa121c47385a90fda0eaa1bec20106f9031e00080c7057a0f2a1efc099013617a427943cb8002031c1d6c32111610e6e04c8b3f071b140c282810a86ef163c34b43218aa622b215ec55f0aae2a52094c30310dd047e570855f01970af422640c7800a1404000834b018e163c32d8aa308020eb429440c7800a0d2c28080010cb6047c3288401075a032c063837d0a520c841bd838d070e02643418eb102510d2e1ef83e30a51047e32d85010c32143c04e8aa304fa0d941aa852909320f8c100840103ca02842cd8da901de0fc45c0811e80030fec00040c1821603020dcc01506da0e6c4f385fb013a17a42f185dd03710b0e07a87bc806f02d41214001800a000401b8589082e076c1c184d1090e03bc1bb4057890e0ae404e4037806e00143a38037000a0b0c30e83f700020d2c02b819701da0f2c1f9858912aa24244b2838308861014268834d0b5206bc0c98d9e80af0f2c296842b0c3a19f44aa89090b72259402b86bd0af21a621f9c3f30576129c2548557116d10ae015832f0d410fce1f980ab095a155c55f4037800a162401b83d586c211ec1ea4037800200dc1a583cb88560f2c22f83f28857118422e8b130aae232a1a5c001000a) (ReplayFast.packedGroup 6 0x187404782e108921aa44bb840508ba09dc15f408f889213f42bb82e101c61fdc04884b308ee18cc00985ad011e0d341ae81b3096210ba047c2e10fee181c2f8808f0cea100c25281091ae90a6631984fd03321cac08a42678c6613f451241ff8e420c340ef832d00e201e41a682a30542039c07f802703fe0d6440f8567146228f2094c36705b6171c208851a8123038c34d860705c60a6400f81810026188c3bd854104cd007e081847b06c2024400f841102510a66009829903021ad430e824b0026188c3bc877b0c6617c41e5869702660bfc2b78508879718cc30e85f1061a0c8c23288a28533040c23d810d05321dec6ae862285331d2c39782990926144c1a681c702510db6319813314621a92128c4fd0c661d2c3b98493080611fa071c0e3034a1a6c07d8250857f0fd424d42878796166c15f423381f612d40d2830f02de1204079812107ea00ea006c64d00190756143823303ae0752128c4810245038e17188a905c60db40c086330c0e004c30e86230ef61d2c39080e308e60944451854f0af61dbc079886e84a318cc303861d04a2153c2bb832284a31aa452b830f0ac601e2071c60706da060400986230ef61c8417186330c3a228c071843d04960cc40738250887b18ec009828284a303cc3b740e38c0e0db40c080130c461dec3ae874b04a2141c28980e3038e1e7456e42518c0e0db40c080130c461dec128843d14cd09461b682e3114618f417f86070302004c311877b0e421de417086330be2141c232862081e7077c07982510bd60a842438b1488e7039c07d82e112ea0cc44bb443d947e1b54528436d9aba0db21adc5b70e8a0d343a5872f09260d6a1b6c0fd0c0e004c311877b0e5e11ec239834d0e0a0d6e35c8747053329145408a67087a29d2060c1df0181042614c85ee80b30164084428f8b6a01c2141c8a9114621bc44c83030a9d09d6064805c80b301641ad821e82d31f7444c81691145099e31985f10fba22a41b6886e81eb041c07a82b882130a0c0848059009a09d20e1c58b051e070c133464f8dbe2aac0e688fa8c4325dc4b98b0b12e9185e55784a915d9068e0d1897e8bdf0a744b845d98a9e290a071c57701c5174e2bc89d68a530a5c03843ef8c660fbc09985178af615e448240e3900213f438281c7069a038a1c6c55f0585065e0798196813f14a4402809f10110db62bd8a2e85b70b6c1c685168183163c4f381d901360db4060410b8bda042a0a1c4770285115e2ee845680b7118402d41838aea060a15fc3cb057d080e19f82028797140c1e542d18be20b422e3c40f1029170631b86668aaf11845bb44538c2e114a0f5c66503d50bc631882f08a9f129c5ab44958bfe125215ac6330569063e0c7885a89bb0a7c4cc41838aae060a13bc4ad09b9087e2e0854e81c7038c10f82768adf1194218456190060c2c481455f92360c2c410446589fa11922acc9a9060a200a261c56113f511e65418a5b066229aa232c40513fe130a218c9190616207a215c81d0616245a20bc923061620a21f0c39b0a5e159a1cdc9f7060a20721b1c5f1025e1bcc2b7435384660bb215ec2bd14b90c862b1879c863b203425289e482170a840858b390b690c0625388328587294429b8820849b0f84528423386c60d4c085856b09f104a6049865300f10116207810a802708cc02282ff000218741268013008a105c022855f02510936126876e825304a444c41a38602280a08fc0fd09722cba07bca01060a209a043c0fd05190116119842b008a021c1b0878d0ba6076c2b5831c808b011421540ab8156230425488b6808b000404385d3067601141b8811e810f15642af8320808b10ac022804b86c228e4176839b01ee103c2cd404580260b0c025830f096a069407d827b008a120432d88e90346021a161c0130586012a082c103086101161b28045020a2cfa1f4c4090996199a161c42b002600042f8823311d2196c38983e90ab2157c2e383e3023a188416143e98ba60cec1f4411f8856000411985d30676047c1f4c465063d0cee2ff8478823f004c2158233023e15642af865b11d21c4c19d85f10586171c08e42c391461c8c2e985ff000218741258405099e0d34247878d0ca2076c3cc82c307d1119606181db15ae11922e9c1e30f291566009800104f309e44584233800218741198559064508ce009823288f311e41bd85b48b8f18d431988d48adf1a645304553894a2a9a19dc0130d62154c19d865b0ab214422b4c3a70ce9154e19d85530ad2129c25788568ad32bac25588488657174c554832a8abb15743fd84ad0ff1157625784b11311105620a884b095a20ea20ac4af09622aba167c415059d1436036869489cb03a4549444788c211744cb443b93da12ac406433b867621342558aee8677129c257885883170764014c0c3063d004e0148013031610aa009c029002610ac186833b03ae07742b583e906a60c7219dc5fd000217bc038423f86c6012404941018ad610ec23d8b670201004e009842b031600a2009c0290856004c11f81dd03ae17fc000837109ca0b0e1bd8478847f17fc0148311000201c4150847916f60dec03f85b4831715040c54013800200a4009869b038b065c18682c280af29c422e8a6080270fec009871900ae000430e83230aba22a202bc683067600043ab8057000218742f883090646)) (q (ReplayFast.packedGroup 6 0x43404f40a587ea0482040c03b138601e41fa8013019e17c42bb8633025a051c040803b0149033e07080cf00f200ec2ac80e388da069407d812281c3187419180e3019e1d5c04086330076004c2bb80e1051626ec22e89bc81c31d5c03c803b002617c417f80e1137626f415f845d0b6d038e01d89c3007605bc0678757010201e431980130be2038c09681470149038e2ac806f834a03ec3ce81c700de2002070c25109c1033e040861d0d5201e400980cf07ea10ba067c5a70c3a0d3c34e83fb02122af2052c9b9145a26ea040c07900261a6c08184f90bda01f417f861d014a0c8a03cc03b0c3a053c03c8081019e05e42cc837105460a1a067c1290edd02060a7803b019e02040828198810301e401d80e106020202070c0cf00f2053c01d801301e6040c3ab85c701c610ec400810b09d9033e03c814f007618742cc871d09561ae44014079829e00ec34d8079025206640a7869b00f2033c01d81970026240c2bd85d51399033e18680ce80f300ec31980130be201e435084e1023a05f428385130076240c0e6888a810300ec4dd40798076270401d814f0d36055c009808113760c3423089c30c6615dc349828b038e172403c80e716d102062ac830d010203ec25d83a906e205b40cf80e082af1a6c082814f807605ac01d818b0332004c01d81a3029e145c2ea8ab8829f00ec0a7818b03461a6c319830d03be0cb403c834d01ce06cc4ec815713a506ce196834d0076004c31989b9137615e42ab41a3829e00ec34d81978ab2065c2704199938211844dd418b829e007c34d414f8076053c0b5c74d0e2d053e01d8013031600ec009869b02d6156430e8199029d029608186930366071c1a683f901a6194c052414f8c6617c40b7812d029e26e44e18903135210944df4199861a0fe42b28322831727044dc89c300b626ea0b5c03b002626e40b589c282df15dc2bc89d482d7270402d89bb1b3a26f43ab845f06b504a6081812882d3185c25684a715810416081810c81831d2c390808f8332173c0fe403b807618a203dc45d0a5d00ee047869b007603cc06080130c6601ec3d483f503150306047803b0d36006c06080cf83be033c07f80ef09160d6414740cf83be164406781050bd61e0a082c1df019e19ac2f58624818300ec1fa8013011e00ec34d80c101e6181c17180130c3a228c0b48105064505a623088a8820b15dc319862302d21dea079c4b715e9030606081df02dd030630e82511b3a181c17183230f3a22a445181c708c2200203dc3f70077023c060869b02d601ec01d81050e2618cc079808f01821a6c03d8177007711b40d280fb061e00ec13d416b87f603020afc5790a75041608286aa80f71a6c2a0807a81e717c409b82e3157205ac0af83ad045d01ee34d807b0346030431980130c3a17c435380f30d560474171817d0646228c51688a081e70fec0ea407b80f61a6c07d80f301821a6c1fd801303ab181c30e8ab905c609e4191879d1256071c4d741a3834603040478463069a3674082801306c207520ffc4b10946208a0eac2e1085e11243fb84b10365068e060808f1b3a04140ff41498c7e260a084c569066903060ea81090292030439d81a30dda05dc319846106c5052606081a30dda023c08481770e76116431985f105c204b40a4826702062bd417c86530b55099e39d87f712e623ec03b8979074e0f020c5c60703150306133869b0346023c00d81090c66181c00985f10dda0304171854115aa15dc27e81b30d2604740e38071052e064420d88a281831164009861d0206030417c834d03660c8a133c1a300f7187403d830883ff0b842d641a38212068c23081d585c622a20d1c08f1b3a0f2a084c6330c0e004c084873b03461bb40bb828a8347042439d808f0c66181c0098d9d03170b8c14141158516062c3c3410983aa1a6c06081090dda181c00985f10c4607fc3bd410983aa065c0478d9d0c66181c009861d0c461dec0848679022a062e2f881330a9e12b452141158af2126a084c6070026188c3bc81d5011e18cc2f88267021209dc203811509fe062c0d142778d1625e2133cd9d0cf10756319860700261a6c0ea869704ce2a0452284a905ba0a2a133c607002609dc376817704cd09de303827683ab181c00982a10dda099c150808f0d36004c07b86070c461dec40081c707c2119c0ea42a18d36181c28382778026188c3bd874b0641013e034804e84cf18cc2f8862305161dec1b6869e84a3069428e41d5861a17c4081852904a105be2c6830f00e217ac15182a1012a0d641b58026824312cc23b8103034a0c3c0b781d5007700ec09040e38206171c08583708123111c4c7845f1321023e3198607002618742f880e30122023c16d869b00960b8c458824b0612228c2ba84af08ba188c145877b03fe13ba047c08f04ce295c53380e308ba181c009862304ee1dea047c2e304ce023c0718607002618742f8836707960b0c27e85770c660e3415f840505fe1d7c29b881287970b8c4514367802618742f8830d11460afc161c77b0c46117412542bf8aee18cc15f840509860b0a16dc3fb01210afe27e86330e961dcc28982970fa909de37a882714ea2b2407b853314010936371824c84cf023c0488607002618742f884770966040c0568093080617b41a6807d061a1a5c2fb829d04ce0c8a047c0910026) (ReplayFast.packedGroup 6 0x16016800500760cac2fd80f50c36041c04c402d800a01bc01d870f005a163c188804e805b0cac30e8013000a1c3c15089550b7219f456e84910baa1dec256875d027a292a002c00500de06bc188858f00760cac1aa8365057602fc07c80f4800b00ec03781af05760d941aa83110b1e0d341958013005a001405f80c701f3168c3f8402d807601bc0d782bb00260cac07c834d005a031a15dc99f13ba17742438219816a2df20f2c61d12aa155c48441af84320cac0d7874f15ba187c22c832b0e6a00ec00980f50be200b40f241af86562b743a78735069a004c01681ae84330cac39a834d00761d3c56e83fb0da608644cf85eb0bd2060415f82cc8433004c2ea8115032e1dda08ac1150c4504f64fb89170432291a07cc3110b1e0aec027c0bf162a17742f585e9009e0ae4076813d0375013e03f80f9009d0aee24081a506ca237c4f082b907160e220e1c46705c105a62a4816880df10040374183915a0b944bf4169851617544d2414d881a119c20540a59136260a037c32b014a0a8403786ab002603d42a48182814b0cac037801307ca05a2037c06f06561aac01d80130be215243a780a5054204cc0c184590c3e06aa052c01b0bf627745bd8205029a070c05241ab8f361d540d542a1857615fc2ba8a48832f17c40cb877b0c4617143c2420593ba26620cbc721078105a607a8168829b186c08340a5927a2c52037c32b0d7600ec2f880a50d62081438982a108b201bc0cb812d025e05346b481810656004c0d542a180260cac05282050e261ac435d8182840b0294358803b0656004c4cf870f13ba0d34102852d01ea1aec311877b0e420a841e5828a85431d6435e84cf140a2082102c5eb1331029619580a501ea0294009832b00761aec1fd87130c3e12042f8874f059e0796096812f029a35a40d5c61d0cfa16e4102831503ca06ac172862e840b090c36281ef097e0f5c3a48a94814b0fec389832b0d76004c3a782a10149060e30e820482d31aac063414585ca23ea07ac95508ba2592063c61d12aa259433e8627099d02ae2f480f50f790016002816911fe02ac0c180c6820f17a42f1834a802b12e400a8107028906be2f885d5026a0a2c0a985c9035e19cc4ca43e387c60b942ae43df881a119c30d8450863b0f7c172831c87d3163c28743df87be24042c3898c87cb0d3438743e188f6102a1efc57f0b0223f21e5c5cd035e1e7a1e0c4f7026502fe1f380be875b0804365432b875a00ea167c32b09b60f8c167818308290ec646481cd127506860d0843486c70d8c45941639cba058c09343ad85de0d1659b83448753013439e43a18c9a01f21cdc39b0aaa2b6c03b895887372b4c03b895287331f9c45e807710f10d8e1b18aa0871b2b3459a83a716b90db607780ff004d09a614a826886d7293454e83a714f90d9e477855b16d90d8e142892686b70bcc5504359913a28dc2ad8a2a86a70d4c42984a3107d0d4e25884a5157502e605c859f11d50cd60ef84f0842f076c10b431d863a21dc2c388ba842f0ae410b43218aaa217a18ec5810afe21c2185c82d060a2822183c86509562d3a180cb0d06622cc2088cae315ce044457842f9833213ec54b42e186c20f7a13cc5cb04f10b7658d8af706622d1a119c23316b909e631a86370b9a1ed45068279142502962f8828b0c461054298877b0efa029216dc6230ef61c843a58801073e2c7c567877f15f107ee2f881350516054c2e4860303f50b5621886d50855081e1038da683770c9c16a418b8376062a169cad116422c2c57d42c3886211742af42bf9b4a0b4a150c6030c022a62143c4fb0a6907ee35a81fb14b1045608a877a8507176451e427b94160c1441741ff83fe249a13cc34f0cc22cf213bc4ad0db1099e0708a7c833f067c6b2425f9a7e107c66c419f8ace067c07b415f82be25642be894c84a300ec561413982721a22092c481024908ce5158239129908be66d82c91a0103ce57f80f3142d05b6318879082d705b40b5422b8afa160c52540e381c62b9c252884e814f11dc08180a6815b11f4056864b1b2d06a60d48509085610fc21841ff861620b20eac5850afa24920d9c56b06a5068e5b58b4909922c8a0cfc43f0735029e053807c833317cc34841978c6211320c5c6931b0e14ac1cf834f15f105e6311828b0ef61d2c284839908a905be1bd825f060e151a030c45700c105b63158b3b09822c920b5c62b1695057e2c0858516bd055e3848b5b10221304595414f9a6608546a340618c5a0184013414b8a020ebc321809c8253135c6ac4121896e0f32085c10b042a086c658410b995608ac691410982120b241628cec82130e8469440e1860a0fa2067c0cf01c103ce11c893881c712bc250885281c32c5c5a884cb0b75033e3e88b190b75029631e815f0aa620c204fca5708ba299a040c1ff1482129440e40798762148c32e406f8c0618041f2404b8c0a117c145403b8076271c03c83f500760294040809f0d36012c03780130be209e42a0856107de1da455c85970b7a240c142888a814b0fec03c409f8d3601bc1198078809701bc03c804b0d3502062ba85d280df01e434d808100de00ec04f80e304b501be01d807901021a6c04f825b007601e4040869b013e052c34d807900261d5c037409f893a18e431e80130be211dc0818093069a029418e849302fa)))) (q (q (q (ReplayFast.packedGroup 6 0x36a41fd86ab000a071c0b085f3010e0b0c02b86311b0e0af4053845d069e28fa053c81f123228f43d186f68147200420b8332810f00140e3850b03520cca03dc01b000218744b280c700f62552024c003000201246d484290302058400286b10c46071c19982d50ef501fe56e83328093000402d401b8006142c2fe801b08ee12cc024829f01ca040c0538b5509f2024c32385df161206840dd40498036142c001804900b2079c00240598966069407e83f30285012600d8003001a0c4a00dc0030002006c14f80590852039408181c702ee01f4329874f0dfe0584145880f1b0d006e30e80030002142c0f380050e8a24244b2834d0c0a117c38285b88007021c1fa800100061f3c186820903ae01fc11e80ef1b5202fc04381c70092039c14f85ff0902006c1fd852d0a16151416d80a300ad006e30c852306f605bc00d890e814718c42858545059e028c0c540bf810e000c186820903ae1f3c02481b2810f000c3e78103061a08240eb81c701ce000414c807f81de012414f85ff078e2c9c06f865f0037010c00840038036000c26980030d92006a001c07f07f6000a03fc61d003619f44b280011212117c2648521078a164c18a808700fe2552043c0010c0a188c3bc87290c3228741b780f080ff11ec094400380060fd4001848112ca006c000861d0a16031c03d8955096601fc043800480ff18640e8823f03d6168c10082d8800700044b286050c3a242422f86230ef61c8400d800300ba03e44aa819904ea19bc198405d88f636cc1b482010ae1000e00089650c0a1874484845f0c461dec3a5801b00b6000c03f80048037006c1fd81830c0613ec285801b017e11b413480010c3a03746ce805d12aa031c59e874b035503761fa8004817f006c1fd8965003602fc1fa801b00021874063807b12aa1d141ca8142817f006c1fa848112ca000430e80c7000a08ac03d81c712aa12cc11f8101036a19f431880bf069a060c12081490a72361a05fc57105d9006e00082cd0036367402d83f7003600041668d9d00b6142c02e847104d1006e166818907ee0b340c4826f0a16164400d847101ba09a40d380c9017e09b4121818704fd0626000850b00b6001423382688177001416580bb07d6119c1ef856d0312090c0218126859b000430e890912ca117c29686230ef235a42dc867d0d9e16840c1407f8b721ff4249401580fe0052160c76d05b10a6621481810c4620043bd872108f109ee2138a9314c509a60e88b2d0b460ef20ccc23b0122000430e89651212255430286230ef61c8454981990cfa1754264814905621d6c4c0423b89e60b941be419f862a1c92051c56709860f4413d40038c3a071c000829900b636a433486b1000615cc0c0850b033e0cca001c30d1b520a7c2ff84bd0caa1b2c11d8269014637b41db800280b71874063890900b6255214cc0f902061f3a07cc61d038e00044b2890901f216e213cc327075504560c0811483331ad42be8983105629b42728a5c831717cc0cc811d031613ec39182d280bb191402e424d94a6127c52a40cb823a17440cc409181960b9404841d1804a19ea04bc131012d012e10a8390802717cc2c281d11ae10016002804b148a004c002804b01ed004e002804b049a09e400985b10a0e0a0e54880010baa039404f42798af2012c0028a8a80270934009804b000a187407283228027001402585b1049a2a4431886010076004c545857904f20a2c17f820884f32ccc56a424d800a012c0cbc97d05ca22aa025c04b05fe00ec104819683cb117c26486e480f7181403d41978a92012e01d819701ca1aac0cb803b0096039417780e70002079411bca3f149e0f4451e41e5832e00ec02580e504120c34000800505f62ccc6d2844f06fe1d3c37c86b70505065e4da804b849a1bb4126803b0002012c10482ef01ca0c3447881e50302160c0cb85d507620cca0f2c2ef01ce082418680e50b06000400285f105f62c9c12381ef048a369413c8133023a1d54391844f059a0dbc1bf8403086e0aac127893480970a6412685830076000430e863103ca08dc351804b12c908de4bd804b12ed07962f885830c6204cc3aa803b0002175422c81e5081a02ec165836f097e08dc18a824303de10dc219818283cb18c41268583007600044aa834f03c90936040803b049a0b0407282988583093401d858300020a645998a6100ae065a14cc61d0cf9093601d829901ca1aac01d8299166618c42c185f1023a1c8c0be800105de039c104830d049a0b041558919134e296a160c8af145a228a155c34f03f90a6604082c10966180431885830076000430e85f10baa04cc08e812f08b21da40be85b90d260a6433682ab07f6260a160c03b0b061aac00086310be204740be861d12aa28b42dc4285850a118a15fc4fb02fa0614331839e832f0d3c0cb41cb881204f20aacd1d1a0e3254669815503950aee14f833a854f103c1ab42a585820cda0f8c60b03e102de1bf80b68543110c484428586f202ea0d7c501070504f618285c081f315dc1da40c7936a2932037c2a5054d013e14286f6800b00141f4802d800a29e401d8005065618742dc86330f160c74016861900261e34027834d15ba0792027c78b034a0e1a016c0050f1a00143c5871306561aec009834d0d56255428680f5032d0016002806f005a02ac04c402d86c2) (ReplayFast.packedGroup 6 0xcfc1fd80e10a16059c071875303fe17cc1b1829301a204b40e6800f1a2a0fd402e405b802a0fec047401b84460d8c1498058802b004c00a87cf061a08240ee81d70036037c11e82fb078e0e046d282fc8037004c00a87cf01ce1edc0018da902062a14537882d14be2824198871f041e29f200ac0150026142c00d82fb164e1c2c003c2471b4a1cc4003844e8037142c00d805b00ea1edc00180131b520a7c06584d702ae038401f8231045a033465940758f6e000c0098da903fe17cc28580e50ea601d4493876302ce22cc09b8a09045a089c0b2405b8036000c3db88b30aa22a5a00dc05b038e1edc00180131b5207fc00d87630d2601d63db80031539006e0e38da9053e142c081807d0ca6006c030c3a90195006e378875303fe006a02dc7b7002636a400180e50ec607fc4598927039a1a4c54e401b924e161417c401580261edc001850b002a055400d830d047a08242098075078d006e17d8b27053e17fc1b182930e16191c6d287ed00b208043f7806106da2e1459b4015802a1edc00d4015802636a43db80130006016c3e7830d01ce08240e38103154215f437081570ea61d8c2f9830b14121a4c097811d0e5a1c8c43080150602043404b8120811f1edc001808e80b316bc02c408f954a2a84459804b152d016e009829f0a16016c04780a9056e03a638586ca8153142c02d808f00260a7c05480cb007e277a065c0670d9502a60098419011f142c02d81c70526000c3db836302be07fc63482f9025204f4183405b8526000c3db83630a16057c0ff8013053e17cc10482ef0ca2191c329875301ce023c0548ded1b4a371408180ef166e1d8c1d68495025e047401382030692055c3968723079a351400a8301153a0e9c02d40a98c320fc4009408f80260bbc00187b7011e37b46e281030526142c1b18da50776068c0ff876301520c541f3824f12b6255c3e680ca811f1edc001801305de0a4c1b18a09011e0914054c7011165023e6a18d3b05ea33ec1a080a90b6601660db8d4e802b213c0888a168027000c3db898500261edc00183fb15420bcc3db8003002600541fd8aa10afa19f4318805901d2297c1fa80c7095a0d3c0478483055e0ac454b819b09a61d444ae8153080a0aaa074c3fb1542069435c8d9d023e031c4ae812b14fa16e4265821280b31edc001801307f6142c082400d801a016200ac01307f61edc00a801b80060d6a00ac01300061edc41686590cfa005452f80fd095e03a431887b7000615f40ac801a802b000c3db867d0026005407ec3fb1541005600984b30902000c3db882d0cb218c42be83f5018e12c400a801b1016362200ac7b700060562009c7b70026000c4c240138f6e0524001816d00061edc343867d0c6224240b0814912ba004c07e8aa10286154454b801514be101422d8277028900561888825002a17b41d6856a81fb05242ad814280271edc33e895d0c16000c343863102c205242f98873124e16140a1822d14120a6c2dc84fd11e608e436e801302fa064412a80fd041505860a487b7000605840b6c1430aa21b2454b41618f6e19f43188003105a17cc4ae85b90aee099c50441558d92088a0a4c7b7000626143db890900061a1c2dc88b3039e206c349414587ee031a070c7530be61f9c44e88f711a223bc46b857701c1050e3db8003116504f609e84ab10ce012c42f413d96a6012c5a4412991b612ac3f34121944e04f4598410d947604f45a2410583ce21cc14983631a31023e2c1808e8203116c46440f9853e0b02047c34f011d03ce38a897e809715f42ad86090b3a0afc3b585bd0442012a078c6090c16233a004cb270012193438540eb853e11d408183a081bb131446940d1928a1d4c3fa895b122a038449f40cb8ea617cc285816702661e6c1ed8b6f12920ad2060c0f3160a2c0c2118afe817f0e746cd408f8be6361c08e82b302fa1c8c047407f81a21b3a03dc60f0b3a13240b6405d84b203cc1a78ad911e6284202dcab7158a20fc5088abb0982072a024c2890241006e2f980ca8007006c001850b00920bec593870b064e1354001804900360bec18a8da900ba01ec02d85850fd6247c494890d0792247202dcda90d6a2c9c285870b048a187417d8247064e0bfc000805b00fe0bbc29e8ba9049d01fe2ea8333039a24a203dc07b0b0a21ba03dc05d1b5213cc1978b2705f6000402d82ef1bda091c1228dc5049e21ba02dc50b038e01ec033404980b60fd4001801b00ba255430e8909094e118400080490176161403f40bb828a21ba043c6d70499016e285800300360174000861d02c2079c063805b12aa001423681a5095a0d3c091867d01ce180406083fb09a606aa03dc33308b22cb202ec26f1b3a000414280ba8037006c02e808707ea01ea051c8a308ba229203dc4291b520a7c00180010302188c3bd87790e4235a405186390b0a246448f891b12520cc4264807b01ce13ac069819304d5028e00086230ef6000c05f86b5014617cc0e6890d03621faa05fc32f09e60a2c2ea8637113d021e02e810500350176000800300ba03d430e89650c0a012440085b880f703ac18a824280bb006c1fb800300f61aec00d80010c3a142c0ea81e712ca181423d810d06ba0a9c02e82631cba045c0aa845f07ea242202ec05d003501ee35c801a8093142c327401b8006000400d804900f6)) (q (ReplayFast.packedGroup 6 0x543e780e70206004c4138a9114ce01bc52b4015801a016c02e8037038e000c490829304461ed40198019090200540a7809f151d005646688e3118611743da82230fca239447188c311c203c425780148033000c3da8033006e00640338043009a1204131403385a214241118511006610a40c08711051500de00189210526088c1778b3701ce00dc03a870107ce093c1fa808a80eb23343f288e511c6230c037c4af07a1006e104864705de0a4c111829f0bfe000c22c83f105b214fc13c831507ce2ea4127801b129e251c114894a806f0bbc07380030a12144401b87110505017600680e5020611ec10385df01f1016e30a8343001a111400180eb0a222a445448a8114ce2a3452b800f88b6003a024c85d14562cd41c68233026233e201bcb4716b22d8416e8b1b16be0e9438f4033968e2d645b08b1b16be057c03d40158b0205e2006c003001a00542228033090200dc0d280490b1e1864247850f0a0209f41c48376809300542228003006600dc00680770902076424380ed051900de00a8481001a000c222803300b600dc024405b8b1e1864247850f00de09f474a812680930054222800d000600cc02d804900ed016e1fd80148093005422280490112016c063867d069a000c0198361010615fc04984ad080a176c318854903f2047439189f303f9016e00a8445000600cc006835f00ed00ce0cb8a8e802b003400a80330d9200de0ec858f006e026c04e81e100b900de02d84868067003400a858f0066023c28087b71212012404e834d006e196c0498091018e01d404384cf09821c7c39682110b71023e00680150b1e00cc0ec8077069a1edc484803706ca0d5424380930122009c07689e900ea0a84095851880ef163c1ff403786c202ac04e4033806e1b2401b80150066003433881d9133100de00a8033068e2424006858f00920f543388091012606bc268899f006e186413e82d7011e19f201bc01500660d1c1ea8091012601dc024800d0b1e06bc268834d099e1c7c6b481d9121219f426480bf062a00da024c96514dd00ce006801503b2003400a858f0bf6012430c85010f6e184c287848f0d920ddc13e8091072600ca049c95514bd01d64d68a7c8093003400a858f009201bc4cc40498f6e012403a8091921202440578a6e80eb1edc0248074811f0c540f840758cfa0e7403b8089010616e42ba8075000205a203ac0770bb62424537865900e9012600a800d0b1e01241b089e707c102260c18a96810702945504081816a05fa02ec5fb0bd2178c281805c80ef08ec3b140278432009a02ec61b0b4614fa02dc0b5005901262f485f90ad500560018197002900b630d8b7c801b000c006802d00ba065a016c04907f600344b286050006065c00080490902023c4da802d0e8e06944aa80f5095a101421080e7024500b6006808f009202ec05285810c3a19f435d8965000200b407a83e30ba900b635d8003032e00b424085f109660bdc1b08eb1010226b41a8819f0d1d003603b805b0092003422087530e1a249c1fd846d0d0a06946ce8aa1024e29f409185db14be160401e84070942039c076813502a607f41a6867e801b01dc024844507f61c34493867d14de2a842c0808f001a176c52f8405018e12b453e84cb06d6139a03bc04907f6022430c804900b6111433e8631105a249c14983630106023c0638077070e0a040e38bb70ded020e0248445124e2a842c08363052619f4318882d0d76064c041808f87ea0122044c049088a0fec33e8631105a249c35d829306c62a842c083f5018e0a0403b84b1176e04cc3b481b70b7d020e04480c700ee12c45db81350dee05440ad82b3130901e64ac88650dee2b6a02dc04900060e8c547404980061edc02d8001032e02ec02e89650c0a01241ea83f70106031c2c38add0229012602d87b70006065c02e8909014a01244aa84a700f1012602d87b71212000c0cb805d12ca117c00086050c461df42f880490e8e031c35d8543135901e605d80a50b0224244b2845f000219f456e85d480bb11c404786850059016e3db800300b62a3c238868500ba19c43c5820480bb1edc02d8003151e01742ed8927011e031c2c380790e1a0d8c5508753025a1a042df86c9036d023e1af865b0b1a17ec30d8471020e1a1404a405b8f6e000c484870d124e2a3c03c805b0ce20f542ed8a5f07ee031c2c38083130a04d40a9858912ba116c26782ad0f660d34307814b152d020e318867c80f3242437884a70f1d016e3db807914be176c4938aa10b0224244c2870d12ba29f422d84c100b501e63db892705260d8c0018a8f06c21d1c024882d018e0a0403b8bb71772020c37b404988f61d1c1b0858d02ba12dc11f83c3009101d603d8aa080bb070c233868480170234005405b8c6a092200ac7b70027000c547400f899213a41ba86568007004c285801500062ccc22983c68007004c00a805b00060c34104829f09021b2c02183fc8007016c00a80130f6e000c03a83fb0a1636a40ff829f06c603a428581670ea6071c6d485f30ca60adc1fa8079038204bc0968141028e003c060805d06ce0d6429288f31265017628581670be604b40078d870d2601744ab40798ea617cc23b8353012604b41a681471b0e0efc1b340758f6e004c6d48003002a016c14f85ff04120bbc0728b370c8e03bc1d68079004e) (ReplayFast.packedGroup 6 0x15432685e100fa147c014400f80620004008896d0e2a12144b4825312de25ac0258967054a11bc1d1808712c2258c007897a808b0c34149401388fa004c08185df0bc2149a018c031008a138c16f8001139a000441b8715090a27142378253046a2724025855513863564152851e808b0aa41d1802e807b00044df803d05be25e453f82e314fa1c542428a7707a629d4025825314f500f61718a7d0fa6071c16f897914fe0b8c53e85e10bba0dc4411804514ea0cd448e8631090a0a941298a9f14a629ec01e8a40808b0b8c53e861114ee29fc02585a514f5010e22d8796807f033c2aa816a807b17d4027401b83e60abc318801b008900ee2ca84ff0a6a06143b5848880730004125403180021dd200cc303003100260048cb9043634b2017c8a9000213344e0401388fa004a016c001139500a60148325004204244454029864a0084014810b005e00b408480c904a600ec4e5402f87da00a61928021005234a410e8d508053045c014802f1a0d00a601480fb064a008408489a9043a089c685825d1a3e0bd406d8cf6805f0c940108109007a00a407d8803007200bc05881951382334c1fa8084805f0c9401081091352273418d8319020626ec07d825b0f5e1eac07382a919ea00bc1ec803080730e3c6a94031864a0084084825b139a0aa4018803b05cd00c6377817b011a1b0c0898031033900a60108028805f014c0b983d10dde0b9a016cd0304363282014c14f045a087469140218042035c05940219b7600a4246876f064a095c3ba879d00720c240168cb7005e030c00b8021004a06fc147830d04ca3ab46cc804900d500be0178d3d035a35044a8813900a100b63b78029091a0c9412b802d12a2030c00b8025051e0c34437402d8186031400b802505220c341474029805a1dbc0148dbb0186005c012828f061a033201cc2511a3500b601c8029805200b201cc0b30c2200e40238d97052619243268af2805b00b401f82270442351a01fc0431a2e08b468e402d996208b465d4029844a08c46dd8d1c803313fc2d0857b04720a7400c4023800200a200ec01d08de008c04c809b0bd61944038800c80470074237836506aa008c328828f0019008e1cb838b003a13d406a401d803a0d54011859b08de003200ec023007e11bc15c801d071e00342cd83dd0ee1008e016838b00460084237844f001a087c1b6818d0b5100b6238802d09a20e3c27a402d88de010c18f802d004600840a68471001a00ec0db85af152e008c010832d06da0a4c1b180591a920c94561825f16061554463404984e204fa022c5f30afa04ba019c001064500c6264868d0d9d009e26381d2803b0ae451a401b8b3a18346b4813b02ea0b1414340138206004c0564019862e07da00ac87b0529004e2f685df000601f2008c0010d350036000876e801308741188ca8800f000401d400581420a52001c64d1b2d0006006829f0002186c00180050bca178c39c82fb164e08046d2836d07020bf2002c001001a0a7c2ff80030fde0bec593820106da004406940038002003400184dd078e141459440038002003400184dd078e0bec5938025041208f400340038002186c00680031b5213741e38b27004a06f4177823d0526002400d82231242058c1274001801a004c000800500321bf400a86b3067a091c130801c802b004c30c8005001a0a7c2ff80010f161bf40ed83af0766080c5be82d70023010c4ef4005801a004c00086c11b520014073810307f60052002c00d00260a7c06986cb0086277c20c4001801a001400c82930026186401386410c8e018c1048171008600c41b180010021009e013800500261864006829f0bfe01141b6827300661262022c29f075900ce30c8501053e17fc10083af11ce011405b8338804f003414f807d0ca2001406980130c32123c13e89df05ad0016006803301de004c07f85230c32001411e802706f601b42a54027801a36a4019810301ce009c00a8005061a082402183fd1b52040c07384810029001600680330206039c6d48013053e009c00a86cb001a004c07f8da900060804385806706da191c06d82eb048a0fd400280488067003414f80130d9600346d48027009a00cc14f80d300860492019c0030f9e1ed407b8511151e000408787110065013600687cf053e034c009807d0ca60182013c715002700346d4800d0026009c02681e300ee004c006804d004e00640e3805b00ea0174355852d000217c4073806f00ae18c40518237057a029c22e891b009e2082037c6ab00de188c3bd872104f501d60068013009a078c013807500ef03bc10b4075801a004c00c804d00b61d940e387b705260d8c2d781b70ea601646368ccf00f20e641cd832080df1aac21887590baa298202dc027001a004c073801900ba01bc000852d07ea0604311877b0e42016a037c013004e003402681e30f6e006407783f5042e0a4c1b185af036e135c0ab8d4c80bb009c081800c80b705dc3a786b503f609ec52d857b12310136013800d068a004a01bc5f50dee20b2013c00d00260a7c03e865101a6076c04080270bba16a404e4027801a004c14f807d0ca2034c0f181db004e0d543b0403388520a2a00cc30d03be082200ac0030a222a3c0008a9114ce0f4452b40138026016c1fd8003151e00044138a811522299c25581e48027003402d80030446))) (q (q (ReplayFast.packedGroup 5 0x1a00bc8b500120dcc00a400b800a223c4488897002e2234377800b06e5008e0038025000a004c0438011005a008a019c485021100b6003802d000a004c0088025006208bc0038025000a004c01882c90022069c26c844b0872234c2d28715116216cc534859d1a5d00c6447889108b62232016c00706e217842eb8007004a001400980870022008e011802d1121008e0128011000a0b2400684d7004634aa016c88f070a225a013ccef00460032008c001002100961d180068047008c06e88ca8047130426588dc80430a94003401f81ae001a00cc34d0031007600080208033116c00c4017800a005a00cc4a700fd001e00280071165005e00382e8802b00144524011800a095a006c005114d00264518005801a00240028001001f36ec47580c2801b000400280090bfe191c00685ed0bc211a2006c001000a030c0048001000a003c17181b501a60034561800500021c54059400d800a06d400a8009061a00041928011001a003c17180b30e2a0d8c05e401580120c34187864d000200141928011091a003c171811b1cba005c03982c7085a005200bcd7d124d00560088001000a123469c82211a1d00460048005001a00046dd80c3002e0094022828e8013003c01889870c1a00344c182e3130a00140f7871512fe155401d8980800b0004192800f000a0b1410a821d001a00240328d42800b004402f83cf001a000400283290022003c1188026802300440078001064a009a008c011002a003c171822d044e003401889851542156c2aa8aa500662a5c318801f00d2150432d82bb14be249c5268371006d00560068031002a08b41d1846f001a003c00084850e2a01546be85e10c9a01f408b8029003200141dc832509be00fc2254019801a003c6708cff058e34840c780411a490046007801100120b1c64f4015930615540794011879e00340008014801b0fec008800f05c6169454785f3001a2a9430686310bfe0004542801914be007418780fb0f3a0dc40e481c7052e0a8c5618023152e02e40fa84fb0aa2335c0168a6f08e234a420f841d041900b620284c905e1008e2f085e70bda00040dc837f06f600e44f781ec803b169400782e3105a28242d2800f05c62a1455280350079006600782e3154a170c504803d006a20b2006c5a50019004600782e3006200442d289848023071400785a505c6249c55285890022143c54b8a9d00322822008c00f0b4a0b8c00080110046167c1928ac3003a0022011c1db004500462d28039001e0b8c4938aa50c620fec54283d50a2a297c04383710bea010c41686770fb5003e00780070059003e0008485001e004c1d1846f1afa) (ReplayFast.packedGroup 3 0x1e24b80068027094c003401181b2001a007c485000d002e02a800680070004003846f064a001c00580110016116400380b3001e18440014011890a0072005c0070022002c01880070046064c00280130022009400b4023800e00440058027004601f42f0802d00631214676402d8bae001a014c0051169009e003802d0016004466d80050026009407d8119034e00a426c803119de009c08088d2804f001c26485a50e2a22c42d9802714d100b600280251151009e2ce846a8047009400280110016336c18781a709b2009a005c023000e00140098011004a0aa40c9800b005a005e22c812301ce005c454402d8066)) (q (ReplayFast.packedGroup 2 0x1e0400b8021003a021c5c381e8800300040098003003e008c0028029116216740048017002200bc005849f0019002e011854d000a006a004c003000e005401480210b1e002c00880090bba00bc00c809c80470014456401d8006001c00a80210022002422d802e803721fc002888b003622b200bc0051155) (ReplayFast.packedGroup 1 0x1e0044009801f0002001c0148003000a00544378023005e00ac45885810992))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29256 : (runProg 6 (evenMask 217) (s29256,get4 s29256 0) p29256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h75 h76 h84 h87 h93 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s29256 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4946,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,(R (R (R Z5515 u32 32) u93 93) u96 96),Z958,Z958⟩,⟨(R u104 Z2080 104),Z6248,(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R u57 Z3019 57)⟩,⟨⟨Z293,(R Z5078 u84 84),Z293,Z293⟩,⟨(R u7 Z1149 7),(R (R Z5632 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6620,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3335⟩,⟨⟨(R u76 Z481 76),Z5205,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u62 Z1507 62),(R (R Z5785 u117 117) u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u121 Z2535 121),Z7414,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3609⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5348 u32 32) u96 96) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1805,Z5910,Z1805,Z1805⟩,(R u62 Z2787 62),Z3862⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4982 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z981 28),(R (R Z5561 u93 93) u109 109),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2157,Z6328,Z2157,Z2157⟩,(R u28 Z3091 28)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5116 u32 32) u84 84) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1270 121),(R (R Z5650 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u62 Z2354 62),Z6789,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3386⟩,⟨⟨(R u76 (R Z594 u75 75) 76),(R (R Z5241 u32 32) u96 96),(R u76 (R Z594 u75 75) 76),(R u76 (R Z594 u75 75) 76)⟩,⟨(R Z1578 u32 32),Z5808,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R Z2610 u116 116),Z7579,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3708⟩,⟨⟨(R u76 Z791 76),Z5409,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1874,Z6016,Z1874,Z1874⟩,Z2836,(R (R (R Z4138 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5011 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1047,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1047,Z1047⟩,⟨Z2206,Z6420,Z2206,Z2206⟩,(R u126 Z3195 126)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5150 u84 84),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1340 u92 92),(R Z5734 u117 117),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2402,(R Z6905 u75 75),Z2402,Z2402⟩,Z3470⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R Z5284 u127 127),(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨(R u65 Z1695 65),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2660 u116 116),Z7701,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3759⟩,⟨⟨(R u65 Z853 65),(R (R Z5436 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1948 u40 40),Z6080,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R u104 Z2914 104),(R (R Z4450 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z5052 u117 117),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1108,(R (R (R Z5616 u32 32) u96 96) u127 127),Z1108,Z1108⟩,⟨Z2254,Z6504,Z2254,Z2254⟩,(R Z3233 u64 64)⟩,⟨⟨(R u65 Z430 65),(R Z5180 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1398 28),Z5758,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z7216 u75 75),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3534⟩,⟨⟨Z683,Z5317,Z683,Z683⟩,⟨(R u100 Z1752 100),(R Z5862 u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2722,Z3806⟩,⟨⟨Z909,(R Z5480 u127 127),Z909,Z909⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z6172 u75 75),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R u121 Z2957 121),(R Z4911 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4958 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z968 u84 84) u87 87),(R (R (R Z5519 u32 32) u93 93) u96 96),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨(R u57 Z2095 57),Z6268,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3029 57)⟩,⟨⟨(R Z297 u69 69),(R (R Z5088 u84 84) u93 93),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1205,(R (R Z5638 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2299,(R Z6648 u116 116),Z2299,Z2299⟩,Z3352⟩,⟨⟨Z485,Z5217,Z485,Z485⟩,⟨(R u62 Z1519 62),(R (R Z5792 u109 109) u117 117),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u121 Z2548 121),Z7490,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3632⟩,⟨⟨(R u71 Z740 71),Z5363,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1846 100),Z5956,(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u126 Z2809 126),Z3873⟩⟩,⟨⟨⟨Z35,(R (R (R Z4987 u32 32) u96 96) u117 117),Z35,Z35⟩,⟨Z986,(R Z5572 u93 93),Z986,Z986⟩,⟨Z2171,Z6352,Z2171,Z2171⟩,(R Z3120 u92 92)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5120 u32 32) u84 84) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1288,Z5710,Z1288,Z1288⟩,⟨(R u62 Z2362 62),Z6809,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3422⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R (R Z5246 u32 32) u96 96) u127 127),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R (R (R Z1604 u87 87) u96 96) u127 127),(R Z5815 u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127),(R (R (R Z1604 u87 87) u96 96) u127 127)⟩,⟨Z2619,Z7601,Z2619,Z2619⟩,Z3716⟩,⟨⟨Z811,(R (R (R Z5418 u32 32) u93 93) u96 96),Z811,Z811⟩,⟨Z1885,Z6032,Z1885,Z1885⟩,Z2850,(R Z4313 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5016,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z5604 u32 32) u96 96) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2212,(R Z6444 u116 116),Z2212,Z2212⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z368 71),(R (R Z5156 u84 84) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u28 Z1349 28),(R Z5739 u117 117),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2407,(R Z6980 u116 116),Z2407,Z2407⟩,Z3491⟩,⟨⟨Z653,(R Z5299 u117 117),Z653,Z653⟩,⟨(R u65 Z1703 65),Z5845,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2664 u116 116),Z7729,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3775⟩,⟨⟨Z868,(R (R Z5440 u32 32) u96 96),Z868,Z868⟩,⟨(R u104 Z1963 104),(R Z6104 u75 75),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R u57 Z2940 57),(R (R Z4462 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z5057 u84 84),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1126,(R (R Z5620 u32 32) u96 96),Z1126,Z1126⟩,⟨(R u100 Z2273 100),(R Z6527 u116 116),(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨Z459,(R Z5184 u84 84),Z459,Z459⟩,⟨(R u28 (R Z1418 u12 12) 28),Z5768,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R (R Z2475 u40 40) u64 64),(R Z7226 u75 75),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3566⟩,⟨⟨Z701,Z5322,Z701,Z701⟩,⟨Z1756,Z5866,Z1756,Z1756⟩,Z2735,Z3827⟩,⟨⟨(R Z913 u84 84),(R (R Z5484 u109 109) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2019 71),(R Z6188 u75 75),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2961 121),Z4921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4962 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,(R Z5540 u93 93),Z973,Z973⟩,⟨(R u121 Z2119 121),(R Z6288 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z305 7),(R Z5095 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z5642 u32 32) u96 96) u127 127),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨Z2310,(R Z6668 u116 116),Z2310,Z2310⟩,Z3372⟩,⟨⟨(R Z515 u12 12),(R Z5230 u93 93),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 Z1546 126),Z5796,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2579,(R Z7510 u116 116),Z2579,Z2579⟩,Z3647⟩,⟨⟨(R Z754 u75 75),Z5375,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u100 Z1853 100),Z5972,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u126 Z2818 126),Z3877⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5002,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z990 28),(R (R Z5580 u93 93) u127 127),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2187,Z6376,Z2187,Z2187⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5124 u32 32) u84 84) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u28 Z1300 28),Z5714,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u62 Z2368 62),Z6835,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3428⟩,⟨⟨Z609,Z5265,Z609,Z609⟩,⟨(R u1 Z1666 1),(R Z5821 u109 109),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,Z7615,Z2632,Z2632⟩,Z3737⟩,⟨⟨(R u1 Z828 1),(R Z5425 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1895,Z6048,Z1895,Z1895⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z4371 u32 32) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5020 u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R Z5608 u32 32) u96 96),Z1079,Z1079⟩,⟨(R Z2238 u75 75),Z6464,(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R u126 Z3208 126)⟩,⟨⟨(R u1 Z389 1),(R Z5163 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1378,Z5744,Z1378,Z1378⟩,⟨Z2427,Z7005,Z2427,Z2427⟩,Z3505⟩,⟨⟨Z661,Z5304,Z661,Z661⟩,⟨(R Z1735 u36 36),(R Z5851 u127 127),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2670,(R Z7792 u116 116),Z2670,Z2670⟩,Z3782⟩,⟨⟨Z882,(R Z5456 u109 109),Z882,Z882⟩,⟨(R u7 Z1990 7),Z6120,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2946 57),(R Z4630 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5062 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6572,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3321⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1458,Z5772,Z1458,Z1458⟩,⟨Z2487,(R (R Z7263 u75 75) u116 116),Z2487,Z2487⟩,Z3583⟩,⟨⟨Z705,(R (R (R Z5327 u32 32) u93 93) u96 96),Z705,Z705⟩,⟨(R Z1787 u36 36),(R Z5872 u127 127),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2744,Z3833⟩,⟨⟨Z919,(R Z5495 u117 117),Z919,Z919⟩,⟨(R u104 (R u100 Z2061 100) 104),(R Z6212 u75 75),(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,(R u62 (R u57 Z2966 57) 62),Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4974 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z977,(R (R Z5551 u93 93) u109 109),Z977,Z977⟩,⟨Z2136,Z6304,Z2136,Z2136⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z315 7),(R (R (R (R Z5102 u32 32) u84 84) u93 93) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1239 57),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2319,(R Z6704 u116 116),Z2319,Z2319⟩,Z3378⟩,⟨⟨(R u76 Z585 76),(R (R Z5237 u32 32) u96 96),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1568,Z5800,Z1568,Z1568⟩,⟨Z2585,(R Z7520 u116 116),Z2585,Z2585⟩,Z3665⟩,⟨⟨(R Z780 u12 12),(R Z5386 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5988,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,Z2828,Z3881⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5007,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,(R (R Z5585 u93 93) u127 127),Z1032,Z1032⟩,⟨Z2196,Z6400,Z2196,Z2196⟩,(R u62 Z3191 62)⟩,⟨⟨(R u7 Z342 7),(R Z5141 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1336 u92 92),(R Z5725 u109 109),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R u126 Z2393 126),(R Z6854 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3446⟩,⟨⟨Z623,Z5275,Z623,Z623⟩,⟨(R u1 Z1678 1),(R Z5829 u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2652,Z7634,Z2652,Z2652⟩,Z3753⟩,⟨⟨(R u65 Z845 65),(R (R Z5432 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6059,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,Z2885,(R (R Z4430 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5039,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1098,(R (R Z5612 u32 32) u96 96),Z1098,Z1098⟩,⟨Z2242,Z6484,Z2242,Z2242⟩,Z3229⟩,⟨⟨(R u1 Z405 1),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1391 u75 75) u92 92),(R Z5748 u117 117),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R Z2449 u109 109),Z7119,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3522⟩,⟨⟨Z677,Z5310,Z677,Z677⟩,⟨Z1744,Z5855,Z1744,Z1744⟩,⟨Z2677,(R Z7849 u116 116),Z2677,Z2677⟩,Z3789⟩,⟨⟨Z897,Z5466,Z897,Z897⟩,⟨(R u7 Z1996 7),Z6144,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2953 121),(R Z4904 u84 84)⟩⟩,⟨⟨⟨Z268,(R Z5071 u84 84),Z268,Z268⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2282 100),Z6592,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3325⟩,⟨⟨(R u76 Z477 76),Z5193,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1469,(R Z5779 u117 117),Z1469,Z1469⟩,⟨Z2507,Z7337,Z2507,Z2507⟩,Z3594⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5344 u32 32) u96 96) u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1793 100),Z5894,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u62 Z2780 62),Z3858⟩,⟨⟨Z940,(R (R (R Z5511 u32 32) u93 93) u96 96),Z940,Z940⟩,⟨(R u104 Z2072 104),(R Z6232 u75 75),(R u104 Z2072 104),(R u104 Z2072 104)⟩,(R u126 (R u121 Z2992 121) 126),Z4941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4953 u32 32) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z964 u84 84) u87 87),(R (R (R Z5516 u32 32) u93 93) u96 96),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2083,Z6252,Z2083,Z2083⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z294 u69 69),(R Z5081 u84 84),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1182,(R (R (R Z5634 u32 32) u96 96) u117 117),Z1182,Z1182⟩,⟨(R u76 Z2287 76),Z6628,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3337⟩,⟨⟨(R u76 Z482 76),(R (R Z5209 u32 32) u96 96),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u62 Z1509 62),Z5786,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u121 Z2541 121),Z7419,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3610⟩,⟨⟨(R u7 Z725 7),(R (R Z5349 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1808,Z5918,Z1808,Z1808⟩,(R u62 Z2789 62),Z3863⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4983 u32 32) u96 96) u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z982,(R (R (R Z5562 u93 93) u109 109) u117 117),Z982,Z982⟩,⟨Z2159,Z6340,Z2159,Z2159⟩,(R Z3092 u64 64)⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5117 u32 32) u84 84) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1271 121),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u62 Z2356 62),Z6793,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3388⟩,⟨⟨(R (R u76 (R Z595 u75 75) 76) u92 92),(R (R (R Z5243 u32 32) u96 96) u117 117),(R (R u76 (R Z595 u75 75) 76) u92 92),(R (R u76 (R Z595 u75 75) 76) u92 92)⟩,⟨Z1579,Z5809,Z1579,Z1579⟩,⟨Z2611,Z7584,Z2611,Z2611⟩,Z3710⟩,⟨⟨(R u76 Z795 76),(R Z5411 u127 127),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1876,Z6020,Z1876,Z1876⟩,Z2837,(R Z4197 u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5013 u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1049,(R (R Z5601 u32 32) u96 96),Z1049,Z1049⟩,⟨Z2207,Z6424,Z2207,Z2207⟩,(R u126 Z3197 126)⟩,⟨⟨(R u71 Z365 71),(R Z5151 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1341,Z5735,Z1341,Z1341⟩,⟨Z2403,(R Z6906 u75 75),Z2403,Z2403⟩,Z3471⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R (R Z5288 u109 109) u117 117),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R u65 Z1698 65),(R (R Z5836 u109 109) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2661 u116 116),(R Z7703 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3760⟩,⟨⟨(R u65 Z854 65),(R (R Z5437 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1951 104),Z6092,(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R Z2926 u116 116),(R (R (R Z4453 u32 32) u96 96) u117 117)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z5053 u117 117) u127 127),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1114,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1114,Z1114⟩,⟨Z2269,Z6508,Z2269,Z2269⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z431 65),(R Z5181 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1403 28),Z5759,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2454,(R Z7223 u75 75),Z2454,Z2454⟩,Z3545⟩,⟨⟨Z689,Z5318,Z689,Z689⟩,⟨(R u100 Z1753 100),(R Z5863 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2725,Z3823⟩,⟨⟨Z910,(R Z5481 u109 109),Z910,Z910⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6176 u75 75),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,(R u121 Z2958 121),(R Z4914 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4959,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z969 u87 87),(R (R (R (R Z5520 u32 32) u93 93) u96 96) u127 127),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u57 Z2099 57),Z6272,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z3030 57)⟩,⟨⟨(R Z298 u69 69),(R (R (R Z5089 u32 32) u84 84) u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1206 u32 32),(R (R (R Z5639 u32 32) u96 96) u117 117),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2304,Z6652,Z2304,Z2304⟩,Z3353⟩,⟨⟨Z486,(R Z5218 u117 117),Z486,Z486⟩,⟨(R u62 Z1520 62),(R Z5793 u109 109),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2560,Z7497,Z2560,Z2560⟩,Z3642⟩,⟨⟨(R u71 Z745 71),(R Z5369 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1848 100),Z5960,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u126 Z2813 126),Z3874⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4988 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z987 28),(R Z5575 u93 93),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2183,Z6356,Z2183,Z2183⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R (R Z5121 u32 32) u84 84) u96 96),(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R u28 Z1290 28),Z5711,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u62 Z2364 62),Z6814,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3424⟩,⟨⟨Z599,Z5258,Z599,Z599⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5816 u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2620,Z7602,Z2620,Z2620⟩,Z3719⟩,⟨⟨(R u1 Z814 1),(R Z5422 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1888,(R Z6036 u75 75),Z1888,Z1888⟩,Z2857,(R (R Z4317 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5017 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R Z5605 u32 32) u96 96),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2220,Z6448,Z2220,Z2220⟩,(R u126 Z3202 126)⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5158 u84 84),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1353,Z5740,Z1353,Z1353⟩,⟨Z2413,Z6983,Z2413,Z2413⟩,Z3498⟩,⟨⟨Z654,Z5300,Z654,Z654⟩,⟨Z1706,(R Z5846 u127 127),Z1706,Z1706⟩,⟨Z2665,(R Z7730 u116 116),Z2665,Z2665⟩,Z3776⟩,⟨⟨Z875,(R (R Z5441 u32 32) u96 96),Z875,Z875⟩,⟨Z1968,Z6108,Z1968,Z1968⟩,(R u57 Z2942 57),(R (R (R Z4466 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5058 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1127,(R (R (R Z5621 u32 32) u96 96) u117 117),Z1127,Z1127⟩,⟨Z2274,(R Z6528 u116 116),Z2274,Z2274⟩,Z3318⟩,⟨⟨(R Z461 u12 12),(R Z5185 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1449,Z5769,Z1449,Z1449⟩,⟨(R Z2477 u64 64),(R Z7227 u75 75),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3568⟩,⟨⟨Z702,Z5324,Z702,Z702⟩,⟨Z1757,(R Z5868 u127 127),Z1757,Z1757⟩,Z2738,Z3828⟩,⟨⟨(R Z914 u84 84),(R (R Z5487 u109 109) u127 127),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u71 Z2021 71),(R Z6192 u75 75),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2962 121),(R (R Z4924 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4966 u32 32) u93 93) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z974,(R (R Z5543 u93 93) u109 109),Z974,Z974⟩,⟨(R u121 Z2123 121),Z6292,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z306 7),(R Z5097 u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z5643 u32 32) u96 96) u117 117),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨Z2313,Z6672,Z2313,Z2313⟩,Z3373⟩,⟨⟨(R Z518 u12 12),(R (R Z5231 u93 93) u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1547 u93 93) u96 96),Z5797,(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨Z2581,Z7513,Z2581,Z2581⟩,Z3649⟩,⟨⟨Z758,Z5380,Z758,Z758⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5976,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,Z2825,Z3878⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5004 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1023,(R (R Z5581 u93 93) u117 117),Z1023,Z1023⟩,⟨Z2188,Z6380,Z2188,Z2188⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5125 u32 32) u84 84) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u28 Z1302 28),Z5715,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u126 Z2386 126),Z6836,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3441⟩,⟨⟨Z618,Z5266,Z618,Z618⟩,⟨(R u1 Z1672 1),(R (R Z5824 u109 109) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2634,(R Z7628 u116 116),Z2634,Z2634⟩,Z3738⟩,⟨⟨(R u1 Z830 1),(R Z5426 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1897,Z6052,Z1897,Z1897⟩,(R (R Z2876 u87 87) u127 127),(R (R Z4390 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5034 u109 109),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1080,(R (R (R Z5609 u32 32) u96 96) u109 109),Z1080,Z1080⟩,⟨(R Z2239 u75 75),Z6468,(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u1 Z392 1),(R (R Z5164 u84 84) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1388 u75 75) u92 92),Z5745,(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2432,(R Z7032 u116 116),Z2432,Z2432⟩,Z3517⟩,⟨⟨Z663,Z5305,Z663,Z663⟩,⟨(R u100 Z1740 100),(R Z5852 u127 127),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2671,(R Z7828 u116 116),Z2671,Z2671⟩,Z3784⟩,⟨⟨Z885,Z5457,Z885,Z885⟩,⟨(R u7 Z1992 7),Z6124,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2947 57),(R (R Z4633 u109 109) u117 117)⟩⟩,⟨⟨⟨Z247,(R Z5068 u84 84),Z247,Z247⟩,⟨(R u7 Z1137 7),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u76 Z2278 76),Z6576,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3322⟩,⟨⟨Z472,(R Z5190 u84 84),Z472,Z472⟩,⟨Z1459,(R Z5773 u127 127),Z1459,Z1459⟩,⟨(R u104 Z2489 104),(R Z7264 u75 75),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3589⟩,⟨⟨(R u7 Z707 7),(R (R Z5341 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1788 u36 36),Z5874,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2772,Z3835⟩,⟨⟨Z921,(R Z5499 u117 117),Z921,Z921⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6220 u75 75),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,(R u62 (R u57 Z2970 57) 62),Z4932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4975 u93 93) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z978 28),(R Z5552 u93 93),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2138,Z6308,Z2138,Z2138⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z316 7),(R (R Z5110 u84 84) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1242 57),(R (R (R Z5647 u32 32) u96 96) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2320,Z6708,Z2320,Z2320⟩,Z3382⟩,⟨⟨(R u76 Z587 76),(R (R Z5238 u32 32) u96 96),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1569,Z5805,Z1569,Z1569⟩,⟨Z2586,Z7535,Z2586,Z2586⟩,Z3666⟩,⟨⟨(R Z782 u32 32),(R Z5390 u109 109),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5996,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z2829,Z3882⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5008 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1038,(R (R Z5586 u93 93) u127 127),Z1038,Z1038⟩,⟨Z2198,Z6404,Z2198,Z2198⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z361 71),(R Z5145 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1337 u92 92),(R Z5730 u109 109),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R u126 Z2394 126),(R Z6879 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3456⟩,⟨⟨Z625,(R Z5276 u127 127),Z625,Z625⟩,⟨(R u65 Z1689 65),(R (R Z5831 u109 109) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2655,(R Z7641 u116 116),Z2655,Z2655⟩,Z3754⟩,⟨⟨(R u65 Z847 65),(R (R Z5433 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z6060,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,(R (R Z2899 u40 40) u64 64),(R (R Z4434 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5040,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1102,(R (R (R Z5613 u32 32) u96 96) u117 117),Z1102,Z1102⟩,⟨Z2243,(R Z6488 u116 116),Z2243,Z2243⟩,Z3230⟩,⟨⟨(R u65 Z418 65),(R Z5176 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1392 u75 75) u92 92),Z5750,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z7193 u75 75),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3524⟩,⟨⟨Z678,(R Z5312 u127 127),Z678,Z678⟩,⟨Z1746,(R Z5857 u117 117),Z1746,Z1746⟩,⟨Z2679,(R Z7852 u116 116),Z2679,Z2679⟩,Z3801⟩,⟨⟨Z899,Z5467,Z899,Z899⟩,⟨(R u7 Z1997 7),Z6148,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2954 121),(R Z4905 u84 84)⟩⟩,⟨⟨⟨Z269,(R (R Z5072 u84 84) u127 127),Z269,Z269⟩,⟨(R u7 Z1145 7),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z6596 u116 116),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3326⟩,⟨⟨(R u76 Z478 76),(R (R Z5195 u32 32) u96 96),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1470,Z5780,Z1470,Z1470⟩,⟨(R u57 Z2509 57),(R Z7351 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3595⟩,⟨⟨(R u7 Z719 7),(R (R Z5345 u32 32) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1794 100),Z5898,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R u62 Z2781 62),Z3859⟩,⟨⟨Z941,(R (R (R Z5512 u32 32) u93 93) u96 96),Z941,Z941⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6236,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,(R u126 (R u121 Z2996 121) 126),Z4942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4955,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R (R (R (R Z5517 u32 32) u93 93) u96 96) u117 117),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u57 Z2086 57),Z6260,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z295 u69 69),(R Z5086 u84 84),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1195,(R (R Z5636 u32 32) u96 96),Z1195,Z1195⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6632,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3341⟩,⟨⟨Z483,Z5211,Z483,Z483⟩,⟨(R u62 Z1510 62),(R Z5788 u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u121 Z2542 121),Z7457,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3613⟩,⟨⟨(R u71 Z733 71),(R (R Z5350 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1817,Z5942,Z1817,Z1817⟩,(R u62 Z2790 62),Z3866⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4984 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u28 Z984 28),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2161,(R Z6344 u116 116),Z2161,Z2161⟩,(R Z3118 u116 116)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5118 u32 32) u84 84) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2358 62),(R Z6804 u116 116),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3390⟩,⟨⟨(R (R u76 (R Z596 u75 75) 76) u92 92),(R (R Z5244 u32 32) u96 96),(R (R u76 (R Z596 u75 75) 76) u92 92),(R (R u76 (R Z596 u75 75) 76) u92 92)⟩,⟨(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127),(R Z5810 u127 127),(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127)⟩,⟨(R Z2612 u116 116),Z7585,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3713⟩,⟨⟨(R u76 Z797 76),(R Z5413 u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1877,(R Z6024 u116 116),Z1877,Z1877⟩,Z2839,(R (R Z4201 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5014,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R Z5602 u32 32) u96 96),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z2208,Z6428,Z2208,Z2208⟩,(R u126 Z3198 126)⟩,⟨⟨(R u71 Z366 71),(R (R Z5153 u84 84) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1346 28),Z5736,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2404,Z6950,Z2404,Z2404⟩,Z3472⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R Z5290 u109 109),(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨(R u65 Z1700 65),(R (R Z5837 u109 109) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2662 u116 116),Z7720,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3762⟩,⟨⟨(R u65 Z856 65),(R (R Z5438 u32 32) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1954 104),(R Z6096 u116 116),(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u57 Z2938 57),(R (R (R Z4454 u32 32) u96 96) u117 117)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5054,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1116,(R (R Z5618 u32 32) u96 96),Z1116,Z1116⟩,⟨(R u100 Z2270 100),Z6512,(R u100 Z2270 100),(R u100 Z2270 100)⟩,(R u126 Z3301 126)⟩,⟨⟨(R Z436 u75 75),(R (R Z5182 u84 84) u127 127),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u28 Z1409 28),(R Z5761 u109 109),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2455,(R Z7224 u75 75),Z2455,Z2455⟩,Z3547⟩,⟨⟨Z699,(R Z5319 u109 109),Z699,Z699⟩,⟨(R u100 Z1754 100),(R Z5864 u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2729,Z3824⟩,⟨⟨(R Z911 u84 84),(R Z5482 u109 109),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u71 Z2016 71),(R Z6180 u75 75),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2959 121),(R Z4915 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4960,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z971,(R (R Z5534 u93 93) u109 109),Z971,Z971⟩,⟨(R u121 Z2112 121),Z6280,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z303 7),(R Z5092 u84 84),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R Z1207 u32 32),(R (R Z5640 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2306,Z6660,Z2306,Z2306⟩,Z3355⟩,⟨⟨Z491,(R (R (R Z5222 u32 32) u93 93) u96 96),Z491,Z491⟩,⟨(R u126 Z1544 126),(R Z5794 u109 109),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2572,(R Z7499 u116 116),Z2572,Z2572⟩,Z3644⟩,⟨⟨(R u71 Z746 71),Z5370,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5964 u75 75),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,(R u126 Z2815 126),Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4989 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z988 28),(R (R Z5577 u93 93) u117 117),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2185,Z6360,Z2185,Z2185⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨Z334,(R (R (R Z5122 u32 32) u84 84) u96 96),Z334,Z334⟩,⟨(R u28 Z1291 28),Z5712,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u62 Z2365 62),(R Z6816 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3425⟩,⟨⟨Z605,Z5262,Z605,Z605⟩,⟨Z1659,(R Z5818 u109 109),Z1659,Z1659⟩,⟨Z2623,(R Z7603 u116 116),Z2623,Z2623⟩,Z3733⟩,⟨⟨(R u1 Z817 1),(R (R Z5423 u93 93) u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,Z6040,Z1893,Z1893⟩,(R (R Z2872 u117 117) u127 127),(R (R Z4318 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5018,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,(R (R Z5606 u32 32) u96 96),Z1076,Z1076⟩,⟨Z2226,Z6452,Z2226,Z2226⟩,(R u126 Z3203 126)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5159 u84 84),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1358,Z5741,Z1358,Z1358⟩,⟨Z2423,(R Z6990 u116 116),Z2423,Z2423⟩,Z3501⟩,⟨⟨Z656,Z5301,Z656,Z656⟩,⟨Z1712,(R (R Z5849 u117 117) u127 127),Z1712,Z1712⟩,⟨Z2667,Z7731,Z2667,Z2667⟩,Z3778⟩,⟨⟨Z877,(R (R (R Z5442 u32 32) u96 96) u127 127),Z877,Z877⟩,⟨Z1975,Z6112,Z1975,Z1975⟩,(R u57 Z2943 57),(R (R (R Z4467 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5059 u84 84) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1128,(R (R Z5622 u32 32) u96 96),Z1128,Z1128⟩,⟨(R u76 Z2275 76),Z6529,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3319⟩,⟨⟨(R u76 Z467 76),(R (R Z5187 u84 84) u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1450,(R Z5770 u117 117),Z1450,Z1450⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z7261 u75 75),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3570⟩,⟨⟨Z703,Z5325,Z703,Z703⟩,⟨Z1758,(R Z5869 u117 117),Z1758,Z1758⟩,Z2740,Z3829⟩,⟨⟨(R Z916 u84 84),Z5488,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u71 Z2022 71),(R Z6200 u75 75),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2963 121),Z4928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4968 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z975 28),(R Z5544 u93 93),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u121 Z2125 121),Z6296,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z309 7),(R (R Z5098 u84 84) u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R Z5644 u32 32) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨Z2316,(R Z6695 u116 116),Z2316,Z2316⟩,Z3375⟩,⟨⟨Z519,(R Z5233 u93 93),Z519,Z519⟩,⟨Z1553,(R Z5798 u117 117),Z1553,Z1553⟩,⟨Z2582,Z7514,Z2582,Z2582⟩,Z3651⟩,⟨⟨Z773,(R Z5381 u127 127),Z773,Z773⟩,⟨(R u104 (R u100 Z1857 100) 104),Z5980,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,Z2826,Z3879⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5005,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1025,Z1025⟩,⟨Z2189,Z6392,Z2189,Z2189⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z5126 u32 32) u84 84) u96 96) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1313,(R Z5716 u127 127),Z1313,Z1313⟩,⟨(R u126 Z2390 126),(R Z6837 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3443⟩,⟨⟨Z620,Z5272,Z620,Z620⟩,⟨(R u1 Z1675 1),(R Z5826 u109 109),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2635,(R Z7630 u116 116),Z2635,Z2635⟩,Z3739⟩,⟨⟨(R u65 Z840 65),(R (R Z5427 u93 93) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1919 u69 69) u109 109),Z6056,(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R Z4406 u93 93) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5036,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R (R Z5610 u32 32) u96 96),Z1082,Z1082⟩,⟨(R Z2240 u75 75),Z6472,(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R u126 Z3210 126)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1389 u92 92),(R Z5746 u127 127),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2434,(R Z7036 u116 116),Z2434,Z2434⟩,Z3519⟩,⟨⟨Z667,(R Z5307 u117 117),Z667,Z667⟩,⟨(R u100 Z1741 100),(R Z5853 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2673,(R Z7830 u116 116),Z2673,Z2673⟩,Z3786⟩,⟨⟨Z887,Z5458,Z887,Z887⟩,⟨(R u7 Z1993 7),Z6128,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2948 57),(R (R Z4646 u109 109) u127 127)⟩⟩,⟨⟨⟨Z259,(R (R Z5069 u84 84) u117 117),Z259,Z259⟩,⟨(R u7 Z1139 7),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2279 100),Z6580,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3323⟩,⟨⟨Z473,(R (R Z5191 u84 84) u127 127),Z473,Z473⟩,⟨Z1461,(R Z5775 u117 117),Z1461,Z1461⟩,⟨(R u104 Z2498 104),(R (R Z7288 u75 75) u116 116),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3591⟩,⟨⟨(R u7 Z710 7),(R (R Z5342 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1790 u36 36),Z5878,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R u62 Z2774 62),Z3837⟩,⟨⟨Z926,(R Z5502 u127 127),Z926,Z926⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z6224 u75 75),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,(R u62 (R u57 Z2971 57) 62),Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4980 u32 32) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z979 28),(R (R Z5558 u93 93) u127 127),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2140,Z6316,Z2140,Z2140⟩,Z3071⟩,⟨⟨(R u7 Z317 7),(R (R Z5113 u84 84) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1248 57),(R (R (R Z5648 u32 32) u96 96) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2348,(R Z6712 u116 116),Z2348,Z2348⟩,Z3384⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5239 u32 32) u96 96) u109 109),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1574 u32 32),(R Z5806 u127 127),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2607 u116 116),(R Z7562 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3675⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R (R Z5393 u109 109) u117 117),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1871,Z6004,Z1871,Z1871⟩,Z2830,Z3883⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5009,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1044,(R (R Z5598 u32 32) u96 96),Z1044,Z1044⟩,⟨Z2200,Z6408,Z2200,Z2200⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z362 71),(R Z5146 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1338 u92 92),Z5732,(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨(R Z2396 u109 109),(R Z6883 u116 116),(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3458⟩,⟨⟨Z626,(R Z5277 u109 109),Z626,Z626⟩,⟨(R u65 Z1692 65),(R (R Z5832 u109 109) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,Z7656,Z2658,Z2658⟩,Z3756⟩,⟨⟨(R u65 Z849 65),(R (R Z5434 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1924,Z6068,Z1924,Z1924⟩,(R Z2900 u64 64),(R (R Z4442 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5045,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1103,(R (R Z5614 u32 32) u96 96),Z1103,Z1103⟩,⟨Z2245,Z6492,Z2245,Z2245⟩,Z3231⟩,⟨⟨(R u65 Z421 65),(R (R Z5177 u84 84) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1393 u75 75),Z5755,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z7203 u75 75),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3530⟩,⟨⟨Z679,(R Z5313 u93 93),Z679,Z679⟩,⟨(R u100 Z1749 100),(R Z5858 u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2681,Z3803⟩,⟨⟨Z907,(R Z5473 u109 109),Z907,Z907⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6160,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u121 Z2955 121),(R (R (R Z4908 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨Z270,(R (R Z5074 u84 84) u93 93),Z270,Z270⟩,⟨(R u7 Z1146 7),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2284 76),Z6600,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3328⟩,⟨⟨(R u76 Z479 76),Z5197,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1472,(R Z5782 u127 127),Z1472,Z1472⟩,⟨(R u57 Z2512 57),Z7366,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3596⟩,⟨⟨(R u7 Z720 7),(R (R Z5346 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1797 100),Z5902,(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R u62 Z2783 62),Z3860⟩,⟨⟨Z942,(R (R (R (R Z5513 u32 32) u93 93) u96 96) u109 109),Z942,Z942⟩,⟨(R u104 (R u100 Z2074 100) 104),Z6240,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4944 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4956,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z967 u84 84),(R (R (R Z5518 u32 32) u93 93) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2089 57),Z6264,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z296 u69 69),(R (R Z5087 u84 84) u127 127),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z1203 u32 32),(R (R (R Z5637 u32 32) u96 96) u127 127),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2297,Z6644,Z2297,Z2297⟩,Z3351⟩,⟨⟨Z484,Z5216,Z484,Z484⟩,⟨(R u62 Z1518 62),(R Z5791 u109 109),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u121 Z2547 121),(R Z7484 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3620⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5950,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,(R u62 Z2792 62),Z3868⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4985 u32 32) u96 96),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u28 Z985 28),(R Z5570 u93 93),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z2162,Z6348,Z2162,Z2162⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u71 Z329 71),(R (R (R (R Z5119 u32 32) u84 84) u96 96) u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1277 121),(R Z5709 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2360 62),Z6807,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3412⟩,⟨⟨(R (R u76 (R Z597 u75 75) 76) u92 92),(R (R Z5245 u32 32) u96 96),(R (R u76 (R Z597 u75 75) 76) u92 92),(R (R u76 (R Z597 u75 75) 76) u92 92)⟩,⟨(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127),(R (R Z5813 u117 117) u127 127),(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127)⟩,⟨Z2613,(R Z7586 u116 116),Z2613,Z2613⟩,Z3715⟩,⟨⟨(R Z808 u96 96),(R (R Z5414 u117 117) u127 127),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1879,Z6028,Z1879,Z1879⟩,Z2840,(R (R Z4262 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5015,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R Z5603 u32 32) u96 96),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2210,Z6440,Z2210,Z2210⟩,(R u126 Z3199 126)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5155 u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u28 Z1347 28),(R Z5737 u127 127),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2405,(R Z6957 u116 116),Z2405,Z2405⟩,Z3489⟩,⟨⟨Z652,Z5298,Z652,Z652⟩,⟨(R u65 Z1701 65),Z5841,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2663 u116 116),(R Z7728 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3763⟩,⟨⟨Z864,(R (R (R Z5439 u32 32) u96 96) u117 117),Z864,Z864⟩,⟨Z1957,Z6100,Z1957,Z1957⟩,(R u57 Z2939 57),(R (R Z4461 u32 32) u96 96)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z5056 u127 127),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1124,(R (R Z5619 u32 32) u96 96),Z1124,Z1124⟩,⟨(R u76 Z2272 76),Z6524,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u126 Z3302 126)⟩,⟨⟨Z440,(R (R Z5183 u84 84) u117 117),Z440,Z440⟩,⟨(R (R u28 (R Z1417 u12 12) 28) u32 32),(R Z5766 u109 109),(R (R u28 (R Z1417 u12 12) 28) u32 32),(R (R u28 (R Z1417 u12 12) 28) u32 32)⟩,⟨Z2461,(R (R Z7225 u75 75) u116 116),Z2461,Z2461⟩,Z3550⟩,⟨⟨Z700,Z5321,Z700,Z700⟩,⟨Z1755,(R (R Z5865 u117 117) u127 127),Z1755,Z1755⟩,Z2731,Z3826⟩,⟨⟨(R Z912 u84 84),(R Z5483 u109 109),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u71 Z2018 71),(R Z6184 u75 75),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2960 121),(R Z4919 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4961,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z972 28),(R (R Z5538 u93 93) u117 117),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u121 Z2117 121),Z6284,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z304 7),(R Z5093 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1224,(R (R Z5641 u32 32) u96 96),Z1224,Z1224⟩,⟨Z2308,Z6664,Z2308,Z2308⟩,Z3357⟩,⟨⟨(R Z514 u12 12),(R (R Z5227 u93 93) u109 109),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u126 Z1545 126),(R (R Z5795 u109 109) u127 127),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2576,Z7503,Z2576,Z2576⟩,Z3645⟩,⟨⟨(R u71 Z751 71),Z5373,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5968,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,(R u126 Z2816 126),Z3876⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4990 u32 32) u96 96) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,(R Z5578 u93 93),Z989,Z989⟩,⟨Z2186,Z6368,Z2186,Z2186⟩,Z3124⟩,⟨⟨(R u7 Z335 7),(R (R (R (R Z5123 u32 32) u84 84) u96 96) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z1299 28),(R Z5713 u117 117),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u62 Z2367 62),Z6830,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3427⟩,⟨⟨Z606,(R Z5264 u117 117),Z606,Z606⟩,⟨(R u1 Z1663 1),(R Z5820 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2629,Z7604,Z2629,Z2629⟩,Z3735⟩,⟨⟨(R u1 Z823 1),(R Z5424 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1894,Z6044,Z1894,Z1894⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R Z4319 u32 32) u96 96)⟩⟩,⟨⟨⟨Z87,Z5019,Z87,Z87⟩,⟨Z1077,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1077,Z1077⟩,⟨(R Z2237 u75 75),Z6460,(R Z2237 u75 75),(R Z2237 u75 75)⟩,(R u126 Z3207 126)⟩,⟨⟨Z387,(R Z5160 u84 84),Z387,Z387⟩,⟨Z1360,(R Z5743 u117 117),Z1360,Z1360⟩,⟨Z2425,Z6991,Z2425,Z2425⟩,Z3503⟩,⟨⟨Z657,(R Z5302 u127 127),Z657,Z657⟩,⟨Z1729,Z5850,Z1729,Z1729⟩,⟨Z2668,(R Z7732 u116 116),Z2668,Z2668⟩,Z3780⟩,⟨⟨Z879,Z5454,Z879,Z879⟩,⟨Z1977,Z6116,Z1977,Z1977⟩,(R u57 Z2945 57),Z4603⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5623 u32 32) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2276 100),Z6532,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3320⟩,⟨⟨(R u76 Z469 76),(R (R Z5188 u84 84) u117 117),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1455,Z5771,Z1455,Z1455⟩,⟨(R u104 Z2485 104),(R Z7262 u75 75),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3581⟩,⟨⟨Z704,(R Z5326 u127 127),Z704,Z704⟩,⟨Z1765,(R (R Z5871 u117 117) u127 127),Z1765,Z1765⟩,Z2741,Z3830⟩,⟨⟨Z917,Z5492,Z917,Z917⟩,⟨(R u71 Z2023 71),(R Z6208 u75 75),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2964 121),(R Z4929 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4971 u93 93) u109 109),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z976,(R Z5549 u93 93),Z976,Z976⟩,⟨(R Z2131 u109 109),Z6300,(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z310 7),(R (R Z5101 u84 84) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1235,(R (R Z5645 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2318,Z6700,Z2318,Z2318⟩,Z3376⟩,⟨⟨(R u76 Z583 76),(R (R Z5236 u32 32) u96 96),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1566,Z5799,Z1566,Z1566⟩,⟨Z2584,Z7518,Z2584,Z2584⟩,Z3663⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5383,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u100 Z1859 100),Z5984,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2827,Z3880⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5006,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1027,(R Z5584 u93 93),Z1027,Z1027⟩,⟨Z2194,(R Z6396 u116 116),Z2194,Z2194⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z340 7),(R Z5138 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1331,Z5723,Z1331,Z1331⟩,⟨(R u126 Z2391 126),Z6852,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3445⟩,⟨⟨Z621,(R Z5273 u117 117),Z621,Z621⟩,⟨(R u1 Z1677 1),(R (R Z5828 u109 109) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2637,Z7631,Z2637,Z2637⟩,Z3741⟩,⟨⟨(R u65 Z843 65),(R (R Z5430 u93 93) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z6057,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,Z2878,(R (R Z4418 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5037,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R (R Z5611 u32 32) u96 96),Z1088,Z1088⟩,⟨(R Z2241 u75 75),Z6480,(R Z2241 u75 75),(R Z2241 u75 75)⟩,Z3228⟩,⟨⟨(R u1 Z404 1),(R (R Z5170 u84 84) u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z5747 u117 117),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R (R Z2448 u109 109) u127 127),Z7098,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3521⟩,⟨⟨Z675,(R Z5308 u117 117),Z675,Z675⟩,⟨Z1743,Z5854,Z1743,Z1743⟩,⟨Z2675,Z7831,Z2675,Z2675⟩,Z3787⟩,⟨⟨Z895,Z5461,Z895,Z895⟩,⟨(R u7 Z1995 7),Z6136,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2950 121),(R Z4706 u127 127)⟩⟩,⟨⟨⟨Z267,(R Z5070 u84 84),Z267,Z267⟩,⟨(R u7 Z1141 7),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u76 Z2281 76),Z6588,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3324⟩,⟨⟨Z476,(R (R Z5192 u84 84) u127 127),Z476,Z476⟩,⟨Z1464,Z5777,Z1464,Z1464⟩,⟨Z2503,Z7328,Z2503,Z2503⟩,Z3593⟩,⟨⟨(R u7 Z713 7),(R (R Z5343 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1791,(R Z5886 u75 75),Z1791,Z1791⟩,(R u62 Z2777 62),Z3854⟩,⟨⟨Z938,(R (R (R Z5510 u32 32) u93 93) u96 96),Z938,Z938⟩,⟨(R u104 (R u100 Z2068 100) 104),(R (R Z6228 u75 75) u116 116),(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4939 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4981 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z980,(R (R Z5559 u93 93) u109 109),Z980,Z980⟩,⟨Z2151,Z6324,Z2151,Z2151⟩,(R u28 Z3081 28)⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1265 121),(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u62 Z2351 62),(R Z6751 u75 75),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3385⟩,⟨⟨(R (R u76 (R Z593 u75 75) 76) u92 92),(R (R Z5240 u32 32) u96 96),(R (R u76 (R Z593 u75 75) 76) u92 92),(R (R u76 (R Z593 u75 75) 76) u92 92)⟩,⟨(R Z1577 u32 32),(R Z5807 u117 117),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2608 u116 116),Z7574,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3707⟩,⟨⟨(R u76 Z785 76),(R Z5399 u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1873,Z6008,Z1873,Z1873⟩,Z2833,Z3885⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5010,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1046,(R (R Z5599 u32 32) u96 96),Z1046,Z1046⟩,⟨Z2202,Z6416,Z2202,Z2202⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u71 Z363 71),(R Z5148 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1339,Z5733,Z1339,Z1339⟩,⟨Z2401,(R Z6903 u75 75),Z2401,Z2401⟩,Z3469⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z5283,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u65 Z1694 65),(R (R Z5833 u109 109) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,Z7697,Z2659,Z2659⟩,Z3758⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1931,Z6076,Z1931,Z1931⟩,(R (R Z2902 u40 40) u64 64),(R (R Z4446 u32 32) u96 96)⟩⟩,⟨⟨⟨Z141,Z5049,Z141,Z141⟩,⟨Z1105,(R (R Z5615 u32 32) u96 96),Z1105,Z1105⟩,⟨Z2248,Z6500,Z2248,Z2248⟩,(R Z3232 u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z5178 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u28 Z1396 28),Z5756,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R Z2452 u127 127),(R Z7204 u75 75),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3531⟩,⟨⟨Z680,(R (R Z5314 u32 32) u96 96),Z680,Z680⟩,⟨(R u100 Z1750 100),Z5860,(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2684,Z3805⟩,⟨⟨Z908,Z5479,Z908,Z908⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6168,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u121 Z2956 121),(R Z4910 u84 84)⟩⟩,⟨⟨⟨Z290,(R (R (R Z5075 u32 32) u84 84) u96 96),Z290,Z290⟩,⟨(R u7 Z1148 7),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2285 100),Z6608,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3333⟩,⟨⟨(R u76 Z480 76),(R Z5204 u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1500,(R Z5784 u117 117),Z1500,Z1500⟩,⟨(R u57 Z2518 57),Z7412,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3608⟩,⟨⟨(R u7 Z722 7),(R (R Z5347 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1799 100),Z5906,(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u62 Z2786 62),Z3861⟩,⟨⟨Z943,(R (R (R Z5514 u32 32) u93 93) u96 96),Z943,Z943⟩,⟨(R u104 (R u100 Z2075 100) 104),Z6244,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,(R u126 (R u121 Z2998 121) 126),Z4945⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29256 ok29256)
