import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s43692 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457357) (lf 7453367404769078444074) (lf 90117)) (node (lf 55528894341157) (lf 7527082315773431414812) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503909063) (lf 8634103147273783115830) (lf 15503909063) (lf 15503909063)) (node (lf 15369535652) (lf 8781559980984648679432) (lf 15369535652) (lf 15369535652))) (node (node (lf 614411) (lf 3252619) (lf 614411) (lf 614411)) (node (lf 96768366002340) (lf 9371972895929856196636) (lf 96768366002340) (lf 96768366002340)) (node (lf 53331750412365) (lf 8486484170782192386124) (lf 53331750412365) (lf 53331750412365)) (node (lf 110621361574202983892762670) (lf 7453160227091591118868) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14161240211) (lf 125355600674856) (lf 14161240211) (lf 14161240211)) (node (lf 3691421747) (lf 8486313016404165951532) (lf 3691421747) (lf 3691421747)) (node (lf 118211661586583) (lf 8634103164865969160278) (lf 118211661586583) (lf 118211661586583)) (node (lf 1007723) (lf 7453232285785140805654) (lf 1007723) (lf 1007723))) (node (node (lf 10478164982626875817996) (lf 123159530176596) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 140200551866551) (lf 8265105214304626065460) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025195727) (lf 855771897982861344) (lf 123710025195727) (lf 123710025195727)) (node (lf 3490077) (lf 7969759139746015428640) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1335431) (lf 3391835) (lf 7453376415266868084784) (lf 1335431)) (node (lf 125906229436549) (lf 8633895967397272535068) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291179273090748661770) (lf 9371864826031473524794) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407143297191) (lf 7969660049559096819724) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 918828892453732493) (lf 3539325) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 128654404575394) (lf 8486313014205142695976) (lf 128654404575394) (lf 128654404575394)) (node (lf 5839151123) (lf 1035940072535146572) (lf 5839151123) (lf 5839151123)) (node (lf 1974385) (lf 7969714097152671875092) (lf 1974385) (lf 1974385))) (node (node (lf 810733704834072708) (lf 11543707692) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 34638307680295) (lf 8412670155297269645356) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272279) (lf 9371954915616207143002) (lf 15101272279) (lf 15101272279)) (node (lf 140203706269886) (lf 8191264178321450680342) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 4228128799) (lf 125358956118106) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 9371954894725486215220) (lf 5033746499) (lf 5033746499)) (node (lf 8265145767599913156766) (lf 118755511042136) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3408169) (lf 891800692518862880) (lf 3408169) (lf 3408169)))) (node (node (node (lf 4630814725) (lf 3424613) (lf 7969885257028256448574) (lf 4630814725)) (node (lf 127005875298467) (lf 8486421093999130017820) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 981886981401952314) (lf 44535388921925) (lf 44535388921925)) (node (lf 13282196226605860044900) (lf 6493974566855176880140) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1302663) (lf 1026937269984591883) (lf 1302663) (lf 1302663)) (node (lf 11611234445) (lf 8634031081983163662376) (lf 11611234445) (lf 11611234445)) (node (lf 102762974726248130400632900) (lf 981901275053113428) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958515) (lf 855765300040679444) (lf 958515) (lf 958515))) (node (node (lf 963870385950048390) (lf 112162400469046) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 991273) (lf 9371981911925203976236) (lf 991273) (lf 991273)) (node (lf 120410684874907) (lf 1053965466160939104) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293449) (lf 720660609754202138) (lf 3293449) (lf 3293449))) (node (node (lf 14966579351) (lf 128658296356966) (lf 14966579351) (lf 14966579351)) (node (lf 11953868503918561476612) (lf 8043618185729653817398) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 123709958062240) (lf 6125039683181291503624) (lf 123709958062240) (lf 123709958062240)) (node (lf 3506485) (lf 7453250307880231714852) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1122439) (lf 3244399) (lf 972886378143219782) (lf 1122439)) (node (lf 3288670245) (lf 8265123215508996046876) (lf 3288670245) (lf 3288670245)) (node (lf 5436465227) (lf 9371999934020294885434) (lf 5436465227) (lf 5436465227)) (node (lf 130857656139946) (lf 8781442889593360089100) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 10805715085) (lf 123155772080156) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 8855464068462118993960) (lf 1450033) (lf 1450033)) (node (lf 52232775720983) (lf 9371981933915436531796) (lf 52232775720983) (lf 52232775720983)) (node (lf 958549) (lf 5903651740395191353366) (lf 958549) (lf 958549))) (node (node (lf 102815008776339) (lf 126456320278586) (lf 102815008776339) (lf 102815008776339)) (node (lf 1532077) (lf 7822338320538517733428) (lf 1532077) (lf 1532077)) (node (lf 1826911) (lf 9372026979807314968678) (lf 1826911) (lf 1826911)) (node (lf 3227925) (lf 7969903251635556663322) (lf 3227925) (lf 3227925))) (node (node (lf 2617548835) (lf 8412471988117571960860) (lf 2617548835) (lf 2617548835)) (node (lf 125907840311429) (lf 8486457137089800208438) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504007331) (lf 7453250292487068925960) (lf 15504007331) (lf 15504007331)) (node (lf 3457347) (lf 792724800862027814) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 155659) (lf 3244369) (lf 7969903260431649685546) (lf 155659)) (node (lf 88255274414891845003001860) (lf 8412526031313100505116) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13356277897) (lf 8855473083357955145782) (lf 13356277897) (lf 13356277897)) (node (lf 61029942616103) (lf 5534689831825006821388) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768365985928) (lf 9371981903129110954012) (lf 96768365985928) (lf 96768365985928)) (node (lf 12396716473473078771788) (lf 9371927886321861476428) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 140203907735783) (lf 6125012668180596998164) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46731190509573) (lf 11275272232) (lf 46731190509573) (lf 46731190509573)) (node (lf 3557187621) (lf 8486322023603420708908) (lf 3557187621) (lf 3557187621)) (node (lf 972895731106496662) (lf 8855473100950141190230) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 208915397509212) (lf 792716003158392854) (lf 208915397509212) (lf 208915397509212))) (node (node (lf 88521223397517) (lf 131955623329876) (lf 88521223397517) (lf 88521223397517)) (node (lf 139650796044470) (lf 8855401024664405458996) (lf 139650796044470) (lf 139650796044470)) (node (lf 140202833862871) (lf 909818392046288934) (lf 140202833862871) (lf 140202833862871)) (node (lf 3244321) (lf 8191147090228696973344) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1597603) (lf 3162463) (lf 7969903263730184568880) (lf 1597603)) (node (lf 8412526040113556504708) (lf 7822257242551085383708) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 129206509478091) (lf 8486457139288823463994) (lf 129206509478091) (lf 129206509478091)) (node (lf 130857387475110) (lf 6493929530858903093260) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 647185) (lf 3473791) (lf 647185) (lf 647185)) (node (lf 1417261) (lf 8412553059507934543912) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 1144026463994839116) (lf 14295916739) (lf 14295916739)) (node (lf 62129454063665) (lf 7453232284685629177876) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 954862087519248516) (lf 112162266251316) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12752183462) (lf 954857687056285740) (lf 12752183462) (lf 12752183462)) (node (lf 52233044189211) (lf 1035947769116541018) (lf 52233044189211) (lf 52233044189211)) (node (lf 3219847) (lf 8191327228716233981974) (lf 3219847) (lf 3219847))) (node (node (lf 6375596059) (lf 139652607492186) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 9371972909123995729972) (lf 14161584323) (lf 14161584323)) (node (lf 9371950412022486253726) (lf 5903588682303826657288) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3260715) (lf 909815092638990368) (lf 3260715) (lf 3260715)))) (node (node (node (lf 13221568645) (lf 3359079) (lf 7969903271426765963326) (lf 13221568645)) (node (lf 1035927981061849222) (lf 9371864809538799108124) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132727140421) (lf 1008908579166224442) (lf 51132727140421) (lf 51132727140421)) (node (lf 13282196226605860028456) (lf 7969714092754625363980) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1187857) (lf 1035953265466703879) (lf 1187857) (lf 1187857)) (node (lf 11611185293) (lf 8265105207707556298792) (lf 11611185293) (lf 11611185293)) (node (lf 119311307530437) (lf 8634085149367948017748) (lf 119311307530437) (lf 119311307530437)) (node (lf 974899) (lf 7969885233938512265236) (lf 974899) (lf 974899))) (node (node (lf 32437673631771) (lf 123157516910646) (lf 32437673631771) (lf 32437673631771)) (node (lf 34638576115739) (lf 7527091336166825705524) (lf 34638576115739) (lf 34638576115739)) (node (lf 120410617757850) (lf 8855473108646722584676) (lf 120410617757850) (lf 120410617757850)) (node (lf 3244301) (lf 7453250302382673575962) (lf 3244301) (lf 3244301))) (node (node (lf 6509830175) (lf 131957099724906) (lf 6509830175) (lf 6509830175)) (node (lf 15369543875) (lf 8633913996089433210934) (lf 15369543875) (lf 15369543875)) (node (lf 1859683) (lf 6125057697579801018376) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 7453277329477995986980) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122313) (lf 3342703) (lf 8191327257303536304202) (lf 1122313)) (node (lf 7046766629) (lf 981870488727535644) (lf 7046766629) (lf 7046766629)) (node (lf 5302214727) (lf 8265096220299510841420) (lf 5302214727) (lf 5302214727)) (node (lf 1957999) (lf 7453376395475658784780) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 131951865233436) (lf 11879587985) (lf 11879587985)) (node (lf 7583703085) (lf 8855473075661373751336) (lf 7583703085) (lf 7583703085)) (node (lf 52232641372183) (lf 1080980466855444564) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147479) (lf 7969687076654419230742) (lf 8121147479) (lf 8121147479))) (node (node (lf 837756402579759250) (lf 139650460008506) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1417373) (lf 8633995059783214399540) (lf 1417373) (lf 1417373)) (node (lf 53332690034719) (lf 1144042956669255786) (lf 53332690034719) (lf 53332690034719)) (node (lf 3211543) (lf 972862187813601306) (lf 3211543) (lf 3211543))) (node (node (lf 6644097059) (lf 756690507358601244) (lf 6644097059) (lf 6644097059)) (node (lf 56630151012419) (lf 8043744286519220420662) (lf 56630151012419) (lf 56630151012419)) (node (lf 1876069) (lf 792708308187611144) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 909818389563260966) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 548883) (lf 3391829) (lf 93465468338218) (lf 548883)) (node (lf 125906229436579) (lf 9371756723147742019612) (lf 125906229436579) (lf 125906229436579)) (node (lf 118760544960648) (lf 9371999931821271629878) (lf 118760544960648) (lf 118760544960648)) (node (lf 56631493189671) (lf 6124985642184786214924) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 112710479126669) (lf 3187075) (lf 112710479126669) (lf 112710479126669)) (node (lf 58827831877675) (lf 1144000075715772444) (lf 58827831877675) (lf 58827831877675)) (node (lf 12396716473473078771728) (lf 8855446073854818779212) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 131407411994831) (lf 693635711844433940) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10182981059645083369476) (lf 102266124582956) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12148056213) (lf 8412553061706957799468) (lf 12148056213) (lf 12148056213)) (node (lf 53332287348821) (lf 1053959968602800214) (lf 53332287348821) (lf 53332287348821)) (node (lf 14093884496544902529086) (lf 8781442895090918227990) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88521223348365) (lf 123159664394326) (lf 88521223348365) (lf 88521223348365)) (node (lf 516145) (lf 8486484157588052852788) (lf 516145) (lf 516145)) (node (lf 122610245099727) (lf 972870985852846122) (lf 122610245099727) (lf 122610245099727)) (node (lf 3227941) (lf 7969849211738563002400) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3342687) (lf 972874282441506864) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 8486340029205837201436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314800843) (lf 9371900854828492554298) (lf 129207314800843) (lf 129207314800843)) (node (lf 57731273498665) (lf 6125012663782550487052) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 385031) (lf 12214919222) (lf 385031) (lf 385031)) (node (lf 26941055082509) (lf 7822338313941447966760) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430134419) (lf 8486466160781729382484) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792259289136) (lf 7453277320681902964756) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 10256777044238822162438) (lf 123157382692916) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 104465886920854) (lf 8855401020266358947884) (lf 104465886920854) (lf 104465886920854)) (node (lf 104576584825608357357961290) (lf 1080983765390327898) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3318163) (lf 6272613645666841002010) (lf 3318163) (lf 3318163))) (node (node (lf 10805829787) (lf 131956428636256) (lf 10805829787) (lf 10805829787)) (node (lf 15235342531) (lf 9371981916323250487348) (lf 15235342531) (lf 15235342531)) (node (lf 53332689952801) (lf 7453115184498247565320) (lf 53332689952801) (lf 53332689952801)) (node (lf 3391789) (lf 1071944679627030560) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11074183301) (lf 3309929) (lf 104460584615998) (lf 11074183301)) (node (lf 22542605918217) (lf 8486457122796149047324) (lf 22542605918217) (lf 22542605918217)) (node (lf 12249052440094493409292) (lf 1026922977675739194) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 13355992209000575549514) (lf 738667311682322444) (lf 13355992209000575549514) (lf 13355992209000575549514))) (node (node (lf 5435957261) (lf 94568469331996) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 963862687287787560) (lf 4228259887) (lf 4228259887)) (node (lf 118761551708356) (lf 8486529211176512684116) (lf 118761551708356) (lf 118761551708356)) (node (lf 811091) (lf 8191264177221939052564) (lf 811091) (lf 811091))) (node (node (lf 85231410240267290920763402) (lf 131953610063926) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11585104751532957909018) (lf 8412535051706494795828) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241869901) (lf 9371999957110039068772) (lf 6241869901) (lf 6241869901)) (node (lf 3162383) (lf 8191147086930162090010) (lf 3162383) (lf 3162383))) (node (node (lf 123705863954589) (lf 139654083887216) (lf 123705863954589) (lf 123705863954589)) (node (lf 14295867589) (lf 8265060179407863906358) (lf 14295867589) (lf 14295867589)) (node (lf 6913024067) (lf 7453223270889304653832) (lf 6913024067) (lf 6913024067)) (node (lf 3244351) (lf 855774096133701668) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1188972292462395396) (lf 3457393) (lf 118754235842640) (lf 1188972292462395396)) (node (lf 57727649128457) (lf 8634085118581622439964) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731143) (lf 8855392030659290234956) (lf 7449731143) (lf 7449731143)) (node (lf 69826438324327) (lf 909804097522712588) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1812111379) (lf 98967321215016) (lf 1812111379) (lf 1812111379)) (node (lf 132503030833321) (lf 1053934679835361320) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610110882003) (lf 8855419057754612645974) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800631) (lf 7305631311597431685142) (lf 8523800631) (lf 8523800631))) (node (node (lf 981886983952621714) (lf 123158993305676) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4228341807) (lf 8043735278220454035508) (lf 4228341807) (lf 4228341807)) (node (lf 69825498701855) (lf 666609718516678668) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326231) (lf 6272631663363885400096) (lf 3326231) (lf 3326231))) (node (node (lf 11476983971) (lf 7527046286976412385308) (lf 11476983971) (lf 11476983971)) (node (lf 12027736546106338197510) (lf 963870383869182006) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13134604255219359170596) (lf 855758702970912776) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3293511) (lf 8781559997477323096102) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204357) (lf 3490135) (lf 8191210149419573297200) (lf 1204357)) (node (lf 125906229469349) (lf 8043600157037493141532) (lf 125906229469349) (lf 125906229469349)) (node (lf 14497120392) (lf 8412634134196832010298) (lf 14497120392) (lf 14497120392)) (node (lf 108203214755541699262988326) (lf 7231790286609372577804) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 112711552835717) (lf 3416479) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884532266470469812234) (lf 774711502937882664) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6107603027) (lf 8855464088253328293964) (lf 6107603027) (lf 6107603027)) (node (lf 1080995317913796814) (lf 7010483405318030360596) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 99516339626117) (lf 123156845821996) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309031) (lf 8043699245025388494892) (lf 4228309031) (lf 4228309031)) (node (lf 1549291054346977364) (lf 8412724223781565628506) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 17114710238) (lf 855766399552307222) (lf 17114710238) (lf 17114710238))) (node (node (lf 720662262378037388) (lf 131955757547606) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 175926021586976) (lf 8412724202890844700724) (lf 175926021586976) (lf 175926021586976)) (node (lf 140202699612319) (lf 96765278486576) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227943) (lf 882793493264105504) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2483134469) (lf 3490145) (lf 8781623053369664536624) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 7822338307344378200092) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053962173398221003) (lf 963872582892437562) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 66528037642341) (lf 7453178237092054122508) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 81605370723245044590002182) (lf 983047) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351106279510409228) (lf 7896161319033439420456) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1744981) (lf 8265123246295321624660) (lf 1744981) (lf 1744981)) (node (lf 1974448) (lf 8781442893991406600212) (lf 1974448) (lf 1974448))) (node (node (lf 118209782145171) (lf 131953475846196) (lf 118209782145171) (lf 118209782145171)) (node (lf 991287) (lf 1026915281094344748) (lf 991287) (lf 991287)) (node (lf 104576584825607806998102042) (lf 8634112177562782056544) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178761) (lf 7453205266386399789082) (lf 3178761) (lf 3178761))) (node (node (lf 10671579287) (lf 128658162139236) (lf 10671579287) (lf 10671579287)) (node (lf 46734412128323) (lf 9372026952319524274228) (lf 46734412128323) (lf 46734412128323)) (node (lf 12986944728738600452128) (lf 7969669054559328321544) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3211569) (lf 6494001601647080685604) (lf 3211569) (lf 3211569)))) (node (node (node (lf 73735) (lf 3441003) (lf 8191327254005001420868) (lf 73735)) (node (lf 57727649128487) (lf 9371900838335818137628) (lf 57727649128487) (lf 57727649128487)) (node (lf 13758972044) (lf 1035930176930496570) (lf 13758972044) (lf 13758972044)) (node (lf 131407411962027) (lf 765688909446594572) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288604689) (lf 112160655638556) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 8486511172588747358248) (lf 7449468971) (lf 7449468971)) (node (lf 118761551593620) (lf 9371972926716181774420) (lf 118761551593620) (lf 118761551593620)) (node (lf 1859795) (lf 8191327227616722354196) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957989897410068490) (lf 117660227125306) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819325083) (lf 8264979113515059462196) (lf 12819325083) (lf 12819325083)) (node (lf 6510321693) (lf 8855491124144743727206) (lf 6510321693) (lf 6510321693)) (node (lf 3293455) (lf 8191210137324945391642) (lf 3293455) (lf 3293455))) (node (node (lf 1008894837821505680) (lf 7822176177757792567324) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 14295801989) (lf 7896161326730020814902) (lf 14295801989) (lf 14295801989)) (node (lf 15369789635) (lf 7453232278088559411208) (lf 15369789635) (lf 15369789635)) (node (lf 3408193) (lf 8781559996377811468324) (lf 3408193) (lf 3408193)))) (node (node (node (lf 756683911430455428) (lf 3424627) (lf 1071975465952804952) (lf 756683911430455428)) (node (lf 92919941079177) (lf 8486529180390187106332) (lf 92919941079177) (lf 92919941079177)) (node (lf 16040714443) (lf 8486466156383682871372) (lf 16040714443) (lf 16040714443)) (node (lf 110621361578709332567834670) (lf 1071933684510752780) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10403094675) (lf 116559507521576) (lf 10403094675) (lf 10403094675)) (node (lf 131953275011240) (lf 1144006672785539112) (lf 131953275011240) (lf 131953275011240)) (node (lf 122610110881943) (lf 8855446079352376918102) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147481) (lf 8191075027137100775446) (lf 8121147481) (lf 8121147481))) (node (node (lf 15944730714125) (lf 13691191372) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341855) (lf 8634031088580233429044) (lf 8523341855) (lf 8523341855)) (node (lf 105785658228184424664121374) (lf 855760903269236748) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277083) (lf 6494001599448057430048) (lf 3277083) (lf 3277083))) (node (node (lf 1351717) (lf 8633850931400998748188) (lf 1351717) (lf 1351717)) (node (lf 14430036163) (lf 8412724203990356328502) (lf 14430036163) (lf 14430036163)) (node (lf 15369781444) (lf 909801896888844296) (lf 15369781444) (lf 15369781444)) (node (lf 3244363) (lf 792726999885283370) (lf 3244363) (lf 3244363)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 7453376411968333201450) (lf 155653)) (node (lf 55528357404677) (lf 7822230220953321111580) (lf 55528357404677) (lf 55528357404677)) (node (lf 127008023044291) (lf 8855464076158700388406) (lf 127008023044291) (lf 127008023044291)) (node (lf 1892455) (lf 972852292208951304) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3375481) (lf 1155085) (lf 1155085)) (node (lf 792726454291169416) (lf 8634112140179386712092) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 62128917192783) (lf 8634058123372137234508) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090855) (lf 675621313334919188) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 945840594210685075) (lf 126455112319016) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 3959857203) (lf 8633886968994110799916) (lf 3959857203) (lf 3959857203)) (node (lf 122609976533143) (lf 8855464093750886432854) (lf 122609976533143) (lf 122609976533143)) (node (lf 1007707) (lf 7453250300183650320406) (lf 1007707) (lf 1007707))) (node (node (lf 10478164980977407000588) (lf 125358553464916) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140200551866527) (lf 8412679166894570913844) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862875) (lf 972865488697360416) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522845) (lf 7453277327278972731424) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1597575) (lf 3473755) (lf 7969885249331675054128) (lf 1597575)) (node (lf 6641602578041397330052) (lf 8855256896282189807644) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 99740291233317385788735498) (lf 7896161328929044070458) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 130857387704518) (lf 8191020978444014092300) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 918828892453707908) (lf 3359103) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 128655344107691) (lf 8855247895680004816936) (lf 128655344107691) (lf 128655344107691)) (node (lf 6107586627) (lf 9371981929517390020684) (lf 6107586627) (lf 6107586627)) (node (lf 62129856913489) (lf 8191075026037589147668) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 954848892909928580) (lf 139649520484396) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638307581975) (lf 8486457131592242069548) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272277) (lf 8634103167064992415834) (lf 15101272277) (lf 15101272277)) (node (lf 3162371) (lf 909809595080851478) (lf 3162371) (lf 3162371))) (node (node (lf 6375612447) (lf 126458467762266) (lf 6375612447) (lf 6375612447)) (node (lf 97322144410151951708749891) (lf 8486529193584326639668) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9371954918371161194654) (lf 1071978764957499486) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3162411) (lf 891800694129475616) (lf 3162411) (lf 3162411)))) (node (node (node (lf 9463472261) (lf 3457381) (lf 8191246185913173721150) (lf 9463472261)) (node (lf 819747502366670982) (lf 8633995046589074866204) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 44535388921869) (lf 9371927876426256826426) (lf 44535388921869) (lf 44535388921869)) (node (lf 13282160193960349040680) (lf 7010483400919983849484) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 1695879) (lf 1053958868151468043) (lf 1695879) (lf 1695879)) (node (lf 11879686309) (lf 8855392010868080934952) (lf 11879686309) (lf 11879686309)) (node (lf 102762974726248130400632852) (lf 9371927890719907987540) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1007735) (lf 7969876226739257507860) (lf 1007735) (lf 1007735))) (node (node (lf 963870386419851398) (lf 116560447045686) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 1405189058061565992) (lf 1053936878858616876) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 122060489244874) (lf 1080987063925211232) (lf 122060489244874) (lf 122060489244874)) (node (lf 3326217) (lf 7453223280784909303834) (lf 3326217) (lf 3326217))) (node (node (lf 14966841503) (lf 131956831289446) (lf 14966841503) (lf 14966841503)) (node (lf 11953940561512599404548) (lf 8264979114614571089974) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101313184) (lf 6493974564656153624584) (lf 15101313184) (lf 15101313184)) (node (lf 3522869) (lf 7969759141945038684196) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1237127) (lf 3260783) (lf 999907975907491910) (lf 1237127)) (node (lf 26940786647049) (lf 8412697168098940895260) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465223) (lf 1080966173204283450) (lf 5436465223) (lf 5436465223)) (node (lf 130857655943338) (lf 7453340366678639755276) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 11879456909) (lf 125354795368476) (lf 11879456909) (lf 11879456909)) (node (lf 3288703017) (lf 1026913082071089192) (lf 3288703017) (lf 3288703017)) (node (lf 48934106488855) (lf 8855491114249139077204) (lf 48934106488855) (lf 48934106488855)) (node (lf 958517) (lf 6493947550754970746902) (lf 958517) (lf 958517))) (node (node (lf 120407194820755) (lf 128655343566906) (lf 120407194820755) (lf 120407194820755)) (node (lf 1532061) (lf 8265060178308352278580) (lf 1532061) (lf 1532061)) (node (lf 53332690034775) (lf 1144040757646000230) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293461) (lf 8191264180520473935898) (lf 3293461) (lf 3293461))) (node (node (lf 2885984291) (lf 8486258964412544385052) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182341) (lf 8634031089679745056822) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772442819) (lf 7010555456314998652936) (lf 15772442819) (lf 15772442819)) (node (lf 3178821) (lf 7453340380972290916390) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286731) (lf 3293521) (lf 8191264189316566958122) (lf 286731)) (node (lf 95119098552483) (lf 8486313007608072929308) (lf 95119098552483) (lf 95119098552483)) (node (lf 14564253833) (lf 1035927977907241014) (lf 14564253833) (lf 14564253833)) (node (lf 65427989127239) (lf 5682263784414951669772) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 81000833945388945089052676) (lf 3473785) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 1053928082765594652) (lf 1400875) (lf 1400875)) (node (lf 12396644407632502292496) (lf 8412724216084984234060) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 132507192058063) (lf 7010456383720266088468) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 46732801187861) (lf 139649252048936) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557187605) (lf 8633895976193365557292) (lf 3557187605) (lf 3557187605)) (node (lf 999917878962077846) (lf 1035945570093285462) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2089087) (lf 7969786155846221561878) (lf 2089087) (lf 2089087))) (node (node (lf 10805813403) (lf 14228062292) (lf 10805813403) (lf 10805813403)) (node (lf 139650796044446) (lf 963869284357554228) (lf 139650796044446) (lf 139650796044446)) (node (lf 123710025162911) (lf 909818392448942118) (lf 123710025162911) (lf 123710025162911)) (node (lf 3277089) (lf 792721502327144480) (lf 3277089) (lf 3277089)))) (node (node (node (lf 873787397950718084) (lf 3277151) (lf 8191264192615101841456) (lf 873787397950718084)) (node (lf 1368103) (lf 8043618171436002656284) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 8634031091878768312378) (lf 120410282221763) (lf 120410282221763)) (node (lf 1071983720075411622) (lf 7453160222693544607756) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 253963) (lf 3506559) (lf 253963) (lf 253963)) (node (lf 26941055131685) (lf 8486340035802906968104) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 8043744303011894837332) (lf 14295916691) (lf 14295916691)) (node (lf 1657386792662138960) (lf 7969741118750436147220) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1237015) (lf 116560312827956) (lf 1237015) (lf 1237015)) (node (lf 12752183446) (lf 9371900847131911159852) (lf 12752183446) (lf 12752183446)) (node (lf 51133398212635) (lf 9371981937213971415130) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227907) (lf 8781623039076013375510) (lf 3227907) (lf 3227907))) (node (node (lf 4228112407) (lf 125359358771296) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 8634112153373526245428) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 6051162634893771505672) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 8781559994178788212768) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000375941) (lf 3457383) (lf 8191264200311683235902) (lf 10000375941)) (node (lf 1384489) (lf 8043735265026314502172) (lf 1384489) (lf 1384489)) (node (lf 44535388872717) (lf 8486529196882861523002) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925227) (lf 720652913172807692) (lf 1925227) (lf 1925227))) (node (node (lf 1140957193) (lf 125353386246244) (lf 1140957193) (lf 1140957193)) (node (lf 792728653582860428) (lf 8486466136592473571368) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530389) (lf 8855446078252865290324) (lf 119311307530389) (lf 119311307530389)) (node (lf 1007715) (lf 891794097059708948) (lf 1007715) (lf 1007715))) (node (node (lf 50031738724379) (lf 125356540198966) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638576050203) (lf 7822239241346715402292) (lf 34638576050203) (lf 34638576050203)) (node (lf 999919527894007962) (lf 1035953266674679908) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260685) (lf 8781415875692177211418) (lf 3260685) (lf 3260685))) (node (node (lf 2214830097) (lf 15704457322) (lf 2214830097) (lf 2214830097)) (node (lf 117111747289283) (lf 837769594302578742) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913040483) (lf 6272631650169745866760) (lf 6913040483) (lf 6913040483)) (node (lf 3473723) (lf 7969786163542802956324) (lf 3473723) (lf 3473723)))) (node (node (node (lf 9740061023700435124228) (lf 3375473) (lf 972888577166475338) (lf 9740061023700435124228)) (node (lf 57727112224777) (lf 9371927859933582409756) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989323) (lf 8412670172889455689804) (lf 6375989323) (lf 6375989323)) (node (lf 62129856929895) (lf 891789699013197836) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 792721505079361672) (lf 10469965852) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 7583703081) (lf 1035920281325846568) (lf 7583703081) (lf 7583703081)) (node (lf 103367511432038939215151174) (lf 9372026969911710318676) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147447) (lf 693636812966674454) (lf 8121147447) (lf 8121147447))) (node (node (lf 981871590655615122) (lf 116561923440716) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 102266662387868) (lf 8855355988668131672116) (lf 102266662387868) (lf 102266662387868)) (node (lf 53332690001999) (lf 1144046255204139120) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227927) (lf 84669375315994) (lf 3227927) (lf 3227927))) (node (node (lf 11208532131) (lf 6641602571436743295004) (lf 11208532131) (lf 11208532131)) (node (lf 56630687883331) (lf 8265105215404137693238) (lf 56630687883331) (lf 56630687883331)) (node (lf 55531981545509) (lf 8781442887394336833544) (lf 55531981545509) (lf 55531981545509)) (node (lf 3211591) (lf 7969903258232626429990) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548899) (lf 3424597) (lf 972870984980430890) (lf 548899)) (node (lf 95119098552453) (lf 6863008536317934354460) (lf 95119098552453) (lf 95119098552453)) (node (lf 13289160840) (lf 1144014369366933558) (lf 13289160840) (lf 13289160840)) (node (lf 61029808136231) (lf 6272559594774731063308) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552868493) (lf 3219847) (lf 112711552868493) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 7822194198753371848744) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716473473078755344) (lf 1008918474770874444) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 140203773485263) (lf 7969687075554907602964) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 99516339626131) (lf 116559775957036) (lf 99516339626131) (lf 99516339626131)) (node (lf 12148048020) (lf 8633913990591875072044) (lf 12148048020) (lf 12148048020)) (node (lf 66526426882133) (lf 1080981566367072342) (lf 66526426882133) (lf 66526426882133)) (node (lf 14093884496544902398014) (lf 7453340372176197894166) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805813397) (lf 125358687682646) (lf 10805813397) (lf 10805813397)) (node (lf 516129) (lf 8634058110177997701172) (lf 516129) (lf 516129)) (node (lf 140202699612375) (lf 909823889604427824) (lf 140202699612375) (lf 140202699612375)) (node (lf 3309861) (lf 8191210140623480274976) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2483101701) (lf 3375457) (lf 96764003221552) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 8633913981795782049820) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 129207314768067) (lf 8265105217603160948794) (lf 129207314768067) (lf 129207314768067)) (node (lf 66528037642343) (lf 6493947545257412608012) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 385055) (lf 14228185172) (lf 385055) (lf 385055)) (node (lf 1351106279510458404) (lf 7896125290236420390952) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569923) (lf 8855401042256591503444) (lf 14698569923) (lf 14698569923)) (node (lf 1974510) (lf 792714903646765076) (lf 1974510) (lf 1974510))) (node (node (lf 10256777044239291965446) (lf 125356405981236) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 450613) (lf 963864886311043116) (lf 450613) (lf 450613)) (node (lf 104576584825608357357961242) (lf 1144034160576233562) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3350935) (lf 6493974574551758274586) (lf 3350935) (lf 3350935))) (node (node (lf 10805829783) (lf 15033368672) (lf 10805829783) (lf 10805829783)) (node (lf 14161633475) (lf 1053941276905127988) (lf 14161633475) (lf 14161633475)) (node (lf 53332287299617) (lf 7453151213295266594824) (lf 53332287299617) (lf 53332287299617)) (node (lf 3457325) (lf 8191327234213792120864) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13221666949) (lf 3342697) (lf 8191327250706466537534) (lf 13221666949)) (node (lf 57727112241189) (lf 8634031075386093895708) (lf 57727112241189) (lf 57727112241189)) (node (lf 13758972100) (lf 9371972912422530613306) (lf 13758972100) (lf 13758972100)) (node (lf 13355992209000575549482) (lf 7453232280287582666764) (lf 13355992209000575549482) (lf 13355992209000575549482))) (node (node (lf 2214731785) (lf 98966515908636) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 8855419032465845207080) (lf 7449485359) (lf 7449485359)) (node (lf 118761551708308) (lf 8634103163766457532500) (lf 118761551708308) (lf 118761551708308)) (node (lf 811059) (lf 972858889278717972) (lf 811059) (lf 811059))) (node (node (lf 85232590831888008332066826) (lf 12214796342) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11585104751532957843482) (lf 8486322028001467220020) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6241869853) (lf 1080989262948466788) (lf 6241869853) (lf 6241869853)) (node (lf 3211535) (lf 792718203792261146) (lf 3211535) (lf 3211535))) (node (node (lf 123705863938193) (lf 17046683768) (lf 123705863938193) (lf 123705863938193)) (node (lf 15369609413) (lf 8412634131997808754742) (lf 15369609413) (lf 15369609413)) (node (lf 7181459491) (lf 7969732104954111623176) (lf 7181459491) (lf 7181459491)) (node (lf 3277119) (lf 909817290051633188) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1188972292932182022) (lf 3482023) (lf 1071975465952673872) (lf 1188972292932182022)) (node (lf 7046766601) (lf 8855446047466539712540) (lf 7046766601) (lf 7046766601)) (node (lf 7449862223) (lf 954875279242330188) (lf 7449862223) (lf 7449862223)) (node (lf 69826438324303) (lf 8781559983183671934988) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1812127763) (lf 100066832859176) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 9371999924124690235432) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311441748167) (lf 981902374564741206) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 7453205264187376533526) (lf 7986798679) (lf 7986798679))) (node (node (lf 1286173) (lf 125358016593996) (lf 1286173) (lf 1286173)) (node (lf 4228341791) (lf 8265096207105371308084) (lf 4228341791) (lf 4228341791)) (node (lf 69825364451415) (lf 666609718919331852) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162395) (lf 7453223284083444187168) (lf 3162395) (lf 3162395))) (node (node (lf 15235080355) (lf 7822194192156302082076) (lf 15235080355) (lf 15235080355)) (node (lf 12027736550504384708614) (lf 9371909859828724056118) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13134604253569890156580) (lf 8781505937789120135176) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3342663) (lf 972868785957175334) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335429) (lf 3277145) (lf 855780693203468336) (lf 1335429)) (node (lf 125905424130181) (lf 8264961085922410414108) (lf 125905424130181) (lf 125905424130181)) (node (lf 1663051) (lf 8486421110491804434490) (lf 1663051) (lf 1663051)) (node (lf 131407143526599) (lf 7305577262904345001996) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 774704907479523460) (lf 3441021) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 90068884532267569981440010) (lf 6715425583125804515368) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5704933443) (lf 1026932873280389196) (lf 5704933443) (lf 5704933443)) (node (lf 1144046262788374734) (lf 7305631310497920057364) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 117108525670533) (lf 125355869110316) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309015) (lf 7896161321232462676012) (lf 4228309015) (lf 4228309015)) (node (lf 1549304248956297302) (lf 8486511200076538052698) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 17114710206) (lf 7969885235038023893014) (lf 17114710206) (lf 17114710206))) (node (node (lf 1302559) (lf 14362280022) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 8634085131775761973300) (lf 1597507) (lf 1597507)) (node (lf 140202699579599) (lf 909831586185822270) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260711) (lf 7969876233336327274528) (lf 3260711) (lf 3260711)))) (node (node (node (lf 4630618117) (lf 3514795) (lf 999895881279586352) (lf 4630618117)) (node (lf 100616656707747) (lf 8043699236229295472668) (lf 100616656707747) (lf 100616656707747)) (node (lf 1053962173263995074) (lf 8265123232001670463546) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 62129454227497) (lf 693631313797922828) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1187975) (lf 1106040) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 8043735271623384268840) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132995625029) (lf 8412697198885266473044) (lf 51132995625029) (lf 51132995625029)) (node (lf 974965) (lf 7453340371076686266388) (lf 974965) (lf 974965))) (node (node (lf 118209782210711) (lf 12080578612) (lf 118209782210711) (lf 118209782210711)) (node (lf 434217) (lf 9371972904725949218860) (lf 434217) (lf 434217)) (node (lf 122610245066955) (lf 8855473106447699329120) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211529) (lf 720660608143589402) (lf 3211529) (lf 3211529))) (node (node (lf 12819095707) (lf 131956697071716) (lf 12819095707) (lf 12819095707)) (node (lf 55531042021443) (lf 1144013269855305780) (lf 55531042021443) (lf 55531042021443)) (node (lf 12986944727638820388896) (lf 5903651732698609958920) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244337) (lf 7453232293481722200100) (lf 3244337) (lf 3244337)))) (node (node (node (lf 188423) (lf 3457387) (lf 7969903275824812474438) (lf 188423)) (node (lf 2751782921) (lf 8486466129995403804700) (lf 2751782921) (lf 2751782921)) (node (lf 112713499443340) (lf 9371981919621785370682) (lf 112713499443340) (lf 112713499443340)) (node (lf 131407411765419) (lf 7453277316283856453644) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436088337) (lf 116558702215196) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 8855446054063609479208) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 8634112170965712289876) (lf 1761367) (lf 1761367)) (node (lf 1851602) (lf 972858890352525332) (lf 1851602) (lf 1851602))) (node (node (lf 120407194837147) (lf 119859250413626) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911211163) (lf 8486340042399976734772) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820749) (lf 1053968764695822438) (lf 6241820749) (lf 6241820749)) (node (lf 3326223) (lf 855768598575562778) (lf 3326223) (lf 3326223))) (node (node (lf 123156108132496) (lf 7895963154052764991516) (lf 123156108132496) (lf 123156108132496)) (node (lf 15369543813) (lf 8043735279319965663286) (lf 15369543813) (lf 15369543813)) (node (lf 15369789603) (lf 7969741112153366380552) (lf 15369789603) (lf 15369789603)) (node (lf 3473729) (lf 7453250308979743342630) (lf 3473729) (lf 3473729)))) (node (node (node (lf 106507) (lf 3473779) (lf 106507) (lf 106507)) (node (lf 97318121824393) (lf 8634103132980131954716) (lf 97318121824393) (lf 97318121824393)) (node (lf 14966972615) (lf 8855401037858544992332) (lf 14966972615) (lf 14966972615)) (node (lf 110620845065368920025317422) (lf 8191327223218675843084) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161191059) (lf 117659019165736) (lf 14161191059) (lf 14161191059)) (node (lf 1080961228892078224) (lf 7822230229749414133804) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 119311441649815) (lf 1008923972329013334) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121032793) (lf 720658410730946582) (lf 8121032793) (lf 8121032793))) (node (node (lf 18143888187405) (lf 139651667968076) (lf 18143888187405) (lf 18143888187405)) (node (lf 69823216705591) (lf 8855392017465150701620) (lf 69823216705591) (lf 69823216705591)) (node (lf 105785658228184424395685918) (lf 882782501033508876) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3326235) (lf 7453232291282698944544) (lf 3326235) (lf 3326235))) (node (node (lf 55528357404707) (lf 774704905868115996) (lf 55528357404707) (lf 55528357404707)) (node (lf 15503777987) (lf 8486511180285328752694) (lf 15503777987) (lf 15503777987)) (node (lf 15369781412) (lf 7969903241739952013320) (lf 15369781412) (lf 15369781412)) (node (lf 3342667) (lf 7453340383171314171946) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 286725) (lf 3178833) (lf 891806191687614506) (lf 286725)) (node (lf 88253503491431971867082756) (lf 8043591149838238384156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489704943750) (lf 1026920778652483638) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 57731273482311) (lf 8191327221019652587528) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 42333143932933) (lf 3408249) (lf 42333143932933) (lf 42333143932933)) (node (lf 92919873962120) (lf 8855473069064303984668) (lf 92919873962120) (lf 92919873962120)) (node (lf 62128917192781) (lf 8855419052257054507084) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203907735787) (lf 7969669061156398088212) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1220629) (lf 128654135607336) (lf 1220629) (lf 1220629)) (node (lf 3959873587) (lf 810742498980167724) (lf 3959873587) (lf 3959873587)) (node (lf 999917878962176198) (lf 1026938370838528086) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1007675) (lf 765694407004733462) (lf 1007675) (lf 1007675))) (node (node (lf 10478164982626875768844) (lf 126458065109076) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 140200551833759) (lf 8486466143189543338036) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025195679) (lf 87968782811168) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178785) (lf 792721500716531744) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1335443) (lf 3490139) (lf 891809490222497840) (lf 1335443)) (node (lf 8412490009117514285188) (lf 819740902141902876) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 113813212455107) (lf 8043735281518988918842) (lf 113813212455107) (lf 113813212455107)) (node (lf 130857387704486) (lf 666609717644263436) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 253969) (lf 3383707) (lf 253969) (lf 253969)) (node (lf 1053944578930204834) (lf 7822257249148155150376) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14430150867) (lf 1053954471044661324) (lf 14430150867) (lf 14430150867)) (node (lf 62129856913457) (lf 720657311219318804) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954862087519248530) (lf 100067638165556) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 65425170161703) (lf 8634031084182186917932) (lf 65425170161703) (lf 65425170161703)) (node (lf 123159866687700) (lf 1026940569861783642) (lf 123159866687700) (lf 123159866687700)) (node (lf 3187075) (lf 972859988790345750) (lf 3187075) (lf 3187075))) (node (node (lf 2080595991) (lf 131956025983066) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 8634103146174271488052) (lf 13356277955) (lf 13356277955)) (node (lf 9371954918371161129118) (lf 5460866824533992112136) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3195179) (lf 909815091028377632) (lf 3195179) (lf 3195179)))) (node (node (node (lf 10000343173) (lf 3506533) (lf 891817186803892286) (lf 10000343173)) (node (lf 1035920284480454790) (lf 8855355975473992138780) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 51132458688581) (lf 8412724206189379584058) (lf 51132458688581) (lf 51132458688581)) (node (lf 13282196222757368004648) (lf 7305631306099873546252) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 1695903) (lf 116556286296071) (lf 1695903) (lf 1695903)) (node (lf 97318390243469) (lf 954855488033030184) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726246480931749908) (lf 8412724220483030745172) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974947) (lf 7453376399873705295892) (lf 974947) (lf 974947))) (node (node (lf 7896026205551422750854) (lf 117659958689846) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1531963) (lf 1080958476622889004) (lf 1531963) (lf 1531963)) (node (lf 122060489244826) (lf 1144037459111116896) (lf 122060489244826) (lf 122060489244826)) (node (lf 3178765) (lf 7453232287984164061210) (lf 3178765) (lf 3178765))) (node (node (lf 8191210140627843104918) (lf 15436021862) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13758931139) (lf 8412553067204515938358) (lf 13758931139) (lf 13758931139)) (node (lf 123709958062240) (lf 7453205256490795139080) (lf 123709958062240) (lf 123709958062240)) (node (lf 3277113) (lf 765702103586127908) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1368199) (lf 3285391) (lf 972888576092667978) (lf 1368199)) (node (lf 57727649128485) (lf 8634058096983858167836) (lf 57727649128485) (lf 57727649128485)) (node (lf 6376005711) (lf 1144016568390189114) (lf 6376005711) (lf 6376005711)) (node (lf 129207784521898) (lf 7969849200743446724620) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10805715081) (lf 126454307012636) (lf 10805715081) (lf 10805715081)) (node (lf 62125695672361) (lf 9371972902526925963304) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232641470535) (lf 1053958869091172436) (lf 52232641470535) (lf 52232641470535)) (node (lf 8523817079) (lf 7010456384819777716246) (lf 8523817079) (lf 8523817079))) (node (node (lf 120409073901723) (lf 131953878499386) (lf 120409073901723) (lf 120409073901723)) (node (lf 1482925) (lf 8412634130898297126964) (lf 1482925) (lf 1482925)) (node (lf 53332690034767) (lf 1080992561483350122) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326229) (lf 909811794104107034) (lf 3326229) (lf 3326229))) (node (node (lf 2886000675) (lf 8633832917002489233436) (lf 2886000675) (lf 2886000675)) (node (lf 8412670172895966150788) (lf 954863184614424630) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772442787) (lf 7453277314084833198088) (lf 15772442787) (lf 15772442787)) (node (lf 3195205) (lf 7453367402570055188518) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548875) (lf 3342673) (lf 909820590197129258) (lf 548875)) (node (lf 99517145063587) (lf 8633886960198017777692) (lf 99517145063587) (lf 99517145063587)) (node (lf 14564237449) (lf 9371981917422762115126) (lf 14564237449) (lf 14564237449)) (node (lf 65427989127207) (lf 5903624713299868942348) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 81000834017446539126980612) (lf 3506553) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 32438747504683) (lf 9371999917527620468764) (lf 32438747504683) (lf 32438747504683)) (node (lf 12396716465226540220432) (lf 8486511192379956658252) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 140203907735759) (lf 7305604288900155785236) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10182836931262867980292) (lf 98967589650476) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557072917) (lf 9371765739143089799212) (lf 3557072917) (lf 3557072917)) (node (lf 999917328870719638) (lf 9371981935014948159574) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 69826438225983) (lf 8191147084731138834454) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 86322065875085) (lf 139652204838996) (lf 86322065875085) (lf 86322065875085)) (node (lf 139650796011678) (lf 8265123228703135580212) (lf 139650796011678) (lf 139650796011678)) (node (lf 140202833862863) (lf 909820591069544490) (lf 140202833862863) (lf 140202833862863)) (node (lf 3178789) (lf 8781442900588476366880) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3293535) (lf 909823888732012592) (lf 1089541)) (node (lf 56628003282983) (lf 8264979100320919928860) (lf 56628003282983) (lf 56628003282983)) (node (lf 129206375243971) (lf 8855392020763685584954) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129454243941) (lf 7969669056758351577100) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 385035) (lf 10470088732) (lf 385035) (lf 385035)) (node (lf 26941055131661) (lf 8633913988392851816488) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698602707) (lf 8265105231896812109908) (lf 14698602707) (lf 14698602707)) (node (lf 1657386792662138928) (lf 6494019607249497178132) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10256632915856606773254) (lf 117659824472116) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282282134) (lf 8412679162496524402732) (lf 12282282134) (lf 12282282134)) (node (lf 52232909840411) (lf 1053962167626055770) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 999881587628425238) (lf 3252619) (lf 3252619))) (node (node (lf 6375596055) (lf 126458870415456) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 8855473082258443518004) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018385) (lf 6272523563778688778248) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326251) (lf 972865486348484640) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074117765) (lf 3178857) (lf 909831585313407038) (lf 11074117765)) (node (lf 26940786663461) (lf 8265096193911231774748) (lf 26940786663461) (lf 26940786663461)) (node (lf 51132727140365) (lf 8634103149472806371386) (lf 51132727140365) (lf 51132727140365)) (node (lf 61030076604459) (lf 7453223273088327909388) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731789) (lf 131949449314311) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 8634040089182418419752) (lf 3288719403) (lf 3288719403)) (node (lf 117112149942421) (lf 1008922872817385556) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007699) (lf 909808493958610964) (lf 1007699) (lf 1007699))) (node (node (lf 32437673615379) (lf 126456051843126) (lf 32437673615379) (lf 32437673615379)) (node (lf 32439015923739) (lf 8043600170231632674868) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321755) (lf 9371981942711529554020) (lf 6510321755) (lf 6510321755)) (node (lf 3293453) (lf 7453277323980437848090) (lf 3293453) (lf 3293453))) (node (node (lf 6509830173) (lf 139653681234026) (lf 6509830173) (lf 6509830173)) (node (lf 125907840311491) (lf 9371783759039157452854) (lf 125907840311491) (lf 125907840311491)) (node (lf 7181475939) (lf 6493992579054663139336) (lf 7181475939) (lf 7181475939)) (node (lf 3506491) (lf 792723701350400036) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1188959098322862084) (lf 3408241) (lf 8781623067663315697738) (lf 1188959098322862084)) (node (lf 3288670217) (lf 8412724189696705167388) (lf 3288670217) (lf 3288670217)) (node (lf 7449731147) (lf 8486457149184428113996) (lf 7449731147) (lf 7449731147)) (node (lf 69826572574827) (lf 909804095912099852) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1204243) (lf 139648446742556) (lf 1204243) (lf 1204243)) (node (lf 91882494582086001678942224) (lf 9371981909726180720680) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 103367511432038939215151126) (lf 1144030862041350228) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800679) (lf 6493974572352735019030) (lf 8523800679) (lf 8523800679))) (node (node (lf 981886983952629915) (lf 117661435084876) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1564735) (lf 918833288083767348) (lf 1564735) (lf 1564735)) (node (lf 69825498701911) (lf 909801899371872264) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277079) (lf 8191327230915257237530) (lf 3277079) (lf 3277079))) (node (node (lf 11476967587) (lf 6715389547731715719196) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 8486466144289054965814) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731139018789) (lf 7453340364479616499720) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227975) (lf 8191264187117543702566) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 7453340386469849055280) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 7527091322972686172188) (lf 125905692598437) (lf 125905692598437)) (node (lf 118760544960648) (lf 7822338323837052616762) (lf 118760544960648) (lf 118760544960648)) (node (lf 65427854647335) (lf 6493920523659648335884) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 95118293049477) (lf 3375485) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 7895981175048344272936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 9371954907919625748556) (lf 1728595) (lf 1728595)) (node (lf 140203773452495) (lf 6125039689778361270292) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117108525670547) (lf 117659287601196) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 837764096744439852) (lf 1499191) (lf 1499191)) (node (lf 66526963769431) (lf 9372026971011221946454) (lf 66526963769431) (lf 66526963769431)) (node (lf 14093884496544365527102) (lf 7969849206241004863510) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10805813389) (lf 126458199326806) (lf 10805813389) (lf 10805813389)) (node (lf 4228259873) (lf 8855419039062914973748) (lf 4228259873) (lf 4228259873)) (node (lf 122610245099679) (lf 909823890007081008) (lf 122610245099679) (lf 122610245099679)) (node (lf 3162407) (lf 855771897110446112) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3408225) (lf 8191327243009885143088) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 837755300651417628) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 981897982156300482) (lf 8412679170193105797178) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 62129454243881) (lf 7010456379322219577356) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 647199) (lf 15033491552) (lf 647199) (lf 647199)) (node (lf 1351106279510458380) (lf 8265060171711282511912) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14698569875) (lf 963886876543598676) (lf 14698569875) (lf 14698569875)) (node (lf 16175186096) (lf 7969786154746709934100) (lf 16175186096) (lf 16175186096))) (node (node (lf 84023517546408279781031942) (lf 126455917625396) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8120623157) (lf 981879284820557868) (lf 8120623157) (lf 8120623157)) (node (lf 104576584825608357357895706) (lf 8486529217773582450784) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3482023) (lf 7010483408616565243930) (lf 3482023) (lf 3482023))) (node (node (lf 12819112095) (lf 139653010145376) (lf 12819112095) (lf 12819112095)) (node (lf 15235375299) (lf 9371999930721760002100) (lf 15235375299) (lf 15235375299)) (node (lf 12986944728738600517712) (lf 7969660047360073564168) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522861) (lf 972865487422292000) (lf 3522861) (lf 3522861)))) (node (node (node (lf 13221798021) (lf 3359083) (lf 972881980096708670) (lf 13221798021)) (node (lf 3288670247) (lf 8855392004271011168284) (lf 3288670247) (lf 3288670247)) (node (lf 112713499443340) (lf 8634112156672061128762) (lf 112713499443340) (lf 112713499443340)) (node (lf 13355992207350703931434) (lf 7453250294686092181516) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 3288473609) (lf 100066027552796) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 981877085797302312) (lf 3154468903) (lf 3154468903)) (node (lf 972894631594852500) (lf 8855464092651374805076) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 679987) (lf 999880487445594132) (lf 679987) (lf 679987))) (node (node (lf 85232590957989897477251082) (lf 139650191573046) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11585104749883086422042) (lf 8633895980591412068404) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321749) (lf 9372026978707803340900) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 7453340374375221149722) (lf 3244303) (lf 3244303))) (node (node (lf 88521290514576) (lf 6641584557038233780252) (lf 88521290514576) (lf 88521290514576)) (node (lf 13758931077) (lf 8486421108292781178934) (lf 13758931077) (lf 13758931077)) (node (lf 15504023779) (lf 738665112659066888) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 8191264186018032074788) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11342520453) (lf 3359091) (lf 999917871512141912) (lf 11342520453)) (node (lf 89464347790445215167578120) (lf 1008892086491807772) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 13893198023) (lf 9371900864724097204300) (lf 13893198023) (lf 13893198023)) (node (lf 69826438291535) (lf 972854491232206860) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5570256915) (lf 102265856147496) (lf 5570256915) (lf 5570256915)) (node (lf 132503030800529) (lf 1080956277599633448) (lf 132503030800529) (lf 132503030800529)) (node (lf 119311441748119) (lf 8412724221582542372950) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 720658409120333846) (lf 7986798647) (lf 7986798647))) (node (node (lf 18143888236565) (lf 126457528238156) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523341883) (lf 8412670159695316156468) (lf 8523341883) (lf 8523341883)) (node (lf 69825364451407) (lf 720652914045222924) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195163) (lf 7969732118148251156512) (lf 3195163) (lf 3195163))) (node (node (lf 15235113123) (lf 8043555121041219354652) (lf 15235113123) (lf 15235113123)) (node (lf 12027736550504854511622) (lf 8486484158687564480566) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 13134604255219358924836) (lf 7453367386077380771848) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3162443) (lf 7453277332776530870314) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597573) (lf 3342681) (lf 7453367408067613327408) (lf 1597573)) (node (lf 125906229502117) (lf 8412535038512355262492) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979623499) (lf 8633995063081749282874) (lf 58829979623499) (lf 58829979623499)) (node (lf 131407143526567) (lf 7453151215494289850380) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 918820095555379332) (lf 3473789) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 129205167038635) (lf 7822230227550390878248) (lf 129205167038635) (lf 129205167038635)) (node (lf 6107619411) (lf 8634112166567665778764) (lf 6107619411) (lf 6107619411)) (node (lf 1144046262788341966) (lf 7453205263087864905748) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 117110136348821) (lf 126455380754476) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691307031) (lf 8043735273822407524396) (lf 3691307031) (lf 3691307031)) (node (lf 123709622509781) (lf 8634085152666482901082) (lf 123709622509781) (lf 123709622509781)) (node (lf 17114579134) (lf 891795196571336726) (lf 17114579134) (lf 17114579134))) (node (node (lf 2214846491) (lf 139652339056726) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 8855446060660679245876) (lf 4765294659) (lf 4765294659)) (node (lf 140202699579551) (lf 909831586588475454) (lf 140202699579551) (lf 140202699579551)) (node (lf 3309863) (lf 8191237162221244547104) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483200005) (lf 3375461) (lf 882809987549134910) (lf 2483200005)) (node (lf 127004935774371) (lf 8265060165114212745244) (lf 127004935774371) (lf 127004935774371)) (node (lf 1053962173398212802) (lf 8412697184591615311930) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66527500738601) (lf 7969687071156861091852) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1302673) (lf 954857684640038923) (lf 1302673) (lf 1302673)) (node (lf 11611234469) (lf 8265096200508301541416) (lf 11611234469) (lf 11611234469)) (node (lf 51133264076869) (lf 8486484175180238897236) (lf 51133264076869) (lf 51133264076869)) (node (lf 958563) (lf 855765298430066708) (lf 958563) (lf 958563))) (node (node (lf 819742003734659206) (lf 139650057355316) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 991285) (lf 8855473077860397006892) (lf 991285) (lf 991285)) (node (lf 122610245066907) (lf 1035951067651424352) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227913) (lf 7969714100451206758426) (lf 3227913) (lf 3227913))) (node (node (lf 14966579355) (lf 15301804132) (lf 14966579355) (lf 14966579355)) (node (lf 55531042086981) (lf 7527109351664846848054) (lf 55531042086981) (lf 55531042086981)) (node (lf 123710025179297) (lf 7453178234893030866952) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309873) (lf 7969741127546529169444) (lf 3309873) (lf 3309873)))) (node (node (node (lf 319495) (lf 3539307) (lf 909835983359918150) (lf 319495)) (node (lf 7046766631) (lf 8634040082585348653084) (lf 7046766631) (lf 7046766631)) (node (lf 13758922892) (lf 8855491099955487916090) (lf 13758922892) (lf 13758922892)) (node (lf 129207851638955) (lf 7969786150348663422988) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5436219409) (lf 117658213859356) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 1008898683561574440) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721043) (lf 8855473099850629562452) (lf 52232775721043) (lf 52232775721043)) (node (lf 991349) (lf 8781623037976501747732) (lf 991349) (lf 991349))) (node (node (lf 120407060603027) (lf 123157785346106) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466155389082) (lf 8633913994989921583156) (lf 104466155389082) (lf 104466155389082)) (node (lf 6241820701) (lf 9371999958209550696550) (lf 6241820701) (lf 6241820701)) (node (lf 3178773) (lf 891797395594592282) (lf 3178773) (lf 3178773))) (node (node (lf 123156108116112) (lf 8043537106642709839900) (lf 123156108116112) (lf 123156108116112)) (node (lf 125908377247941) (lf 8265096208204882935862) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772475619) (lf 747672311913824264) (lf 15772475619) (lf 15772475619)) (node (lf 3522881) (lf 7453277330577507614758) (lf 3522881) (lf 3522881)))) (node (node (node (lf 221195) (lf 3506547) (lf 221195) (lf 221195)) (node (lf 97318121808009) (lf 8855464061865049227292) (lf 97318121808009) (lf 97318121808009)) (node (lf 16040714439) (lf 8265123241897275113548) (lf 16040714439) (lf 16040714439)) (node (lf 110621361578709332567638062) (lf 972854492306014220) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10403111059) (lf 119858042454056) (lf 10403111059) (lf 10403111059)) (node (lf 131953275011216) (lf 8264952087519248678956) (lf 131953275011216) (lf 131953275011216)) (node (lf 122609976631495) (lf 9371954913417183887446) (lf 122609976631495) (lf 122609976631495)) (node (lf 13872496543863466164312) (lf 8781370837496880168982) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 51129505521677) (lf 117661971955796) (lf 51129505521677) (lf 51129505521677)) (node (lf 96114251522628260181950494) (lf 954862085102796852) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 105785658223678075989245982) (lf 76974069186572) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3375389) (lf 747685506053357600) (lf 3375389) (lf 3375389))) (node (node (lf 55528894275619) (lf 9371720694350722990108) (lf 55528894275619) (lf 55528894275619)) (node (lf 14430101703) (lf 1008906380142968886) (lf 14430101703) (lf 14430101703)) (node (lf 125909249589412) (lf 8191264170624869285896) (lf 125909249589412) (lf 125909249589412)) (node (lf 3375437) (lf 855777394668585002) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 548869) (lf 3211601) (lf 909820588586516522) (lf 548869)) (node (lf 88255274378863047984037892) (lf 8264952078723155656732) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14564253893) (lf 9371972910223507357750) (lf 14564253893) (lf 14564253893)) (node (lf 61029942616135) (lf 972852293282758664) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 42334217805837) (lf 3424633) (lf 42334217805837) (lf 42334217805837)) (node (lf 96768366002312) (lf 1035913684256079900) (lf 96768366002312) (lf 96768366002312)) (node (lf 62128917192721) (lf 981896877006602316) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192090831) (lf 675621314945531924) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 46731190509587) (lf 131952670539816) (lf 46731190509587) (lf 46731190509587)) (node (lf 1482805) (lf 7822239236948668891180) (lf 1482805) (lf 1482805)) (node (lf 999917878962176150) (lf 8634112172065223917654) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 1007709) (lf 7453277321781414592534) (lf 1007709) (lf 1007709))) (node (node (lf 88521223397525) (lf 128657088397396) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015844192414) (lf 8634040095779488186420) (lf 105015844192414) (lf 105015844192414)) (node (lf 123710025162959) (lf 87969185464352) (lf 123710025162959) (lf 123710025162959)) (node (lf 3211553) (lf 7969786161343779700768) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1597587) (lf 3539291) (lf 909823887121399856) (lf 1597587)) (node (lf 8412526037914533249156) (lf 9371765730346996776988) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 120410416455883) (lf 8265096210403906191418) (lf 120410416455883) (lf 120410416455883)) (node (lf 127008761233574) (lf 8781316788803793485836) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 385041) (lf 3408255) (lf 385041) (lf 385041)) (node (lf 128655344099490) (lf 7896044225443127574568) (lf 128655344099490) (lf 128655344099490)) (node (lf 14698586323) (lf 1080976068808933452) (lf 14698586323) (lf 14698586323)) (node (lf 62129856716849) (lf 7453223277486374420500) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822230220957683957892) (lf 102266661453876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015642742935) (lf 8855392013067104190508) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 9371972930014716657754) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 82470352060438) (lf 3195139) (lf 3195139))) (node (node (lf 4228112411) (lf 14630715482) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 1026919679140855860) (lf 13624713411) (lf 13624713411)) (node (lf 9371954918370892693662) (lf 5682227753418909384712) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3244331) (lf 8191264183819008819232) (lf 3244331) (lf 3244331)))) (node (node (node (lf 11074084997) (lf 3539301) (lf 909831583702794302) (lf 11074084997)) (node (lf 1035927981128999046) (lf 918820093944234012) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 42336231399437) (lf 8855446063959214129210) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196226605860044840) (lf 7453205258689818394636) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 113260302041222) (lf 1080981567373705302) (lf 113260302041222) (lf 113260302041222)) (node (lf 11879686285) (lf 8043744278822639026216) (lf 11879686285) (lf 11879686285)) (node (lf 102762974726248130400518164) (lf 8486511196778003169364) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 974931) (lf 891794095449096212) (lf 974931) (lf 974931))) (node (node (lf 1269787) (lf 119858981978166) (lf 1269787) (lf 1269787)) (node (lf 34638576115755) (lf 1144008871808794668) (lf 34638576115755) (lf 34638576115755)) (node (lf 122060489179290) (lf 8634112179761805312100) (lf 122060489179290) (lf 122060489179290)) (node (lf 3195149) (lf 6494019610548032061466) (lf 3195149) (lf 3195149))) (node (node (lf 1318945) (lf 139653412798566) (lf 1318945) (lf 1318945)) (node (lf 14295802051) (lf 8486340043499488362550) (lf 14295802051) (lf 14295802051)) (node (lf 15101264032) (lf 720650714149552136) (lf 15101264032) (lf 15101264032)) (node (lf 3359035) (lf 7231916400593078714404) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1630343) (lf 3309935) (lf 111057654382666) (lf 1630343)) (node (lf 2751766537) (lf 8855419025868775440412) (lf 2751766537) (lf 2751766537)) (node (lf 7449747535) (lf 8043735291414593568844) (lf 7449747535) (lf 7449747535)) (node (lf 1071985919098699946) (lf 855760901994168332) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11879456905) (lf 128653330300956) (lf 11879456905) (lf 11879456905)) (node (lf 3288702993) (lf 8634112146776456478760) (lf 3288702993) (lf 3288702993)) (node (lf 65427317907527) (lf 9371999948313946046548) (lf 65427317907527) (lf 65427317907527)) (node (lf 8121147495) (lf 7453178242589612261398) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073868947) (lf 12483231802) (lf 120409073868947) (lf 120409073868947)) (node (lf 1482909) (lf 8486421107193269551156) (lf 1482909) (lf 1482909)) (node (lf 69825498701915) (lf 9372026982006338224234) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162391) (lf 8781559990880253329434) (lf 3162391) (lf 3162391))) (node (node (lf 3422871587) (lf 8855193845887406506012) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 9371900852629469298742) (lf 1630279) (lf 1630279)) (node (lf 8634112179769926238370) (lf 7969786148149640167432) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3227973) (lf 7453376409769309945894) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286739) (lf 3375445) (lf 8781559999676346351658) (lf 286739)) (node (lf 125905424130211) (lf 810733702887145500) (lf 125905424130211) (lf 125905424130211)) (node (lf 14497136836) (lf 1053942376416755766) (lf 14497136836) (lf 14497136836)) (node (lf 57731273252903) (lf 6051198665889813790732) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 112709673787525) (lf 3539321) (lf 112709673787525) (lf 112709673787525)) (node (lf 58827026571307) (lf 1080949680529866780) (lf 58827026571307) (lf 58827026571307)) (node (lf 101553901350691461298487312) (lf 8634085144969901506636) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 140203773485287) (lf 7453178241490100633620) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 10182981046450943836164) (lf 100067101294636) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11363716796102272647188) (lf 7822257251347178405932) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1777753) (lf 8855491115348650704982) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529118) (lf 792716004769005590) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10537361549) (lf 119861129461846) (lf 10537361549) (lf 10537361549)) (node (lf 1144019321196298398) (lf 8412697181293080428596) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 140202833862815) (lf 909820591472197674) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195173) (lf 7453340377673756033056) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3318163) (lf 8781560002974881234992) (lf 872488965)) (node (lf 56628540203047) (lf 8412553052910864777244) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314784459) (lf 954865383637680186) (lf 129207314784459) (lf 129207314784459)) (node (lf 66527500755045) (lf 675616916899020812) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 253959) (lf 12080701492) (lf 253959) (lf 253959)) (node (lf 24741897609229) (lf 837761897721184296) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134467) (lf 8412679184486756958292) (lf 14430134467) (lf 14430134467)) (node (lf 1657386792661942320) (lf 7453250299084138692628) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10256777031044682629126) (lf 119858847760436) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 104465886920854) (lf 8486466138791496826924) (lf 104465886920854) (lf 104465886920854)) (node (lf 50033349713947) (lf 9371999951612480929882) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293443) (lf 6125039693076896153626) (lf 3293443) (lf 3293443))) (node (node (lf 6375858207) (lf 128657893703776) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 1035926878395613236) (lf 14161600707) (lf 14161600707)) (node (lf 53332690018337) (lf 6493884492663606050824) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375405) (lf 87967910199328) (lf 3375405) (lf 3375405)))) (node (node (node (lf 13221601413) (lf 3228009) (lf 972881979022901310) (lf 13221601413)) (node (lf 2751782949) (lf 8412670146501176623132) (lf 2751782949) (lf 2751782949)) (node (lf 12249052438445024641036) (lf 8855464078357723643962) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 58830516477995) (lf 7969732107153134878732) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288473613) (lf 92369446043676) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 8855401018067335692328) (lf 3288719399) (lf 3288719399)) (node (lf 119311307415701) (lf 9371954912317672259668) (lf 119311307415701) (lf 119311307415701)) (node (lf 1007667) (lf 7969903248337021779988) (lf 1007667) (lf 1007667))) (node (node (lf 50031738740763) (lf 128655075131446) (lf 50031738740763) (lf 50031738740763)) (node (lf 11585104751532957909034) (lf 8264961099116549947444) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241869909) (lf 1053967665184194660) (lf 6241869909) (lf 6241869909)) (node (lf 3326221) (lf 7969786158045244817434) (lf 3326221) (lf 3326221))) (node (node (lf 10625756950164884652048) (lf 16107110512) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125908377182403) (lf 7822338321638029361206) (lf 125908377182403) (lf 125908377182403)) (node (lf 7181492323) (lf 7231862342004387381256) (lf 7181492323) (lf 7181492323)) (node (lf 3522875) (lf 7453340379872779288612) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9740061023700435124228) (lf 3441009) (lf 999917870841004112) (lf 9740061023700435124228)) (node (lf 7046832169) (lf 8486511165991677591580) (lf 7046832169) (lf 7046832169)) (node (lf 6375989319) (lf 8634031101774372962380) (lf 6375989319) (lf 6375989319)) (node (lf 69826572574823) (lf 8191264172823892541452) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1543675923) (lf 94569274638376) (lf 1543675923) (lf 1543675923)) (node (lf 97318390276241) (lf 8855491090059883266088) (lf 97318390276241) (lf 97318390276241)) (node (lf 103367511432038939215052822) (lf 8486484176279750525014) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8523800663) (lf 7010483406417541988374) (lf 8523800663) (lf 8523800663))) (node (node (lf 981886983818403986) (lf 119860458373196) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4228341815) (lf 7896161325630509187124) (lf 4228341815) (lf 4228341815)) (node (lf 53332690001951) (lf 909801899774525448) (lf 53332690001951) (lf 53332690001951)) (node (lf 3293463) (lf 972862188887408666) (lf 3293463) (lf 3293463))) (node (node (lf 15235063971) (lf 6862963500321660567580) (lf 15235063971) (lf 15235063971)) (node (lf 12027664488512300269574) (lf 8855401025763917086774) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 13134604255219359170628) (lf 8191210127429340741640) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3260743) (lf 909818391173873702) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 7969849220534656024624) (lf 1106053)) (node (lf 99517145063557) (lf 7822239228152575868956) (lf 99517145063557) (lf 99517145063557)) (node (lf 14497136776) (lf 8043699252721969889338) (lf 14497136776) (lf 14497136776)) (node (lf 108203214782563847118798886) (lf 7010429357724455305228) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112710479093893) (lf 3391869) (lf 112710479093893) (lf 112710479093893)) (node (lf 90068884532267570048622602) (lf 8412490009113151242280) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5839167571) (lf 8486529206778466173004) (lf 5839167571) (lf 5839167571)) (node (lf 1144046262788374758) (lf 6493974571253223391252) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 117110136283283) (lf 119858310889516) (lf 117110136283283) (lf 117110136283283)) (node (lf 3691405351) (lf 9371783753541599313964) (lf 3691405351) (lf 3691405351)) (node (lf 66526963769429) (lf 1144031961552978006) (lf 66526963769429) (lf 66526963769429)) (node (lf 140203773386943) (lf 8191210135125922136086) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10537312397) (lf 128657222615126) (lf 10537312397) (lf 10537312397)) (node (lf 401441) (lf 981883682867068980) (lf 401441) (lf 401441)) (node (lf 140202699612367) (lf 972874284387729456) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211559) (lf 8781505950983259668512) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3440993) (lf 972874283515314224) (lf 1409392645)) (node (lf 88859811120685952419553286) (lf 9371783744745506291740) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1053955576194228418) (lf 8855401027962940342330) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 66527500754985) (lf 7305604284502109274124) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 647215) (lf 15435874315) (lf 647215) (lf 647215)) (node (lf 1351104630041640972) (lf 918826691014000680) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8043744303020015894674) (lf 9371909876321398472788) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175186096) (lf 792714905257377812) (lf 16175186096) (lf 16175186096))) (node (node (lf 100615985488019) (lf 128654940913716) (lf 100615985488019) (lf 100615985488019)) (node (lf 450601) (lf 8486529189186280128556) (lf 450601) (lf 450601)) (node (lf 104576584816600607743361050) (lf 1026943868396666976) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3514795) (lf 7305631313796454940698) (lf 3514795) (lf 3514795))) (node (node (lf 14966595743) (lf 126459138850916) (lf 14966595743) (lf 14966595743)) (node (lf 1613893) (lf 1080962874669400116) (lf 1613893) (lf 1613893)) (node (lf 12986944728738600517664) (lf 7453160220494521352200) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3178801) (lf 1071944679627227168) (lf 3178801) (lf 3178801)))) (node (node (node (lf 7231862348606289805445) (lf 3391851) (lf 999906875724660804) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 954848890963263516) (lf 26940786663433) (lf 26940786663433)) (node (lf 112713499443340) (lf 8855473085556978401338) (lf 112713499443340) (lf 112713499443340)) (node (lf 131407411962059) (lf 7969759128750899150860) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957257) (lf 102265050841116) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 8412724196293774934056) (lf 4228243499) (lf 4228243499)) (node (lf 117112082825364) (lf 1026937271326900308) (lf 117112082825364) (lf 117112082825364)) (node (lf 111830139851395718072385586) (lf 81370840432660) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590957988797898440714) (lf 116560715481146) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12819325099) (lf 9371765743541136310324) (lf 12819325099) (lf 12819325099)) (node (lf 6510321741) (lf 1144039658134372452) (lf 6510321741) (lf 6510321741)) (node (lf 3260687) (lf 7969849208440028119066) (lf 3260687) (lf 3260687))) (node (node (lf 123156108132508) (lf 7527028272577902870556) (lf 123156108132508) (lf 123156108132508)) (node (lf 15369674949) (lf 8633995060882726027318) (lf 15369674949) (lf 15369674949)) (node (lf 15772459235) (lf 6494001586253917896712) (lf 15772459235) (lf 15772459235)) (node (lf 3375425) (lf 909817291662245924) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11342585993) (lf 3391859) (lf 8781650096957661364312) (lf 11342585993)) (node (lf 97318121824421) (lf 9371954881531346681884) (lf 97318121824421) (lf 97318121824421)) (node (lf 14966972619) (lf 8265105227498765598796) (lf 14966972619) (lf 14966972619)) (node (lf 110621361578709332567834702) (lf 76972793921548) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10134659219) (lf 112161460944936) (lf 10134659219) (lf 10134659219)) (node (lf 97318323159184) (lf 9372026945722454507560) (lf 97318323159184) (lf 97318323159184)) (node (lf 122610110881991) (lf 8486511197877514797142) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147497) (lf 7969714098252183502870) (lf 8121147497) (lf 8121147497))) (node (node (lf 18143888236557) (lf 131955086458956) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523341879) (lf 8486457135990288580660) (lf 8523341879) (lf 8523341879)) (node (lf 105784551419033653416149022) (lf 720652914447876108) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244315) (lf 738678306798600224) (lf 3244315) (lf 3244315))) (node (node (lf 1017906985415508131) (lf 8412490002516081475612) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 98531217821735768159698950) (lf 981884782378696758) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 125909316706469) (lf 7453376393276635529224) (lf 125909316706469) (lf 125909316706469)) (node (lf 3195211) (lf 7969786166841337839658) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1204359) (lf 3359067) (lf 8781532981377116962864) (lf 1204359)) (node (lf 125905692565637) (lf 8486322014807327686684) (lf 125905692565637) (lf 125905692565637)) (node (lf 99739700883462732043010058) (lf 8855355991966666555450) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 127008828350631) (lf 666609716033650700) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 918828891648401540) (lf 3506557) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102266125508770) (lf 8043591156435308150824) (lf 102266125508770) (lf 102266125508770)) (node (lf 5839151171) (lf 8855473095452583051340) (lf 5839151171) (lf 5839151171)) (node (lf 1144045712696983758) (lf 720657309608706068) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 117110136283269) (lf 131952938975276) (lf 117110136283269) (lf 117110136283269)) (node (lf 7986405415) (lf 8265096202707324796972) (lf 7986405415) (lf 7986405415)) (node (lf 14564384981) (lf 1008926171352268890) (lf 14564384981) (lf 14564384981)) (node (lf 140203706269886) (lf 909809593470238742) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 2214846487) (lf 123159932829786) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 1008905280631341108) (lf 5033730115) (lf 5033730115)) (node (lf 9371954918371161194702) (lf 1071961172771455038) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3326247) (lf 7453376406470775062560) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3391845) (lf 7453376422963449479230) (lf 4630683653)) (node (lf 127005875314855) (lf 8412634117704157593628) (lf 127005875314855) (lf 127005875314855)) (node (lf 1679437) (lf 8634058113476532584506) (lf 1679437) (lf 1679437)) (node (lf 66528037642281) (lf 6125039685380314759180) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1695889) (lf 1035927976698888199) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 8486457129393218813992) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 8855419056655101018196) (lf 48933972254741) (lf 48933972254741)) (node (lf 958547) (lf 7969849205141493235732) (lf 958547) (lf 958547))) (node (node (lf 963857191810515078) (lf 102266795671606) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8120606761) (lf 1035922480349102124) (lf 8120606761) (lf 8120606761)) (node (lf 122610245001371) (lf 9371981940512506298464) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260681) (lf 8191075029336124031002) (lf 3260681) (lf 3260681))) (node (node (lf 12819095703) (lf 139653278580836) (lf 12819095703) (lf 12819095703)) (node (lf 55531042021381) (lf 7822257256844736544822) (lf 55531042021381) (lf 55531042021381)) (node (lf 15101313240) (lf 7969687068957837836296) (lf 15101313240) (lf 15101313240)) (node (lf 3326257) (lf 747687705076613156) (lf 3326257) (lf 3326257)))) (node (node (node (lf 581639) (lf 3162479) (lf 108858631127110) (lf 581639)) (node (lf 57727112241161) (lf 8855401011470265925660) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 1053944575440011322) (lf 1695823) (lf 1695823)) (node (lf 130857656139978) (lf 792710507210866700) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 9731940489) (lf 119857237147676) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 8486529186987256873000) (lf 7449600047) (lf 7449600047)) (node (lf 52232775721031) (lf 1035944470581657684) (lf 52232775721031) (lf 52232775721031)) (node (lf 958565) (lf 999880488116797460) (lf 958565) (lf 958565))) (node (node (lf 120409073885339) (lf 125356808634426) (lf 120409073885339) (lf 120409073885339)) (node (lf 1532085) (lf 837768494790950964) (lf 1532085) (lf 1532085)) (node (lf 6241755165) (lf 1080990362460094566) (lf 6241755165) (lf 6241755165)) (node (lf 3195157) (lf 909811792493494298) (lf 3195157) (lf 3195157))) (node (node (lf 1335331) (lf 8264898035527627112476) (lf 1335331) (lf 1335331)) (node (lf 117111747289221) (lf 8412670160794827784246) (lf 117111747289221) (lf 117111747289221)) (node (lf 15504007363) (lf 6494019600652427411464) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 7969786164642314584102) (lf 3547567) (lf 3547567)))) (node (node (node (lf 352267) (lf 3539315) (lf 352267) (lf 352267)) (node (lf 792726454291169416) (lf 1026906485001322524) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16040845519) (lf 8412697194487219961932) (lf 16040845519) (lf 16040845519)) (node (lf 110621361578709332299202606) (lf 6493929535256949604372) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14161207443) (lf 123156577386536) (lf 14161207443) (lf 14161207443)) (node (lf 131953274978448) (lf 8412526040109193527340) (lf 131953274978448) (lf 131953274978448)) (node (lf 122609976631447) (lf 8486529212276024311894) (lf 122609976631447) (lf 122609976631447)) (node (lf 1040507) (lf 7453223278585886048278) (lf 1040507) (lf 1040507))) (node (node (lf 10478164982626875818004) (lf 119860995244116) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 105015911309471) (lf 9371900851529957670964) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025195735) (lf 972858891627593748) (lf 123710025195735) (lf 123710025195735)) (node (lf 3391773) (lf 7453250305681208459296) (lf 3391773) (lf 3391773))) (node (node (lf 55528357437477) (lf 6715425576528734748700) (lf 55528357437477) (lf 55528357437477)) (node (lf 15503843527) (lf 8486529194683838267446) (lf 15503843527) (lf 15503843527)) (node (lf 125909249589412) (lf 909801898499457032) (lf 125909249589412) (lf 125909249589412)) (node (lf 3440973) (lf 8781505956480817807402) (lf 3440973) (lf 3440973)))))))
set_option maxRecDepth 524288 in
private def p43692 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b2903c6a70919481612583150485480e3f48738a403449c3f55145a28a02e28ffc2d5221947f62af90a08fef224c3fb51fb863208e2037c05901721d44448873900de001488751f985e6031a8fbc70d0af9451e05c9147025d47d6193838ea3e7019406351e7834e01f48f351f18b56122a8f7c04d014547b618c910ca3d716ac24851e98646446a8f3c0f3064645ca8f2c29b001e05428f1c02f0119478603791dfa2ee1e9a8e7c0d508d2473a8adc46100b2456a8eec05907e1476e05c875111222014246406d80b2001c036475b8eb602e28ecc04f0135475e02c812ea3ab0e9c21e51d38b6242b28e8d1771011473e138872d80b21cb2399c4e908de1ccc1fa51cd8ea202e28e5c05900e5443e887823290ef226443b86d6a3930164128803300d5441e8838072a38f016403651c580b200d403651c38b6212428e0c0bd0e1a19fc8dfc6a105fd446e02c9151105e1e74118800f000a446a8a8c0590e821dbc8a85145a28a08da3e9c8650fa546f615482f6a37703cc0d2807f06960c8c0a891ab237345243bb5121802a02e48908726a36f20bc3d551b580c6070427c813e8fcf22043f347f38faa1fca8b1d163017146ce3a980b8a15b02e424890ad0ea11d7e018805901a605d4036875f021946c607182f6a35f02f417b51ada2ee1d228d5c0f302590a4e1a58292a353153424e85630a65469e03f82928f9322643e451a5a2921e228d1c8650f511d3e40687d50e9d468614a919f811246763d5882f0e99466e07182c505ed466607182c522d11cc6398880ca32f07c41535195926e261c08588e6a3271c244428899112d464605e80c12299463e29085c08e6f1cdc40a4821913220828c6d1490f4d221e44488868eb31d6405c4819903220ec4554811913220428c5c33316051c4e377856d0e2546260dd838ea30f038489e48a3914a228c877475f8ebe224c39d407981ca01e259acb350ae62cca8c2c30d0409460e23f85a4a27f037c89f5181817a44128bfc29522fb02e489087a48f4722443d1517b91021e628bcc78922ef220439e517580ba44b612b912ca2e7016c05c914702691f1e45287c68f731e943dc82ec8e8f224c3a35109a2120bb2850c6d70e12428443a5171a2da1c4a8b7c6dd21de45b638490a1114545ae844883ca2d3013404d515d80fe01740f2915d052a1e5c8b3c8930f4945168a28798a2cb01748ae51638ea222443a2513f8086026a3cac66d16791cce3f9873181721ccc3ad47258f2a1e7439287310e721fc489f47ed8eaa02e2396c0b90ea21d54392872d0e721fb489fd13f00dd458644087eca2bf1e7441787f0a2bb0794119515b87420fc28acc19103a9455e1d084e907ed455602d802f019644da8a9c05b01aa09b405c87510eaa1c9439687390ed64546035800302591ee644987b8a29f06d41c5514d808a01e28a5d1470171450e8a180b8a29322043b551478ed645164408754a2871d5c8a0d0cb02591ef639887bca27f001c1f8513d8322441289dc937127219b449e476791221d9a394c05b0e5144e602d803301a644de03591078172441c39c513590ca1de2899c1bb0715445e88b8794a26305cc0ea512f834a04b2896c03100d544ae4488794a253018403c512791261dd2892c0bd07151fa644887e8a24702e43ba912191261d4a394c0f301721d443a987550e4a1ca439687850eea1dac0e781530ac604ba88fc0f702794476396873d00e51db63b688650f35446e096806b22331d9c88bc8910e714456449875ea2271cc43ce5111914e215e44c8856a21f1e7405c87310eb102be05980af221b0794118510b81fa05c2884c0b90f6e441e4488750a20b012c04d510380ca07ac121510180ca07ac12250ff915221c635687358e6a21c287ec6e50e22422e84586fca1f711ec2d450f98d121c6a87bc3d109a143d60f986da8e6f1cdc44650f381221172878c14b02fd43be37290e4a1db070c1c550e78e1216e48738896a1d7430c01550e98de21c4a873c8991069439637f871290f321e436b48139112204a871c82510761f32870c80f103f229440f50df81d20bda275c4eb101e205e4528816a1bb1b6c86dc025004e179a86cc1f505411f8e1e080150fc6224439150d7885e114a86ac8a3114a21aa41bc887111220da15ec1ed057a0a7a869c50309fa040a868c06101ce09f403c50ab875a42aa64cc475075a10f264bcc97193218b431c8ca09933329c3178c9e992f326c64c8633192d433e23d81c10a061682866c7ef219721943b650c9818600aa863c6df0bea431638488411112226a861c1ef0db5430623b843ca17f039485ec1b303a942ee35990b988fe031a85bc0fb096d42d636c8506a167159c2dc4829912220a20eec0f70245075e0ee80bd03ad42c607482fca15f1fa4856c891100942ae23a84348b470864300459f8b4603142cf50a98442084401550a78aa21c0c20e90a58a62428e384881f2143229444a509f83e20a7a84ec885107f226441f509b8e06154484cc2b3212f1c243d98873113942560dc909383760caa848c7030aa2107429b508f8c4241fa846c54d0a65422e4419089914a228a843c10102d533e68438ccb0a2633e2843c5150a2e32ca842c4a9095600aa841c2e90d614206382830506de0d3a83fc1f1049141f62a687030ac61274298507b85d20aca37ec6dd0df9) (q (ReplayFast.packedGroup 6 0x67c89c508d80f64552452c2d724591f4602e87d0852701fc14948a188ca470a44fc47323ed227616d91e6913711ac8ab475f81e21d7a44cc6ff22dd22560cf92189127067c8eb489188c64772444c07b23c5220616a915c90f31bfc87e48738dfe43a2035c05900d501c602c80708cab1c0432a46538e02194a328c7010ca114e638185388a6b1c0c29a45318e0614c22f9c6df0be5054603e815084630174118408d80f6023214cc07f05310a5603f829482a701f40a9415980fa05621f9c05f07e50fc602f83f0811301ec0444421810210821f7c05f07dd0fde02f83f687eb017c1fa415580fa055211ac05d046908e602e823884670174119423780ba08da09ac05b026904be02d812e8263016c098413380b604ca096c05b0259107e040841e811701ec045430f8dc60c3a263c6e1098d131637084c489871b84261429b80fe0a6a211c08108451c3e37f870e869f1c141a745378e0614da299c7030a6521a6381908c86ab1c141aa43538e0a0d4a1a8c70506a1130637084c08e231bfc38847158dfe1c5214bc07f052d055e03e81568beb1b7c2fa45ef8dbe17ba2f8c6df0be1219e031914c90cb222443c48419112210242fc89911291ec644c87b08eff22643bf472b91021caa427c881109d1e4644087908ec322043b0483b91224732391c8910e451fd6448885e8fbf22443fa47dd8fbe1f723e7c7df0f9d1f0e3ef87c28f6b1f7c3da47838fbe1e0a41cc83b1071209641d8824902b20ec40a48039076200a3c0c83b0f010e8e43983a290b721cc42d484b90e6212a400c8731001210e43988428e5f22943974855914a2152424c8a510911f563ea886890a71f5442948318faa20c240ec7d5103920363ea880c905f20bc4334851905e21423c9c82f0f2520ae432882a9037219440d47c590ca1f123c5c8650f151c9e44987268fcb224c3f2478f91261e3a384c8a10e11225e44f8708912b225c384487f912a1c2243ec89d0e1121ee44d87088daf21fc36b487590fa1b5a3f0c87b0dad1cbe43a86d687471f841d140158e5e0052395c72b00291c9e39380148e471c8c00a51ff80ba47fa897c0f300b644ba919c0df008644a28d4c70323511c4e37f871280f3018403c508f80ca423a121c065048509260328248848b0194122424780ca091a09ec0630279050e0318142828b018c0a2414180c6050209fc063027d41fe032907ea3db064492351a19fde467e3548fe8a21b01843b5c45f018d02e63b580b91fc6443491b9014a21b3fec0f28f5500fa4054167911f1d76492473180cf055a00dc0bc91a08f67037482340b98ed6490c05c87b3221a44f48cf923300fa0b441a581e5053648e412b91eca4730b446e292411b61467e03e82d11fb637647bd8e53069603540bb802f055a467a886d10d244147861548307050e088a886d11f05a201fc8868e8f1e8a36f471c803103ca035412b82ad23c20a52886c07f223e0b440d3834b2472079414d87a711024432925cdb302f236c291cc07f1ca63aa415680f102f20a5c3bc8150a23f06cc88ec063223d02e692180b90f673d347ee87539fea01f41a582db03ca1d4a05cc0b924411e962f1802a8f3321cc3d940b9a4861dac92580b88ea70a6c3d388810f311cf602c911d0f4d02e691c913d03ca017403f82d100c6069c1a5829b0f4a224c3a9873d249a03dc09e81c1072a3e9c05c8fa4a25b0e546e2473d85a201fc0f2834b05361e9c440873d00ba03c491681751b8a0354896524d872a3a72925d2490ed5443616887998f32017418c921f221945d606a9174a49306cc0ca9246a3c301748f0524781c20752921c76b07223d349218fdca48b018c0d9813ca4873fd416d81e5243a018c0d990bf027a05cc076922ca483033c15681770f5548fe07680f7245a48f691e817702ea387291ece4702f23a723d5c07f06960a6c3d5882f0e9a48b40018088a3db1e9c440879900ba0b448f6523b82e642fa916c07f034e0d2c9168150a4730e547bd51e58b623fb23bac07f0f161e1c43288930f521dd48f2519fa33e0a5a3b5c76b1fc640547aa8ffb22823c4a91bc3971f1d450607981a5059e017418e8255221a45043cd52358552461a3b5c3911e9a3f747fa8f0700fa0d2c16d81e505361e9c440876b235548ce1ca8f7e8f3b48cc773832303560b443ce913d872a3ce23cec1e500fe017406f8255221a1e743cc882f11021dbc3d3812d052a03bc154913d1d1d48ce0f2807f05a20d2c14d87a711021e6402e82d12436095488651ab834e017419191aa80e70354039516980fe0a6c14b81e3055245a47dd52318b7a075a202c067080948be0db85a8a44f095c913522d8ef20a6a915c4ad0a91468e342871e8ef3468c3bc522987223f72913c0d52235487e12a921ea44b0694911c31d223548861c88ff48fa30b6c0d3834b221a0df43cc88810fa1487e12d8de4a43b0e441c98f82a4370c6418d8f008ff71f543fd50d1808e43423b9c8910ee54866077812ca42f009c1f252158b5e2ff2909c1b3018d484601483e4a41f07ac112520d88021422905c0e704f60bfa8bed17d053548268f581da8a5f14bc29590a0a3f701748fd40b981ba119405c47578eae02e28ddc05d2375458e8b1808c94270ddc509520588fa031a3aac0e7018d1d4602c80b900b21d443aa889111021ce43b5806b240a) (ReplayFast.packedGroup 6 0x16cc8e59179a2f2073a948c7170d394a3e8a4928d863a44ba8f1c2af23c54a2e225808aa33b0ab48ce519f9e8a467c7ed52898b66073a939c03124e54a06940846300ce4082939c0d705aa49cc035527ba4f6118c0339002a50f49cc8e55285a1860892941c5af09c2073c8d2812ea50311943b581c3205549fe2748134a4fb1824307902f240a408293dc4650ed6070c80552798f9e1b5a057c397015d46e62b58565025e46e40a9527788ca380438b8dfca4eb0c541c352718cca175c2f28228815f467c12a80aea3bb0e9420240afa33e079416680af01aa49c493a8e47055a00bc8ee5275a4e202bc8cf80b901aa0794166927523961ce489587a304620a5418a82ad223e499a93ac1b5059a45d4939c73924df0794937517581aa45d4035802f1c3949c680a80af01aa467c0f282cd017248dc77981bf23961ce4937d12b0f4648661189219053549b60cb809aa4d31c5c2d4477982a21de414d5263a18608a292bc3330219492e38b838aa4731ecc3d347b9818e117c23f8759035237f2057c0af01ba033c3dc8e6ca23b183c6fac39d07e11ee605780dd1f4a467c3dc91cd03ca0b346e882ab052a1e9c8bd8231062a37d46d9911f24ad37d63ce8dd08f73473491c43eda46e3c7a057d19f03ca0b3405c80af07da391c15682950f4e46dc8bd874d04620c543dc92371de606fc88e47b99c8e48f492c8e9c87db079402e82cd00fe1ee46d882ad11020a5430187a7236e45248bd874d04620c54925911f1b6e0694079812f0eb2136c1f6845f1bee10141cd83a5002a00ec6fa524b9b62492c92c8db2a4bf1f7438447b9a4c649a41568e7124be1ee2935c33d127149a60f282cd052a1e9c8bd925d062a08c2933d2371c55499601b81790111498e0729261836a075292fc6a91cd949760da8363070d496601b8088815f02e405792591b8a49740cb913ea4bb065c1b280df00960274094925b87a2114a92cc1b523d9495e91b8db6815f467c0f280b9202a371405782c9055244fc3dcc3670f71462e1e985f88f731ae449c833d139d0b2616687b9052902be06f82c9227e0d8c1b3925705d201840f2805d059a01fc14a876b0f4e46dc3ac917b015e06a418a8fa707121c5c331918a85933a743ce82c91ee5495e0df9255a46e3bca929d17b101149460ca809aa4870aa4921524fa18a17ca926c33d1395490e0ca913ea483183c1fa5239850248ca91bc31d245b47fc3b6912ea45306540ea52218ece44ba90cc315068a0e1a8fbc81f0aca14c28efc1e30066477614a91df00d5467e8cf91dca3c700e40f1919d8112467414a51dd872e3dea8d0c2a902e644fa886d10d03863fb42328fe8a33f0b3405c90151ca60ab4067919f23ba092c07291c31d5205e401b80890e8a1e8c14a81e31f76011c894519f9ca6033c15682cd233e3aa40bc803701121d343de91a105d9467e729919f1bb200bc8f18fbb019e0ab40da82cd243202ec7f4908d1e0203dc09f91f701ee01440eb81dd094a147486186db09a20eac015508d805e069484691cf08ca119c18a8fed1fe2487638b838ca43300bc0ea91f782e602248ae8748a33f033c15681b5059a03947f781d502e647dc3d18295000a02243a687bd233d47de06787b7233f467c17651e7a23201aa8f1c0cf055a0b3401c81e3052a1e9c8db917722921e443a68205011205cc199912f00d63c0485f8dd8a3bb09b46ec51d787560ea436d51cf80d6446489751cd832a013407082c90135455e2c48718a02b02e43a9c1950ea51e7616682ab007a19d23a9c1b5248d19d60f1830d052a15d610287910f4d02e605c831522ae01743a9879d202a3d347fa8d931b2a396c16b834b034e01f40f2829b0f4e1ea48b391b722f644d43e9874d04720df437691cd1f0605dc0668155114a46cc2ba80030cea1c3c04588a70aa2217a8e6d01503ca470475882d706960c5414d87a722f608c4125921f238703940229128a38305e48b1516f912e20e42da479d8f3a45ba8b8c803112d45be9108ffaa25b033c167803903c20ac411887970e8e48ec044479da2ae0b3c3a980b9062a07943ce8e39055a44b414a479d83ca0b3c3ce912d8f4e45ec12a82308f6745ec8ff479d85360a541a582ad1cc51d4e8ab879d0f6640543a98f4c8f6744b43d951418462444c3a0806aa27b45d48f68eaea25b455c3ce80b9062a45048968ded04ae47fc889874100e544b689e8257225944f60f282cf062a47fc3cb916705360d2c89e514183ca0b3c18a91411bda095c8ff87972226459c3a082950552461c8ba8ebaa2830c5490f81e5059e47fc3cb911322ce1d0414d829506960aa46de918722ea3a3a3cec79d2282487480a51418f3a455c05c831522823dfc1ca8ffaa283450489e8f54a28309548a0516381e222928a0c1e5059e47fc3cb916705360d2c91b479d8086455c05c83150f3a40547a68ff505ae0d2c0f2829b0f4e45ec118824b00f11e763ce87b387223fea3ced157008602e418a879d036601e41c8804301be0794167824b23fe1e5c8b382950552027c21f879f101a1ecc17481db0b56124c823479da2ae1e7478991411ea945768bb806aa2af48a47f1407380b201ca3a8c0650ea1455623991c08e5306a439447ab85ae1eaa8a6c07b22c5443e02e910ea28b01748a251398dfe45c287ec081239d1c9602f8724a1d3))) (q (ReplayFast.packedGroup 6 0x45a43d38fe5a2ee01c2244c09b009e3f9205cc01501ce02e41258489205a3eea244c2691fdd02e600a8fdb017212247f5502d85860bda7f5cf7b1ca603347a28177033a43447dd81e300720abc7f780890e921d2c3c8878b040e073c2f68fe5081a3faa244c0151e8a02e42448f7a9fd73fa42d98feaa057070c85c448981ce43447dd8fdb07263f8c88681e31fde12247549027832e4086163913ea02b1a7434d85dd0cc91d9628f84a521ed122602180f102ea00f4186879d0ec61d943c9880d040a082415485ed013e3f9421f840d1fd63fa406d85b309150a661ce83ee817300547ed8f450172122414c8e529f9300dc7e44ff58d0e031a14cc1b501ce43440ea81db1f7605cc2d5829901a23fa214cc2af0072078c8f18089016602dc16c87490e8a3fc48a487910f4620a41028299061a0d14754838707160c543858717225e3fb4780857b01ee3f9e26d813e891306d42448f449fbb09f48cd4de5a48619d2244c06101ce031c22f804321a207540ed8fbb02e606442d581e31d523fa4078830d007a1e743b187650f26203410282a9013e0bf421f86a1091102e67ed8f45002a3f8c05c8e531bca3eec7c1c27d1e9b011c03c4de5834e0d2c16b807d03c600e4157829b0f4e459c3c882071fde17b47f284091fce3fa402f80d108c646ca05ccfdb1e8a3f8c00a90d11f7602e47548317858e461a05cc1e305ae03c401e88a5234219d2057c7d50f3d00560578f4d1fea3f7405c80151bca487c91b8f07062e40547c1501d8e72472a80ac0d3033a06fc03e82d500ba472c39c912b107647fc18a902724e6467c75880f702890c5e7fa831701ae409a6cac03100e1364e88b8070862f48dc78381bf00c6079403e82d500ba36546c991cb0e721cec8958747222a47fc8b28315063e0c5c88f8eb101e200c439185d1202a396c0bc810f0116126c1dc87e10746183c816501581c249f48164015815e3f7480a80af002a3e0c7fa80b9203a036c813501d9fba3d3491b8f07037e3e0c0ce807d225a396c0bb82d503ca40b480e90210c1e4594887879708e211bc8b3902f20560a6c38b8345071540762058409204e40a480e85b3089600ec0e7808b0e8e1e1a896cfdd246e3c1c0df819d00c2079403e82d501be40b493e876b221d00560578fdd002a405612e902c802b02bc00a90151cb603448134fc9855e19d200ac0af1fea3f747a692371e0e02e40da81e500fa0b5480a8e5b1f9244b405a81a9205640b48f0831523fe1e5c3cf91130e8e44548b387f310a60a6c0a4814d002a3ac407b813f09b6140c9209020802b017401b8015021e022c1cd84b9087e0ee480e840d08120f9481490210bd21bec3078644a3c340b407281b500c23f740a184f90a0642e493e90290c521bec4e24fc9808a011c7588fc902f2478a8cfc46308ca4084281902aa25b03940da806103ca01f416a902d24fa443c94090268f3b00f43a9c30d021902be0578753072e3dfa3a9c0af01721e7406787531ca91e7605c81b5233e02bc7a4912d0f3a395492e80b5035247848055291846649ee00983f0a48f11fc94851e184aa3784017806b0e7244ac3f482cf244a3c0c8f08019027e04f426d8503062a400c118801307dd478612a8de1005e01ac39d91150e8e1ce489587e9059e489478192470462077c009800f03c23f048f08eaf01ee04fc26d850307de400a8f0cde1005e05e408691e10111497602e82cf00fa09546f0802f00d61ce441d845f2256489478181b5248e08dc301925d027e009c202900308c6401a92ed25d20161194803525d8a06400c307900ca48f3784017806b0e76445418a813d223e03b4757817924ad1e76057919f1e9244b43ce80b8a3db0b3c30486a50cf544f61d187e08f3b06d416782551bc24894781806301c249740d4900b2172403c89e91ed248e1ce439d8eaf02e644ac88a80f100620434199879d046d49e62eb86648e4f01f402e802d00960134027806b1d5e3f04800873b01e2078418691150f1e1c9c08883bb0411497607082cf04aa48947818063036a01f402e913d24771ce43b5883aa25b02e40da919f015e09547a482cf01ca405472a923b225a02d40d481a520163c0c92e911f01ee0c5409f84db0a06400c8ce823722bf457c1fa525d9e92395407281b504aa0b3c75780f102f200dc806925d062a467411b87970f3e1d1c88a885301120434174833d0c8d497680680e5036a49140a180ff09f21b6c804919d0df6272c2ee89c4a47700b402280471d5e3f04078817905620c348bac089021a1d843a4512d81ca02bc80a80b9036a467c12a8f4900fa0b3c803912d22ea447c18a919d24f645128ced19d201945d603e82cf00ba3c0c18e912f219649ec3ab512da00e039472a81b504aa3d241b68eaf22ea3c0c896900d0d5207541b483670d7249c44e4519d80c21824307900f240a400a896cf491caa3abc0bc8fc105960ac489688d1062a49728bac03702f203c412a8d8d1b1e0b3c18e912f0ed21dbc88a912722260434087815302a208c411b900d061612641a781e90c1a49e23cec609201902be8cf81e5059e1e7415682950f4e45ec8bb80cf010602bc12a91ff072e0c5418e8f391dce447c7479175006e36f491d919c8f3b0e5c3ce47b38f4e0c743d9479d815e38e479c919f017206d412a91ed1d1e1e748e68f42a527) (q (ReplayFast.packedGroup 6 0x5561278295063248e207ac0b905aa079403f805d002a0a343d582970f220c7c6b68d6f1bda37141a588a51fca1dd414d800301ea1d140e787a922ce022c2ab9135236621fc8fb8154863f0b548f18297010642347c78fcf04fa011c7f6886703323fa416a81e51d7603c43bc834d006e478c7e78d9d1b3601fc02e89e5058642f43ae91150ee644ac391878702a647fc8b285d1039e128c18f88650a9a21ea85ec10d060e49c2846c2d523c643441c98f728f23020c16a81e502e605dc91e8dc51f1e01141a5829b0f4e45243c891ab1de648fc43390d10242092c7b9830700720abc10247ab85aa07947dd908d1bda0d2c8e087ab23760a6c6d982a91b6e1e9c88f917b062a47fc12582f6a11b0b548f1908d1f063f3a846c2d503ca0d2c45291c123760a6c07687a722f6376492290d1062a3a9c8ff824b23853eee16a81e502e605e47a28ded06960a6c3d39149235642f46db4f459e8a3aec8e1824b246e42fc7894f4585aa07941a5829b0f4e45248bd91ab217e376674091c304961d8690d91fe851b02e416a81e500fe01741468dd9052e1d846f68dc5069646ec3ba829b1b6e073c3d4916700c644d48d9815508be15946fe81c1018d1d863b08e630726391a3b0c061052e02e416a81e500fe017400a80431f763e3c846876110ce092c7a282950552027c81f879f222620343ac845f018e0bf40e086a120962284823503fa09a0b548b2860f207e10242294f4580c20b5403f805d22ce46cc22f8f45018d1d8614b8fbb211a3e3c16a81e500fe017475d80f10ec20a5415482f704fa3f3c823879d0eba44543b9883b0f0e054c2328463219e073a3b0c7a70ec21e747ee8fcea19f149c2d5904b219e40fa846cfbb1fdb3fb47894fbb85aa07941a588a523760a6c07887a722f63aa47dd8ff187263a72754c3931de5376614680b903ca37646f68db1114a46ec0788db71b6606cc8ac4dd9851a02e416a81e51bb2398c1a588a523760a6c07680f11c561e9c9228e1d10ce45ec18a8ea89bb306546ec4feda46e3fa612e904c9fc703c43b0879d1f9e09f403c4f7b85aa07941a5829b0f4e45ec7bd80789d53092c8ff428d802a02e4754828d1fb737b41c98dc4851b0b540f2828d1cc648f41a5829b0f4e45248bd91ab1c563eee7bd8866851b018414b817305aa079403f805d227e0aa414a87a722ce45248d9845f018e0a346c58f458382412c2329046851b018422f80c703ca0b540b9913f05520a543d3917b22920a32768c1e505aa0a543d3917b1ef50a368d58f4503823dec146886708ca3b440ba8fa69ef7092c7804f4582e6466477f8f2304a63c0618c91fe9d5305cc05c82d503ca01fc02e8dd91bda0d2c0d3829b0f4e459c8a491b32356117c6db8e5380c6484a6ecc0b905aa079400a8dd91cc60d2c14d87a7229246ac85f8e2a9bb30b540f29199227e0aa414a87a7229245ec85f8d8b2356486c77f824f23fd362e9468f129b1305cc8104297834e06747c7428da08e3e948d581751e3e219c766411182e644fc04d8dc5009605d46d940b9802a3d147ed80b91bb2044472982971f763aa47bd8f01033a032c0178d8b1b12471c39c873b0e7e1dcc3a3878b0112022c0e7828d0aae05440aa887f01ea207c7f485b10a613c0600a8f45017237640888e53052e3aa47bd819d1f76032c017805900fa3fa48e387390e761cfc41d87470f16022c24081ce9d5300547a280b91bb2044472982971f76032c01780e9036a3aa405b91c70e761d0c3a3880d01120aa417e86a124123fa2754c0151fb602e40888e53052e3aa47a28dd903263c02754cf451bb23eec065802f1d5203c47f18f451bb23aa407880e91f76032c017908d0e721cec3a18747101a022415482fd0d423fa40da80cb00b23fb405a92089fdb1dcc03e883b02a2119c23283451fe2492c7f6508d819600bc8e34fe38166471c39c873b0ee61d1c0a8828d01113c060748fbb019600bc8e3873b0e861d1c406808905520bdc17e824b0d423fa40da81d90b56032c8468f010922018c3b54fbb82e605dc7bd875381d2498214bc0b91bb2044472980cb005e3f6c7a28fe3052e3f9439c91c6852f3d147ed80b91bb2044472980cb005e005414b91c68927149c0ac429782ee3dec07481731fc6069c1a582d70196016403e87390e861e8c41d880d052e0aa404382fd0d423fa423284931fda16ac0db81d8822302e46ec80150222092c133919b1f75044600a80e3017237647a28fdb02223dec0698753221a3f8c896803300623eec7548197233144b6069819d00b201f403587390e7e45dc3b387730f16073c8968f0101e6224c897815102a6158c18a83451fda45a60e18386a25b018c0df80c708be1fb416c8ff1217247947f4510d9fca1ce40358003000a22927f2c34b05ae1dcc3d18fef001e0a6a3a9c0e302e605d4754804b09130b1c04d4111802a038c05c8dd91fb63d142448fe51fc647347dd80330ea6029c08881911d5219d41548feb850a0bda088c03303c60164038873902221e8c754923505291d4e035873b222a49840c88ea901e21d4a7f2cdd91fd6064475480f100623fbc7f287769fdf0d2c0d381508913005407180b91fb63d140b98feb24c23f8a088c73b0f1e445439c807d01e20c3439182050412044415483bb09113fae6ec91991f7600cc07182d70696) (ReplayFast.packedGroup 6 0x1ce407b91b510761194825431f805e112c8e391ad0115076616a81e506960a6c12d873c81eb02bc05c825b01e9055672691c11d4d05360e0813c81eb02bc05c82d503ca01fc02e801502aa07640d382971b36367407a8e63005e01ac39c873b22561e8c3a3911523fe459414d83150dea0d340a4814d223e022c3918ebb0ba2043c24d83b90fc20e8c307904c81eb069c6ce8d9b052e0b540f2807f00ba0b8404180f5230e3aec078803100d61ce439d912b0f461c8c88a91ff22ca0a6c14a85d10dea0d340a4810f09361cbc3d7879d0571076600a80b9015e055416a81e500fe017418f873d05361c141a5834d1b36398c017806b0e721cec39f912b10761d1c88a878b23fe459418a86f503b23aec88f8f8f02ee022c0e78481208d07663b981d8863f005405c80af02aa0b5418f80f506863e3c1f48ebb009649b21f4c0f1006205d403587390e7644ac88a925723fd0d0e03182d500fe01740d991871d7600c491d806a863f0b540f2834b0e7a0a6a0ecc0f102f21c8c0a9808b021e17441f484a3077244f20aac2d503ca0764789834b221a0a6c0b987a722ee47240358eff005e05520ecc2d5244905568cc8e2a81eb0aa416291df1f9d02be05c801501ea02bc6de831f02aa3b9c0df80e700c20b540f281d9016a0d0c17b82ff05521a8414a87a70f5a45ec3ea91ff062a0e34385867d018e1a347b3434382aa3b9c0ec80b501ce06fc16a81e504fa3d9433c8f3903463d8c1a191ff22ca0c54304838d0e2e3d9a33ccf43217e05cc8f181951c7115ae349871883b3039c7384155863e039c16a81e503b2066c05a81ad1ec605541a1c7970f3e459c3ea829b052a0d14154838b05fa1c2c38b86a10cfa3d9a0ecc0e700c20b5403f805d03b20d0c79c831d23fe1e6c88990cb0f161d6409981cf0ad63d8c0e1908c8687039c03081b5211907660b981d91c72039c16a81e5063a47fc1a187971e86459c13e8faa83b30b540f2913f05521ecc14a4155863a47fa057c0af017a02fc07380e301d236c46e28df902ee05546db8729033a0b549378d6f0f0a119c2318465039e38046fb8dfd0b56140c38b85a682ab067416a81e500fe01740798779068a0e1c1c58315225e432c3ab846724ed02be0aa872902aa02bc6e2819d13c902be0aa872902aa37fc0aa8e6f035237f405a82d50e9a36dc0df81e500c601fc02e80af0d420bf41548295110246dc30487b91c0102be16a926f100a3ea40ec8fe50e161c5c70086090cf202bc8b24fa98b5612446fc4e6f82aa27963a68db7037e018c8464787837e44c23a6d2370e5309746ff415585aa1ca4041874d0f0e06fc73791e313ca05540ce8d6c82ab092c16a806103ca01fc02e815505ed27960df82c322fe3dca161c06104fa219c0cc80c713ca0b0c17d86870cc539be0df808305aa07940b98177247a011407b8867049609f40908f73060e00e4157926f0f1a08123c3c74d05aa3ea48f18e6f1fd2092c16a81e50f0e4a327f4c25d1e453c862eb85f89cdf39bc16a81e500fe01747ea827d246e467c0e18f211fd242f28cfce6f00c242327ead2371dfd3ea60bb8ef3246e35b612e8fa88e9b0b540da874d217e076c0b98fe523c635b41258fa786d20bda6b6d0d100c2031c22f858d1ade06a47ea474d85aa07946b6824b23860bdc15482950f4e46dc8a4874d24ca3a069468e809adb06d416a926f0e8a44c48f187ab1dfe09f48e182f71d020aa492c47299ada1ca47d387751ada3e9c723917f833a39c2867c6850cc53e9e0df806105aa079403f805d018e117c7d3824b22fe067485ec759236e3eae8de82949f4f01840df80c708be0b54738819d03523e9c85c847b1f563e947cf861322ca1e7c3ea867b0d463ea2738c061037e4232394c72924ce1dd612e8e708e5339bc3ba90bd0e523f747f64729a2fe018416a807f219e070c8cf872901e646e40e7928f0f11467e1278fdd1fa945fe7ee912d849e3dca867c2d500fe0174063845f251e1fb285ec2d503ca05cc088919905520a543d39149251a3fb61278efe8eeb39bc03082d500fe01743ba92371de642340e18f211fda1d5c3c581cf0b620fb27f6c1c31fd94236063845f1add1dd673782d503ca01fc02e817302221dd415481c3052a459c8d992371fdb3c847f4c46507d939be0ce81a51de535b603081b51ada42fc86881db249239347f2824f018e117c2c68d6f035239ba7f2c363071535be16a81e500fe01743f6875922f646dc90c4d6d836a0b5493081730f5638ac0c891cd1d023bfc078824f10cb1e743e2d26f0eb91eae0da82d503ca06940798779068a0e1c18a922d225e092c3c3c76905ee459c15482948eeb018403f913f02ab031c154845f22fd03d605c82d503ca01fc02e801501ea039c07180e91b7a37b46e28db1052e37e41a581770eea1de414d8fe5039e000c8b387452366120404540f58172005407a8f5502aa36f21a1c2d503ca0abc14a87a722f647fc1298f6482ab0554146c3931e71055616a815502e60a3471c91e321a23d0a146c173008606447478319051a3b9c0d9807921a2092c7a191ff1eca0c343cb879b222a1f143ce834301da1bec09f81db0a423d82146c31903223a3c0d5878682ab0b540f2828d1c7243447a182af02a91e1e077812d0ede444c8ff831f84ba3d92146c2d503ca466489f8f430552)))) (q (q (ReplayFast.packedGroup 6 0x2bc053810d02e6466404e8dd1049e0fa204ec1e5014e0324082848902220aa414a87a722f605cc025809d2332043c7e7824f207d043e0f282950f4e45ec08284890f2205cc0878ed110cd043e0878760891305cc7dd8f451b62055624483e8821b02e405780a70192005408681550ba218367c780db208d17460f288a501e23fc2251ce9d019a38720aac0b903ca005405780c9014e04340aa85d121a2183425180f1114a093c7e7460d8c1a3aec7318fc91f9d18360f281e88ba307940218f7b1d763f8c3d39243052905566f691631b6504360b9810d02aa48f48cc84a302ea44b2251c24f1d4d0556086824b02e607947dd84891b62398c03c824f008e0552244c24b233212241278dd08913010c03c410f83ca055c08781e5233244fc15482950f4e45246c591ab1fd9043e731810f1c55055e0f28ded1b6e043e1a591ab231a0a6a086c3e9021e3e0c086410f83ca07a40ab410d87d205cc7dd810d217e043a1f4c1e51bda07a61a5831903cf48e414d410f9faa043c933803d227e0aa433a41579d7605d47c7410f9bda36dc191922c821b3d146d940af8172005417080af1b1e36347a483e903ce096c0868eaf02ae043c72a802f00d61ce439d873f0ece1d1c3c5928d0112022c78182a903d207e42448f7f033a073c2ab9098891303dc0df80e905fa075409f81db07463f942c483b98d1a1c620f4c0af002a02e41f481e7021a3abc7a4825b021e3954017806b0e721d9c9468f0301ee055c39d874701120aa439f878b00d207a47bf819d039e401c94985b1201246d480541e981d23faa087c157021a3abc12d8f4901c6043c0c88f7f2396067403e805d0e721cfc8bb87670f164a340e78f0300c606fc1d1845f0fda0b7480790b9200e16c480541579e9205cc0878e5502ee1d4c7bf410f84b63d2407187270911043612d836d1e920b84078803100d61ce439d87730e8e44540f480f5021a043c18583b91caa0224045855b05661ebc3e3881f069e05440ab81a9093214c21dccf4904b600c4035873b222a07a407a8fc10e721d9c9468f03037e45dc03e805d01c6466416291cd07463dfc22f819d0fda0b7417e8fe50d1a403a0f4c25b006201ac39d878f02e605e472a80e30e4e466404d8fc1055207848c241e787d202bc7a480b9002a40347fd82db04b60c6424d92251e06069c6c682e103ce3abc0f48e55005e01ac39c873b0ee644ac3a38231001e0ee404481532136022a1dcc1771efe0a36194911e83d30b6c12d831909363f0416291870519079e16d825b0632126c9128f03034e01f46c68d8f00ba0b84078803100d61ce439d8773225620ec3a39115046208dc22f81e903ce18341dc8e5502f2054c044810f09320acc3da86d68773018c07183b8893707848e4911704610fa605780b9002a0fa42408de101ce3d2424d8e5509460bdc2e8836906ca275419e89e88ba305e40bb8eaf23863dfa251c0e704fa3f0480681e10072128c78181bf0ba23abc07b813d062a467411a87970f3e1d1c429867901120aa417e86a10c86191c2f686fb20021034804467982e605dc85f8f7e8ba300e40f080e7061a05e407a87630f2621441028209055217b417e90010d421034204900920061bec3078646894709f47e0803903c24034073831d251a1da43b787710f1e444c4068231046a02dc3079003200e102480085ed0896081c24682a90d420bf224dcde101ce3d2424d819d034a3dfc2518f02893737847ee8fc103c2039c24d81bf0746117c6c485d11d5e03dc09f813d09b60ff418a919d2006457c11a45d188be078403e805d01e200f4186879d0eba1d8c3b9883b0f26054416e8205068a403c154838b0d1a0bf2251c1bf2451126e6f0900d1fba3f040f080e700c23c0c079831d251a1dbc8898231046a0b74307900f200611f406381c3036a402c7bf849b2506102c804449b9b1237821f4c0af01720fa4240c25d20190fa60578ffb002a37840738f4901720fa47e0827d20590fa618c81a705b6039c030807d00ba0784118879b2226432c3ac91ab08be3c0c1dcc39324263dfa146c3931efd03d6078879c815f02e400a80af01ea0a341f48e3904b600bc16a806b0e7244ac8ff831d07723b9a1f4c25b051a0fa42408739239201ac7a180312332065c747448183360b5493743e981c6407416a807f00ba44ac41d91ff08be0c741d18ee6851b096c146434388f61012146c28d03360b54943428d84b60a3214bc4671ce50a36146829705aa472c39c8343077306fc937434385aa472c39c873f0f161cec3a3805d00fe20ec93383b9005e05dc0e7808b09020fb214bc28d05aa03a40da926f1ade1ce422f806b005e0e8c933428d851a096c07182d500ba01fc14b87391076117c1d181e50f460a54154829b068a44ac3b391ff062a0ee41a183e91d010d0e1a183868773489477943a380c606fc0634343832e460214bc25b23950a3616a81b5052e1ce4937825105190a5e0da80e323920a346b7845f018e018c8e68fd4851b092c12f919b1fad03d605780f501720a347aa825b1c7200bc035873922563c02146cf55051a3d5416a81e504b60c648ff87972226459c3a0829500d60aa401891871d1d07662c4871c81eb02bc05c82d500fe017400a80f501c603a414b81d91cc63e3c823802f02ee096c91b83e9252601ac7898ebb2092) (q (ReplayFast.packedGroup 6 0x5e4724500383e20912800d11902593ffe0f5827704893fee37f867110be229c7e94ff1852221fc3e3834e9fdb07d436d4feb904220d42db4fe980fe0b343ac4fe38b7a169a7eec61307e93f6e0798f549fb33aa421e4fd785b606bc3f64f9d8b5a15ea7cdcf9b0b5a16cc7ce4f9ba0b216c47cd4fd583760d6c0b44fd38dda1c427e7c0e91f9306d40634fc181d23eee0db80c69f570aec0f6829e9f5306d41c34f8f804e3d0c84281229f073e0c6f4825b1fc13e0e137825504da3772451c8a311053dfe1fc802a9b2b12b46ca4f7b8b9a17ca75cc44308823862758c6ad0e6a222a756ceb11d72193475646758cea0fba73cc47d0e3139b60708e1e8e7b118c39e83f4852f0a5c73c846d1cd90a36326828c9ee7110c045429788c20a5a3d6c7d50f5938e620e8e389ecf18841244f659072225a33ec64d0cf93d8e3308c989ebf03bc0798e0a9eab016c8a34f4980aa00aa7a2c1e3055e469a7a1c5df0db53ce605f87170d350a5616681e305560a5278fc4710c0e0fc2789c1b901fa0512781c19f229604ca780c1bb06b60e1a77fc35b053d3bce148866d1ffd3b9e2e585f09da3125c28884c29d7716dc757c839115521ce1bb88729d5312b42a2412981f205a2092c12900320492753c66d0e213a761e884d89d1f1b642fc4e81894e43da739c4a709a139c62f78e6f90822162731c87d0e6a1ac272ac4a709a5393621783169c8f45c42274e2b87a2135a700c811107e17bc36884c09bff148c2694dfd894e135a6fcc3d709ad37de10c83129be70f5c26ac4a509a937b61eb84d89bd721f442d86549bcb12942694de390aa1eba6f0c42f0a9137662b090ee9ba3148c2684dc587ba17fa6dec5610a8936de28785be9b67130c6d8c815112d36762eb865e86a70dd41a94d9b885e150a6cac15f0a89364e1eb85f89b1f0f4c22e4d8d8f061c226c5c7e5100d36261db85ee9adf046c26b4d6d8bb6176401549e5894e150a3c2c54f0f09275634688a58b8622060e981d1018d219e1db845290cb06ec38e47e190b621f23e2c5230b7d1df63e3877c8f73175c2fd47b3a3261bf23d5c6850d651e9e18183548f4b020403f878a8f3b221c42c4791839a06023c5c5cd0ca91e1e23c86988f0b126429b477986b646223bac05d0fe2458488987ed001608ca3b1c08108da20ea3b0c0e1018d1d7630b884b0fc10df61a5837c8ea710e421e83a708b91d361d0874587e21cf6901806a8e7711ec0d884fd091214f40e985a08daf1b5c6f182df1bd51ca602d84e91136433409a4089806e016c0668089112a1d9c3a2408982f60222393c03501aa09c403547238bba197a36bc2d305a237ca33cc03507e219d690191c68c1b03f492245918b2217462568542894706e407e8168891314f484344818d46181c33d43ed863604b21f4c6db218600ac2ec8228875f06ac191812c862f12b42bf8542830f03e40d8818702d10b2637d8646858705a40b681010a850a3615581e3059108168af91fe83cf0b540f2834b0646079a0f4c1b303b5072e29085be832b138409a41938bca1e920abc02701f610140aac61b0db504462f386da821f148407ac5890b7d02e607481d4815f0ec41d786da813b01fc16b834b22f90056057809d002a378406b9006807b445c1194015813a02bc00a8f7f01b6401a00ac09d015e005472a80d1200d005600a9027002a02e404e84811e923abc7ee8fc1007a0c340ca81e1217e44fc78182a9251a08143c9876e813b02bc05380b9002a027406980cb01ea3ce471c810f062e3a3a087c25b006204440da810e82233d5401883191b2647fa07ac0af013a032c06b80f51cd9043e937873900e103d6057809d01ae034c00a80f5062e3e9207ac0af013a02e407a825b01ae034c7d280a7036a49bc39c8d95239a3a9c086c03300e103d604e80b904b602bc04e80d7014e02e40f281e9208d027605780b9002a02746de80f51c7203447af40f5a04e029c74780f51e72036c7af40f59fba3d0c01e824f1bc9027605780b9002a027407a810d02aa03240da819303a9043607a90270e52032491b8db7021e06fc8ac40f581ea04346d880d11bf1043605380c9021a48f425181cb022206fc161828d019a055c726428d9c8e3f247b941cb9ada03343ba415582aa033406d8e6c82ab391c0688fa48223499c0669254821b079405480a7019206d408690bf21a23f94385836906c642c417b83870d42092c18a91ff0f2e1e7c8b387d5052a19f40888e73055e3f62088c68d074504360f280a70192043412582f705520a543d391491d02044406881790f563c7a088d28d1c55043693380d107d903d605380c9021a36cc07a810f9b8a036c6fc40f5836a47346e8824f24de48dc3ae8db70f0e03d2086c10d049648ca086c0c9014e04340aa81bf0222036c0878155037e029c7668fdd1fa6055e3e280f482233a747ee80f11ee600f433a82a9022221920aad25501b60fb2087c17501b63b32086c19520410276087809d021a02e40578fdb0c1a079405380c9069646ec14d87a722f63c0412588671d51043e04e810d002a02e405780a7021e0554146815682ab029c0aa8e6301a2411a0aad1c3049604140f2834b23760a6c3d3917b1bb247fc18a911e821f04140c88f4502a902760868105017202bc05380c9002a12243c8809d0396391a04ec0150172) (ReplayFast.packedGroup 6 0x1cf2394c1ad0e510df616b837c890311c4240415788fa055a913c2cf244d343e0d48d0e832b06b40ca4fdd88e23f72945c0d125153f8e0db8fe287db06ac1f6431f81a20c7a149c2d70525228606d88a0913f06bc44f489b80be226a859c54d21654a060de9280a43b06cc09f51f5837e47d286cc62d1dcd3b460e1921c91871554768489580b62252444c0cb111114f60de853c891306f424448c18cb2436245ed2e100f601fc46188bd25a22302970c8bd0402230296fc439086e129c96ec3a709ad4b6e3098724a5b31b4429b52d782be151a96ac07d00fe1e9a969c15f25414b4615b8de30f494b3e37486fca59b147c26852cb8a4639ca928c0e124a11d163a28234a593035439252c7a232471a962c27722054b0e23c865b0d311c963a28724a58307841278230a57f11fc0e187170b492fbe0f28beea57b164c7544a3b8a9e28ea95dc6390c66312a95cc33d124d4ade31c86331a8d49de1de8f7a947715742ad8a3a9d333a647ab5007a4ee401c79e52b58de61ba43778d62a5674ac42a7855b12dd4ac64bf855311b5327677385f10b9a3272162c0e3058a0bf2957c5d50c454ab666f83bd194143ee27e90faa55717d443786ac8a7b040429e52a980c2037c85c52a78b661242952c1e105b608c20eec04503b94a8e0f68224a543129c2a2529f837a04a294ec0d108ce4532878c55321e14a6e36d91d725331784015508b8dca422c38752978cb63f6294ac1f105410f0e02085ed07854a4e38c838a9f4f03a47d381d4a51f07ac12450ad85a2037435490ac86030c04850515d8c264572943c54f093213028e4c1e123913d967b285baa50314fc0b551a786ae0af27f4d1a7236e3fa293ec3151e0149de0bd81751c7949ce0d6927189d204ba937c5f924db1b6426b47318aee20c43b8448f8e62123a933c2912101005e00f801706ca0da4090526583ca443a8b2c2d522c9126e128849aa3930934912509b8a9e426a8bcd179239149863f7916121961fb4004812ea4bb17542fd52598db214226e1cdc31bb9495e2e585eea4ab0b6c8f44e45833e382271bce371e6e05e47224e3782f605d471b524b8ece04b2924c6e50e1d490e217865e9fb70dd48774da9834a3f6a6d3cda71b5205e46dd4da782f605d46d3523f840217d291ec5550b6d1d1600980050e8948ee2a69138a473125c2604679873a19e291bc24d04a2379a7bcc2390eda04d26e1c24d1bd137066e082591b851e3e12f82711ef119162ea8626866b07843f587f10f1e444c4288209046a0cd4322523584f648b6894801b048501b639f87ef00da0fba914c65b0cba188a912c2cf221d1c963928232a43f1b640fb521b854e0d84150521983c2457616e82328ff3457440443c1883e0f043f387f89efb3e2c12b8f7ca42f23ac909c33d11a5482634885dd0c4547de05f87170d3d478e1d384348a7b14f40b84d0f8a5a0562684c1a501e604d20c4c0e10312026a678c4af19670ed436d4c7b81760e9c029802a986f14fc8554bef85aa08e2598c0ff0a02051252fc18d025114e60878538918f11e432b83b5086d1f2e2c4851d0b7d14e637386e90dd62fbc4638d090a7233c42c1871d0e320db41c086690d2a1a3c61b8d0f16621f2c2538cb30aba297a3e5c6c90d8a15142a1814708360d443e5865096631b7436486c30d8a1c2443f87cf10aa0d4432881470836151a29cc6e70dd234243758bef0d921b1c36186c50dba47dc1c283810a7230da52fc8a514bd14e646385390e3219a434a868f018e343c5988c7b0aa210743e6c87d10b6194229cc36d118e15842c68717018e478c2ee87230cc2106c145834f0f9a209429c8531028e052c2a8854f14be31ec6598881012206642e384cf08b9478e68790a718f6478c1a887cd104a14cc29c85530836461452f51f78dd21b1436386c90dce342446386dd0e3a1c6c2b0858f0b1a19a434780c723ee30dc1af833d1711208e42d8822a3ef343c8538c7b1663343c29391e320962cc404991e58ea611628f1c5270296297c8f0c0910ea64612459c41b0ca122be49988e30216260a456c8ad1166042c45751df80c6031a8e6c94d0c5e252a8e0c6890e3146f637386fca377129436d51b98b9a17ba8d5c6e50df9468615e927888b710bc22d519f8baa17e2228c08710fa2004228519d8b9a39c4328519b80564214269811503a9464e2a685670a61462633585cf0ca146160488458a2ff0f241ed802aa2fb006490b5171809e028a437c84110dd00f601e806aa2df1554370830506f63afa8b1c5cb0dbe42828afc48522dd45667b285b6a2974224388487590ea451e40a84c0a27b107483e51318cd21c42896c51d1bc9447e236867f105e1d6288bce67055e3f4288ac7090f06060a886c5cd0be142f620e8530a1371264261508d8b9a0a4420e8654a10f129c2a45059805e01aa826c87d0e6a1aaa825c29106aa194c3e5c85b0f954126438887ca08f21f442185eea07f216c329474d88d21d32804c2910fc31f843294ff1a2da1c4275fc7051fe138d67218e349d333afc0bc8e649c87402474c81791c8538d671a8f34a05b16242e050278ace14ca810cf571f2205dc73247378e6e130a71dc17b02ea38ea80ec73510f9403e6d884c0a01b1a1435b500b8dba1bf44428e8b907e217c36585f09c6b3a2c0bd8e34a01305d40bb8e16a00f))) (q (ReplayFast.packedGroup 6 0x1412400c41b0aea24ca3e0c1cd126115d62ae93ba811f023c7cd40858aea4e441b193a5010a1f0450b833314051f062ba93a5010a4e443e08be32722106c19e8cd71002157c37186d090030ccc5e747c18aea4e94042830fa7222d2c19c8b7c810b15d41b19391010a0c3c3e087ff866628823e0c41b27220d8c19e8a7f0f820ccc50a47c18ab64eea187c6e106c6106c5008a0d1412156c9dc40858aea4e441b080850f82042c2ae841b0ffe20041998b0b010e0c3a400c33317ad1ffe1998c008f830d842ba80852722106c19e855d0dc24c24368c7cd0cd21c62042d1c1083602142ae8b6916062e945d583bd010e172c22787ff108217bc3178bb2810b4e441a2841b010a15749dd8ba6810b15745a4808525fd15d61b185750da21f042ba86d10abe2d8419e8c728da30d8c2ad855d14020d8c2ae855b067a291a2bac3630aea1b443e0ca03067a295a368d3a506c215d43688b2518de021c6738b7919a6080437f86e30e121ed49d682b88da34e942ba836108364e2436887c10dc6106c3808b290e121ed466b82010f9a19a4639808727660ae23e0cb750dbe4ee2368c33d0dba1c0457d8b6116fe2dd404387cd112e19a4338880316ee113c1db86b50c52104c13d80e705ed15d61b1938906c215d43e0880114862a344fc86d1274a29ea368c201077a2a2c37f86e1112e21ec40a88410be61b4452e84c090034e941b083630aea1f0419e88010e02106c52386cf14fd2006370841b277227da3e0c6e12712106c9708a1113d628343e09353086e11e49578ea314151f0650692e10836280450486cf877a1b8444b887b1daa200c420844f055e49da2bad3a506c215d4723833d0216106c5a18ca5010e353c187c6e104020ef43e0844f061e2004367887c99670ecc6594e4788364b849d28e468aeb4e942ba4ea390fa216c9da45758aea0d8419e93bd0e024efc04393a71d454efe370841b2772326a9dec41b27762ce267ac5130a2e33d22bac575274b4d4c9d253b58b9e19c43285131a2621aca042c6e1010a3b522bac361276902161de85cd0e021b8444b887b0f9a200c42082d9089e49dc2f78087010a078c7a2863d0ae94ed638093b508364eee37093b98f9a4ede33486b2a76b1b845b28aff010e1c243c193b5274f051c9d353b58f2206045cc81c70b854ece17086b6a7630d8c50153af908249da9d6c2e10d714eae1b18a0ca753425c15b4e478dc2391a9d3c54507664e969a884369c8f2c0c5d28b69077a021c7234a3d947a4e9451c855714994e962ac855f18d128f62ad85550aba28f29d1ca570abe31ca9c0d3a327022df29d1c33d26bd4c1698292e4a7430ccc5fe539f96a22d4c9cec62f23794e6e1708398a73320542635397876a179a5aac33d16a92d2619c8b48a72b051c7545393896a059c2a24a5d8a1e144c52e87c3895a14123e0c7c10f86205438486cd09894e461c0871ca71f0bc435c4db19b62131a9c6c1cd271715b48ac5389875a11d421b5387974e4bac5d95385881e012420b538388f21a7a9c0c33317c914d60a38534a6ff0cf468f537d8cd21f3298cca0f26322e5a9bdc7010b9a4de686285f08f9b1c042e687cca6ef317c545814b1a594dd60e689aaa69f0454015479da3121e749a753738b9217e29b8c6ef0ae644e2982c33d26094b76015812125b94dbe0e688e6906f16dc41b86fca6db0cf46a74d6f87be35ba9b5c6dd0dbe2e9a0c3c1870b814da69b480f91c554da61e8812109ad4d9e8718354a6cb0cec57a4a9d86822a729b1c3391801030e01180c2a6c312bc015535f86722d2a9aec33916994d6e11f86288187030c21e5359876a10f29abc3810e414d5626292d9902a211235fd2d90d7a1afc32a88230a6d4b6643f8deb103e4b629a9c3b5074e17e23c2c14b0f094d4623c86b2a69f18cc8de534d8db214129a5c3d3233d4d261e98600a68f08542fd534586722d3a982c38126094d0e31c86aca68335a4696933f8dfe428a99ec6a31ec94cee678843ca67336340c253378b9618b48235335842a1802999cdb10989428e8519324a663173c6f5532f8dda19bc387532d99c619bc66d532b85b63df2994c66d0ce23372655c5670ada32aa993c1cd15154c9624c9192a64742dc36d532180564c7e25886daa1c312643c290e109814c762b98cf6a63712c409c850c97c70ccc5f153198ace07348ac531781ba476a98ac33d136520ce40f8832a4bf497c1cc53138cd63382988c37518a148f63898eaf24794c3e84492f8a61b19b443c530b867a4c261998c04a60f0cf4982c333181d4c0e42d88a90e214c065d392ff86722d4297ec3d308254bee36e86e116f94be63378fd2a5ef06c40ea52f5867a3332781c05b1e0537ae3808deaa5e707347b252f1867a3392977c6ff10be22148d552ed910a1bf2975c6df1da94ba619c89fea5cf042c0e68ea0a5cb2ecc5aac33916a9445628a897ca0af07340bf4f9b87aa11727ccc93b0672249276ac7010b9a37aa751c6e1021644522d7c50f0b5e16b42d98f9b097e3a8a2d7ced520ae16bc7cc52e3880a103a5aec7050e022d725abc33916ad4b8637f870117693b5625f8ed50b5e3a7a968c517127511462af8450a507068c941409d834e027294bc0d7254d488e23c929680db035c0364f7d84b6488a3c7c78f1ef93f5e02e8fd69f3b11947ce473d81ae) (q (ReplayFast.packedGroup 6 0x60c1db810509ad2bfe5b2808715fd2dd65cf8559141d2dc65b88a470aae29d25b8c55f0ab2324a5a7c7010dc6225c3c0887b1082415c08284d7076e26f41868f7a94f729ec2ab8559147d29ee645855f14d929865308c950abe29da530c5570ab22922526ca4d16c6157c5034a4d8aae15645004127894e015402884d6810b049c0428ce5010a049c19e8b7893d732f42a88c6c8aeb19c49da91111fa514d629a854d0aa6293229accb90ab2292a042c12713160cf40428a9f024e2df429a939126bd14d6042812716e22dcc64c841b16fe159c29a9353087a11e4957830116ed14d60938b73010a2dc45bf856716fa1b942a692fb0e02106c5ba91391daa225c1b6828b104a14d41ae4301a76a44445d44127810a29740938575272202141b083010b8629ec23c93050e3d0c06042857523824e440938bb525ca1b849b689eb1ab6303c69685cb0dea1c0c24c830093d715d4093939116a9049e0428a9f024d23168dc8845a28e2112400c4990b5f125c67944398b86071c1cc4127824e021452e4127824e02142ba843926a24e44370841b0b5e19a41b182e713d516be21e83a701861c7c1c180c70d6e038c22e42e78aba2982093c0850aea2f8c5a786e108364d449be8085087a0e9c00e80270aea2d3c9c891c10186106c1b182e7024e231450385af10012f8e9c893009607153c2ad8c7e8aeb02142ba8a9f86c22c0a2bac085153e15d420d8be306c61bfc5da86e114e2428c5324be386c62a325dac54f0aaa34725d9c3bd169129862a7855514c12a7e1b08a9f010a2c0a54fc08514ba2a7a5d4c6710dda1c3a5cdc49916912d361de8e00964b08fc1944a9f8aea021464c841b17522a7c5a68b24970f0c2c8504b4d8a9e1c04370833d10fe207c992836314e92c9664c841b164a15549bf4b258dc20cf459287cd170e19a43388d29066618a411f8bf6953f2d3c54f870117360d8c5034a9f969e1b845c78b8d172e145c97787cd0c5e18f419c866917222a7c9ad8b4c97532ea419e836315212ea61b18a1097371b848514b8786762b525a7c54f0aaa2e325a5c54f0ab6155463e45758aea02145a5855d02162d3c37f86e108360cf4696849910f64d044098d411b6e130a5a7c33d1ad12d2e2ae86e108362e4c9708bb5093221fc40f93250a622e6c2b981cb170d283628b8bf88aeb021452e8a0d06c202142ba8b03169529ee21e8a7b0ea52d2e2ae86e108364ee420d8b258e021b8469b90a31a4915d650685751aad2c0e9a88b02963f08049bd4b1b81c2026a506c33d141910e60428438960710f43a98a7b0b8515d620d857494f700749284a0d8aba1b8420d93b9141910e69a88438941b1c042ae86e1010a106c43d887f1026207c5068a5da6a64d4421e4a0d8aba05cc5c78ba909324c945cc85bf0a1e22bc26148cb8cd21ad245ec4e91c451ffe07392348d9f21443f843e9a7322112187c55b0e021b3a147c56d0e1d02161b0808527260fa4042828f061e1ffc9c8836117c61c6433493910666106c5838bdf0b9a08043288e6f14f50c3e3ff830f051d1ffe042939306c20fa43ff48598aaa286a3ffc085051e0d8c9c88361119621643ff8a0c90b31c6433483632722106c45e8a5d0b9a194442c884116060ccc4f64b03840229ea52ec333143922f620d8a090b9a194442c888714121b848e0841b0f9a155450385bf0a1e22f450748cb851e232c20d8a5d27224c1a52ec7190cd24e442ae86e113d71f3498548cba7224b942ae93912382106c17385bf0a1e4e448e0841b1001231638f8fcf0d6d200638086e110be221440088bd86724e7a173c7010aba1b8442f888505ce20069dc8ba685cf0ce45a78b5116a6145c9ce428f90020a3c9d8833d06c6295a147c08527260d841f48801010a109c1b0828f0b86106c45e92f119a60cf466b820105cd22f65bc8b7516fa173419c8b0316950b9e2e68a5c851f106c1b0808510022ecc60082e725e21b8c14788bd0a1e1bfc0b9887d10860cf466b82011ef60edc46548bd8a1e2c845928b29163e1f3428a8671163627ac591428f887e1a8414782e78ab24bd2147d2f119a61b8c37f88bd112e20e419e8cd7118a333476a87cd039a16dc14786731eca15c438691db05ce497a669c33d165130065bc8b7516e62df497d8559039a1f343388b7717ae143c28a8b6f13d712b44f54bd78cd21bfc38487dd22b21c349cd86b497672dfc6738cd9199e1b8c2ac93b890030d84042880127260fa25d2c69f0d650fa61b183e896d315b491e43e987a6117489f92fd00ce0fa2465c45d227e10621f4c3d308ba17e430086d9009a0fa2400c801010a0d8446583630836238c47385cd141e23441008a5d94ba29ea5a4c6e1201d2c2e2aa8a7491970cf440093ab1002021421383610836232c510c36325d1232e46585cd1442170c581c1c70d661ae4334869f05c203a432882f710ba08fc3ee839915f70db41944a7b8b9a3dec1db845d0d661ae4041866905c219446f182b894bb20f442a93b70ca128863708363140e15549dc49f981c61ad2465c36314112006400924d010a200420d89f90aea4c2420d857502161c042ae86e1084e106c43d870910fa204c3c1885b0676355c9da88cb15c6352c510823f0d720ca47e785c29443157469b88c320ae4e5468249f9867a2006400893693ef0bd406349eb8802) (ReplayFast.packedGroup 6 0x4ffe406848ca7fb14240a685049a2b1b943748d1488ab15cc853419187a243dc26c84a90b8e16fc0c890c108a94fee4d3855112f14fe63768d0aa7ef02f41c653f5967e08045d753f38b9a1942898c6e5114e44c29f8c4010a4210529f7d1c10d1216349f6c9f70d694f2e29093ca9d6319b475891aaa7d714842e34d958afe365296ed2dd10fd4fa637786f117e14f9e05f85a8a7cb229c38853e3a7c6153c2a88c72a7c733042ad8c8693ab275438c53e18932127465a50918c5a19ac9bd4823904642429efc51513254f76095832c995f145465753db8d5244229ecc551191d2f8e380855117c54f5e36d92998bbe4a6267ec5e1047a189a40cc51319f913b640c84eca7ab1b542994be98dd21bac5f44de58a3e37929e9c20d042e00aa9e8c23f0bbe0fec31353cf8672251a9e6c33912852d5e19e8b5686672eec1998c12a797100420753c9895e3d0a5a8c339067a2d429e3c74f09154f1631c9387a70e41ea9d0d3a1173d4d7619e935ca787166c38c537b8dbe217c43f937b10da215435682ab27293fa61668fe8a783037435382d322114efe34486b2a6a31b7c3809350a77b0bd435a53bb8dfa427488653b98a2626429d9c3391315452e96c927690d7452c43553b1876e17242f953af880218a29d5c56122713aee75d90e4a2234e548888714a74f014490753a588024d6a9cfc4851ec94e763369394a7371bc489c53998ace15b44c75303a6064e562e686528f2b19c43ca539384020adc9c3d36d22194dfe3769138a6fb1c0486291b8a6db1ed44235369a616103a691c7030e02348a81fc87d0b9a40fa9afc479196610f29a9c8230ca1421e033920482bf057c8435351a75e21ea669c3bd19a5205e40b887ea683207c41e53198d724344209530b815e1012984c6df26f523161de88c4a60f141c284847b0b494c161db85f88fb71cd43ed5301895e42a297fc41b08a54bd62928418a5e30b9435652e9895e1b6a433c41b10cd4b961749048a5bb207c29952d38ada4cba966c41d2311493617486aca47b0f6c2fe5235876e18028edc55b1921464e1e98452a2bf155c2aa8b60a28f217c453870ea1c31bfc3808d68a147217c4538714a0fb11dc21b50578d1a1aca813c401082d403e2ea85fc9f33158438e4c698802189a5a5cb4b18d121a624c8868994710746514c6998d2155c2a68c6698d331a42a88cb89e8b1b1c5a44ed58baa1b6a5c7c701171d39c624c90269cdf086c3004a9b86720d0454d4e478dd61b9c5f04de385ca0aca697c5550a9e347a696c6e719c1346619d890898fb31f47cc4d05884e114a67dc4770b4d334e24b8b489947153c8704c958a9a3302649c6e50dd61b9c6064c8b8b9e19ac3294b938e061c045c94c89926214544964bad8c7e18dc5d64c7d867a0ccc4a9496d932e10744b64c0f8aae15344b74c018e061c046964be390fe207c8484bd78aae457a5dac4a525992e9e11f85d50c492e6e19e93a097330f5c8cf4b9787ba17e25c7c6ff0e0634ba5c6c23b06512e0e3818b9a96ff117489f841296fb15642ab8a4296eb0e9c21d4a9f872644e2532c5570a9a320a52ec5590a9a2992011c023126e008c92646d18ab2415a042c5570a9a31fa011c023153e0212061c0c30aa2153464940c39a3e155c6434085810a008c20d80c3172e2e7c2a68b7514ba4dac3688ba696eb02140618b9f00461c041b18b971776159c2a68c99083629749b5931910fe143c40f907d0a622e2c24a85048187008c04280c306c6297420d939114ea2dd498440c386c6030a5bcc5e10db5030e04280230186106c53a8b758dc64ee25b2c027003a04825a7c04b01c6026a57fc5730ace33ea53aca211a3e154c53a4a218a9a156453440c38dc602140118c990e02106c52e8d251aae34dc53f854d0ace073443f9159103e143c8c9907d092a141468240858046288421d83b3003a009c01480c3010a0d8c96e4a21867a1b740118701010a106c54f836314ba281443f881f27722e3c5cc907d0eca2e0a508c5cd276a18bc7384a05940a281c2a98b8c940b15342ac8a049417282c2a685571911282e64a85511a41282664585511a3127fe2f88803a13a1bf23d9c6dd0f651e461db84d68307021c3c841818bb6083c2fd417f8aae29ba011c0850046129c96988030a89059637286e71945008e9d28085094e15140b2939325a6060c0bf880300462dc20bfc08525a6129c2a28803010a4b4c0c188eb010a129c96993930a8a05940118361030605fc4d984a70a8a051c5a7417f828e106c582818116ea05fa0c0ca090b8505fe5078ba726d61c045cf887b112e4e1c0e688410f0205fc0c08105055e135c1db8f7a8307060c19e8085094e15140b2939325a6200c4ff4a0983aa03a435c49ff804629320c1c33d06c20214253854525a6060c5048803010a4b4c20d89ff14161b743e68669144127fe38086dd10fe21549da833914224e444ff4a21a71202142538a211e8610da510c629017e1ad417b823f1441060e1b0808525a6129c2a2816527260d140c1880387a24da426b87ad809611720c1c6dd028e1c04350841b004621ec44b888710821e044018183039a1e4482b8aff020a1f3497584d309ae4b7c16c850f076e117c9ce8bd71ef619fc3d68f4480472d9421b80290046007496e4b65817e2bf60ea85c283072bf45b18087089e))))) (q (q (q (ReplayFast.packedGroup 6 0x18e453c52498ace4922276c6ef09da439206fc4970dde1c4c2b6851109d9010e02180deaa3f2b7c81d551da25a1474a8dc05309a113ae91c849709d542f624e90bcaa3311fc34d54658bba5192a8bc0f901f61512a87c3192a1d5456475951386722352718c17b02ea38c2a88d4bb13a5543e16d8236aa1b0e4c8224cfd99fa533c015550984f207ac1938242a5b711c496d467589c619d2a83c0cb00d554160d080db0eb53a8634b869908fe1c72130c26104de09a412e8fb884c33a8412782611fc13a867e682551f7d3a6e370855d10bd3a5631c937c9d133a2470d4ae195c23842746ce211d2605dc7504e899d3605dc7464ae19d1205dc74a4adf95be54145718af50c5a2baa56fd5072a122b843198adeaa17052ca0055098c5e18e457455078c6e18f431f8d48aa0b54146a986351a955416318863b1abd53ee01994faaa0709c48e555018066471aa7fc1bb06b60b0a76fcedf09d23b2aa7ecfed053d3b960d08ee4a9f7098c03554f9874211a41f854f7860a0d42a7ac1bd02d153ce0e0814283cf385c7048e0b1c22079c70954f1926224b42b6893c83d303940f4528981b64a22922d245003201e2a77c1f1048553b607382fea8b703f4a2d54eb88ea0eb420248538c1248643cf88530c850cd6307833507e153a63ba83f129cf0034009910e91db26d40e688eca9cb53242a485450bfa0e9c83e54e388e61a02a70c62f0c31537e2c18544828303dc0a054dd837e050aa6dc5810b7d484602a921104515366230848ca9af015411454d58ab24562a69c5610f89534610c925ca99f177c2018626a99b18e4805c6df20161b143619378a99710642798412a9931b642a28549076a41f2a63c4770869531648c851712254d0ea01892090df19bc86c886f2685530e2ee8624a983421426854bf9fa6212c45454bd8866150aa5dd2f922d64362a5cc05528a516d641a88a70b6a1a8c38754b78b261742871d0e30a6540fe36f903ea5930b3c96454b5836205a2903c0dd240d52ce02c9136a9630374176848d101a1efa111c223295f0d7c14f54ad84f2440a1e1c441078552ae23184e3053152a623483a107dd07d6151829f03ea197a940c0fd2501529e0d2812ea4ff06b493f54a58cb61a6a9a3c5d7268d528e2eb8660a9431a143304f9986da3e62a4fc0d500d5527639f91c6a937196c21b549985221952a4bc30306a11cbe38283030e5d5256032806306594276773909d2379524e2ad8b488e6f1cdc37e549189d201b2936d26d0bfd523e7f6921aa91b1884122548b844e489e1b2822486fb069c1be4535863a489a173c2e70a694aa60e192a898871bfc62154678dfe519a9b5c6e326d5487607b921c9f1f00a47c7452f8e0614ba8aac2df22a90cd61348334a23f020488f514380b6450a8bcc0d322f1498602d9260a91344640384675833e5142036c06d2196224c00880030ce936a603e8da8a90f011c87554858dbe217a6d8c6e11b613a2e36f8e8aa907154443d54818bf206048bf547f85d20e62a3ec68d018d51ee2138542a6e7160c2e145b7839a15642db430b90f6204c2618b4906160edc9b990a09147228c8d55479817e1a6aa3bc13924b151d609c832ca82f09e419643e187c239ba06fc0df013d0f3e2ec83cf0bf14d16a0b9017072e3e425cdcb9b268951ce3ec83989707153c5c1547187160ca2a37c23b03ed4fe637293f88b8315842e04d1f86ea24fa656c5430a9216440de80c682e3129c255817095ff2bfc6568d1ea817176c2fd52b5a56a502a68ccd1911e30cf4478546d9d7e34421a9c29106a50ace14882b2a8d715fc7545469883a15d2a33c7050e023182621c7030e0a310aa32c6830cc13f0e36490e49caf509435a4e4f9c9e3fdc72e82af1f95393e72782ab0562395a727ce4f055a3f0aa31c37506a151862b08ea8a81b0574a06545f895a1b6aa2ec37511e9516e0dc813ea8b3449417b5457a84a0bda945c0bf05ed00ee01d928aa8ab07b41525453874e00aaa28c0ef025d513e1d98434a89b0cb419481bf027d512e36d9301a63e4c029f3c0bd27cd4bee37192faa7f34ad49fc4cfb99f61522a16d42d168d51262748da8a88f31941b78c12a88b175ca21c66503da50aaa20c34b11e950fe1a0890aa7c312d40ae93e1287b41f42a453e18a86151421b815d219116be9f085af1981056e0ad8544a8770ca4a1cc3a3065950de42a8652953b0cf454e543586ea30baa19c32d286303fc36d542f86ea3feaa16cd6905223192a15c29f0cc950a6089802aa84f13d436d5425817e1a7a812cf0f09d24092656c56d19e532ae6558caca84715842a1542198be19c462c541fa10a00ac08a84d28b4b4afca0885a4a83b1c547e98d290ace34f2a0dc9d328330cf449e4bf7988242045fb541787220e4c7c34cb986de25a2656ccad0ae632e29ccd399133e15cc4c850199352158c4ce4f899f120e441cb8f929f1340641c98f889a33346449d48f1868223c219bc953066e24229d9d3b317c923ce19c834111e52f2e1bb83751795505609d850c9f073e0c139826f04ba375aa09c0fb0db54fa637293e8a8230704197409d83ca0272a07c37525f1503625a8544a8171b9c6864a9b867a2a6aa04c97f0a26263aa03c4b3086d50164c38513132d109622c8753084a4302a01c9130a2624520c8ce810321500624c854f25b9) (q (ReplayFast.packedGroup 6 0xd9c22995992b26506aacccb4b290a565e499833d137956561738c432b2a52143ec959311da0e62acacc43137e260c4718e9b2b27229c898941ca51f55d40e181bf251e4e1e2529386a51f18847b3802500364a3ca238c7cab230d7c63e558f98b60dbc6064c07980e0dbc629558b86ee0dd45e24bc786ee0dd45e3558189e61b6a27ec4fd21e932e665c9576aaf3562c12355758c4255e4a75847d2a4e1a7c32b91bb2ae955de68f8954aaeb1884abc94eb2aea006cabb55758c4255e4a7595812aea3d9c9478025288f0d9c091831297972f2ca23558d8672301aa70c5cb29c14636149918d1a11562e9478288ab13531449055878276141aac0c6212af253acaba8c7caaf3188423e9579080a0ec43329580987f1c0c3828c3eab0b18bc3d9558384ee1ae2ac0c62108fa1a7c38e862108fa55e42028029049255fe0e0832aaafb25e4abdc33d125111062208ecd088e387a220c44b088238723fcc0d70ff25362abcc62108fa549c34f866503e655de124957582760caaab9c47d291a18840148404a55b4ab46a55571833e138c09952a788c64a9a998c07f266155be2c683b8aadb01541f2556b888253643269569900e1fdc21054d988825362ab3c33d1541559616e825f00dd474606b849123a2471aa61c32b0376040a7dfc47321d119f616c867c9bbb1a0ca614dc79eaa498400883ee9b8337047df82731b91370613382691bb91e3e3c78dc11b8d38fe2aa855913b1375e47f81cd119d370e6e18dd71c7e55946e18dd71c7e37325f3cbe706de30c26ebcdc304ca09ac1298dd6aacb09646e455638aba157c6365561839a43c272dc0871cb5557e1eb8600a73f155c9cf45bb890a16ea803c08702160612185c49706153a368038e8caabb148c2e34e8f87ae3a3c6e8555b87ae2ed26f6c5231bd950de1db8bb4a6a710749a98530a6630b5c8a147cd8dbe1f32979c291266142061ba8ff08f5f0acc14894370f5d3cce11f82869d2f148c87b4e898f8e4202720ce971c8205e47994e3f84be09c41358fb89b5f05e471f4dad9c6e3a226d5cdad25e636ac1558daea5e70ab41578dcca40315649794ddf9c1e17b470c4dcb81a2110c24641cf82ee073a44dc89b2402343a6d6cdad1b960ac46ef55378bba54daaacc4ad0a95555e1e9845d0c02466435c55558e02157c42f4a2daaaa28b42aa8a28aaab15642ae8c26aaa7009c25994f58a9253d42a15551900646e2585cb0b14ad4f662ac8555149d28ae51585530a9e28a2515ca2b0aba3092690cd21187615645154d218aa615345164d1d94d615646904427884e16042a14a6594ca4f6468e4a5d94ba29c42a98d1caa9f164c38c50498dba18cc824554d8ab2217aaa5c3bd23714db615c936d0be546b68d68888aa931484aa3c57f0b7d551619e8932aa8718bc4e15541a23204c2a9fc0ef026154e60f08251046954d69018070aa63092413f50478b96411aa92c59b0771542e28b89aca7db145c4d85399827a00941245393aa521aca80cd399203226d29c3c51f0a0d0dee37886ff06f63fc28b5cea722d644324b8c919010e25c298ac5dd259f1a3c3304b1f8a96128c286499185224e1a0bec17d13651f5e1c2813e8a570ecc29d843c82fb05f44d7833d12620ce44a4835f0a5625723d3d413005514ae38285dd0db61a3c391931513561b7c38d8719070a1584a92853b133e16841b391bb11c2542c4c044bd86520cb40df9433237604fa0bed53302fa0d9448c417da62a26ac38093ed136218e436f87a7076e05f458f885f126221b41af895d05224bac20d9083088254d20bec7a7076e4c544d585cd27da26c431c92cf12ba0a4425e95390d921bac3748949132214ac41e87af0fae17c40ff820111fe24c411f8367065223841b682e928fe05f415a452b8f8e215429544bd876e143c25e89811ce6134426c899f2a62154c4b888e108ba04740419393126154e61db9315135617349f689b10c721bf444288570caa106c222953588a625c2967d31513564fb44d8863906c623842a9855d133e2604739850f259e4eec100835f12614b3e37586e9129226441c085930e391e9e98a89ab0b9a4fb44d886390dbe46e474a883d10861f1c42a888b0f4e143c37e83410d921bac37488ff12922644295895d116b0e04592452b85220d5432a81470a564af44cf47a7a62a26ac9f689b10c7246e4421888b107a21543e385cd2a6a25741488655083654fc47092cf130222d473984d9133e047429587a712614b3e98a89ab27da26c431c854f133e52dc4c89539259d22d645a95412a620f444b85541a3ae1b6c26985e100a6507aa9fc1730aa615744cf89812a7b129c269953b8a924a7e94f8542aa6b22d41b188e10abe154c2ae8971133e26042538e7309a60f7ca9a929a9c0338049765539a77226caa9bc68f0c4554d608b9533867a24c2a96c04b01454fb687c91c103861a2445a952d11fe54cc11f862908f64fb2a99c9b30672252298ac9b3262a0d0447f55318aa2156c4cf84a7130154be10e925ca62b4c54a688930aa5b0d044d9552b87ba1342a94c47f1f81549e2ce871caa4b11fc23b8722aa471a3c3124fe1895a513a6e1cfe11b8637527f0cfe104ae09447e64fe19f7e098c7f04f2d8a460f9277cc1a503523cb25d5c1a5033a06a477c4b5b95260bac5934b0196022d6c1488baaaa43) (ReplayFast.packedGroup 6 0x570603080e5036e102c70d8e1f1c4a42e432055bf8336067c0ce8e091c1613e407e813eab7b46d47105225838204fa126c24d03c20b3c23180dd08fe11e47118e1d010256f470681a32b724892adec08108c6017cade87f122c2444c3f68231035a06a418a8e090c1a382aadec3a12b770fc4adcc60f1c492a5e019874c859707c40f582cb1c3e118c02f8e25066a2a5c7065505828a382254bc1f103d60b2c07391f31c3e384c03f806529da1a841b090bb20ae388c1c588a11c2e203416b95048f1b119c713420783d6383cada81f11c4a07cc20485fd1bbe47cc70c80410816384c0ef8a970552081c3c687a32b7206d40d88e170526382aadcce1f1c4200a470685b315ae17142c5858f0386101457283611c2e0904ac54a9783d607c470795b51c4a07cc20485fd1bbe0bdc7098e0f1c2a0b2c1558a96ab6b07cc0f88e1303f2039c70a82cb0556102471285fd1bbe2a5e1328a96ab67039407395af9c1a362e1cb8e14917b40ac45e47e583d609e412247278722385a2f6c39d08c6190419a8e1501ba1aa42f683ef0e4e11e470e94d91b160f0a393c0e500c2394c0638e09036e22f22f6c5ed00820e743f587e5078638743f987430fe221449328da50c820cd423c8e150d521c9c321526581ae01aa393c60f1c2201943f9874322c2118c02f80dd0e4e49946d280e5018e066c0da87ed0d9f0b4470b433587d638842068e19073a039423190d11c1e377c0208269066a384413d91290036091480789008c830fac710840d1c320e7471381c90d46385486886cf1c1d0fae1f586408d9f09a4367464187ce143c20743eb81ca0184231805f0092190400683a11c3a56ccad784792b720fac063819b036e06d47118e170b5a42b470a95b50ee21bec40e851aab73039423183f509c6394c70455b380920f9c71381c90c0e385437d807904f618a44e24641ab66389c3038f1f0d461fc442882c90df6092c12e82690c82384470785e92b6f07aca4555b381ca118cad783ef09c6137c7048e23036611fc8ef55af81ca018423187ef22c2432c40495b32b6a3854ad795b0ab6b039403095291f9e031c7298e231c2e06c47048f5f063649faad9c7ef103611fc71184df0b5a1bec28d55b181ba1aa424855af8b5a3eec71155ad9c42103470c52658102387403f8e130392183c7138e110cb6465c1b092948d9f181c6ef8f1f0d9e190a903c4770a551eee1d0839f1c36102470c46f188ea18a21bcc07f24c90ade12c8e24840b095435380dd03f20b7430984711ae235cca7495ad0f76202443082ed240e124433f83790ae2155c38491390f6a1bbc3788205056d56b6309847122c245ec1f8801322b956ae06e82dd04ae4b6aad4c4631c3d569e29f8c98ab4b1a943048259059e01740ef800b002600140f28e1305420a9c154835b05da382c3dd916122ee3c7c0358e1b1b4a569471184730352202aad2c06708f6070c0638e1f01ca119c9e0819d1c1947b68f6956588ce387a8e4c3150719469e39c950290170b3c88791c903ca383c0c5d1a71c2500f6304803d2ac9050e05a8e1f0392386c0c5880b0286385a405c1af034e388c29f8e0a83170eb423a86a5215610f421f864b091a47b4417880a8287387c0e48e1b0d4a182405a819b059e062c70581a50352382471185030a7653ac0a183150db608dc2ee879f2992203421f92068317182405a853f1c4606b40d18e091c1a03f40c58fd51c2645943cf880d0faa12442b8867e807b0004005803cab470204230806ea3d3472c6d24b31966205523dbd1e91c111e9638585a68adf38940e4c26f039112061ca8e168393181c16986a701ba118c02f8d711ae607241f887f122c2214441788090c86191c240867f240e12442ab948510fe229c42a87a50fda0de42b890ee83931a9c16980dd0c0e118c02f800d03920fd43f8916110a220bc40487ed0c8e19fc903849106f215c42ab88988393003435382d301ba181c231805f1ae2072440488610fda481c248867f0aae15bc3778379227107261ce8e190026001c00686a705a603743db82ed0552181c231805f1ae235cc8bb917b109e01ac11986430c8e369470885e90092568470782ab1c264a5432584810faa1fd43ad8805240e12442ab81c90ade14548ac55a184f2483a3dbc60705a61a9c06e84630f761edc3df91610fea203478f83f5090219fc903849107360e842b6864b087e387483e8e228cf3385416986a708c6092c06e8e252b42568c3de82ed05520e441cb8e171c1a06d433c55a38fe21d0478f800700d519e696d8e1103d6181c428882f0c8619fc2f4870b0cf20e2c70c835f29ad56860348288ab3b0e5c706559984ba3892431c67f1f3a20ac43155938d46387aabac1bf021e0e2a9c3c35706d20a7a947c2f50d7130fe3808c3ea31f188423e9575231e1014a759386a31f55d40e181b5231e4a3a9c3c0290762092433283850d3d4a3eaba81c3037e188423e83f9251e0e1434f93872b261b6427984ad09621994855959d2b31567e46d88e10a2e23aaaccc065005608ecacc83671a315666032802b0476566468c559d80360f54a46959b80ea1062accc0650056048c0f58312ab2b0144091541d8e221b94a0e5593aaea070c0dd8ea90d7255d4947838506fe310c0e195870c4211f434f84071e4206fc9c3836d0cd20b84ac086572b2a))) (q (ReplayFast.packedGroup 6 0x13cc70b8e270e1a06ac2f68e2109c2065419a882d04a50cd600790031c261f44713847309e6385c3868e25105e0cd423a8e1f1c3a1a8c33e47d1801e11f43b6820729191db600784f30c82385a1f5c00f09e6385c1f5864184f657c21f5ce2708e6003c2798e170e1a0b7c70481ab1c4a17b471084e11c3e1a8c4314335801e03948f942539f3a387a0cac00f09e60314103832b0485003e0ca8e21001e079e2058e1a801f065471095c11c46103470c86411c223894072860f073a11bc1f891611012003c7048e5308f2387c70e83351c2a037435494d8801f3844129824b1c4a183c0ca8e21081a38641ce95c11c4611bc1f887f122261fbc865831d046a003c93f41959c3e1904129824b1c223894072806107d6386c23e81951c260b540f280c71ca606dc0da81b11c12388c70b8e0b03ce1384191876d0fa2192c301870b0d3d1906320840d1c42389420486479c3e0fac70d46419c4a3844713860905ba094c12585350c8238848c6827d1c2a1bec323884d22561fd4a8782332bd2385cad2864b23d91906712840b1c3e190470d4535ab263892129ce111c4a039429a8e27113e385486891291c1e01241298ddf2b26214a44fc89f1c36389435282591e9a10248c6ce0f1bbe214a29ace110a6a385444f8e1b08fa039403092c1018d227e71282590bda38841f58e1e8bdb38947a68e1f0816383c2f68e1a8a6b389429a8e1f08160cd470d45359c2214d418a8e2100c23894a948e2301ca437c1548e1f066a386c23e81951f9e1d547298e131c2e06c470481e51c1613848c645359c42018471295291c46491470484e121be0aa470f83351c3611f40ca8fcf0eaa384c70b81b103ca0c8c8c68e0a89e714d40729129049609e47078e2509e6386c324ce1f0bdb17b41f595ac8a6b38940248e19008e383c27982691c3617b470f44f380c203940da80c71c3e11f471386a308f6388c22f84f31c2a09bc06e95ed0df616b42488809109e192416486030fca10246ef44f380c203940da80c708fa09ec35994ec80e713ec70495f31c4606b403380731c2214d412d8e151f9e385c92a80d71c3d01ce27d8e092be6388c0d684db0266432c39f84f321ea227c71395ef291a38541258072913f06b409990cb0e7e1dc4418876f0a1e019c23995f91c2a03a47e791f31c2e06c444f95f51c1614a499e857aabf3035413682d322a60004035533d9ae235cc0e380672bee180c712933d1f9e385a99ec473105e0b7c99e867eabef3ffc1228e0f04960432afac3911c2a1c2caf78e270e1a388caf9c4f71fc557be07486211ffe383c01982671c3e035c8f991cf0362382a960c1b50e4d065623e80e500c23f2470b80c71ca60b6c0db81b11c12388c1918f5f032a1dbc88992c11c1e57bcaf8c3911c2957be13e82bb21bd06560ca95ed88163882af5c60f0c12386c9028e26abd3037470f55e7872a3832af2c34b02b1578e0d5805b06463de43f6917322f6003c11c4f798012002c7bc476d84721db468453178d4e4c5a0d0c19f0342540670487bf864e385a0f1c07f0c42386c02f8e25019202fc05e81e31b4a03943aa8e1f1c1a385423186a9059a0aac132910905da068c3df8e23101a56fc9538e2083c73894064803304d601ac39c874103c61ef470a82cd05560bb4789c6a91c3d078e70f81e308c6119c70d86211c4d078e0748e0d1c3e032405e87670fd200cc301807f03c6386c39e889109b6004478980b305ae0b6470b8e270c3a4a5c70484e9025a388c18a8ed0a52f0c9ca1881449e270164874883b1c1206740d08e0b1c2e0c9c78941e381d2383470f803324ca180c0fc87390e821d0c8958851101a078c70886211c4e389413586a30c864a5c6ef9141880e38820f1c1e305aa09441194b3181ce36940198e1f019202f405b846108c611942338e1d1c36388c713850329d62cc4310831504ce450470851eb81ce369401980e91c1a387c064819f2bc638448f5846108c6579470e8e1b048a0924a75824b062a136c0359119026547ae06480e71b4a03a470695e31c22067c01980bf23d6386caf382450492092c18a806b0e721d9c09984db261547ae0748e0d01ce36940cf807f00b2387c06480bf017a01b4274950109b6388c39c874322ee20ec40695c905b2385c71392470e2e1a848f585a6abcf03240738da51c3e03a470695e31c2207cc014819f00b202fc202958109b613f471095011c4616cc39c91770ece20a4ae481330af6385c18a870b27ed5796230846308ca387470d8e2309fa53aaaf1c19f05aa3df2af0c6071c49541626d84e92a0918360d681a903463824705860d1c1947de36d80ed004a136c032861d048a0924125831502621dc486587f30e7e577c70d931b205647dc32b94a91c39577e0dd847d018e47a6ad980c923d1423e3f48767211e0c5419381331c11423e847907f1c36180c1fa55dd9c421bec48455d19c4a1aa417081c701d601dc13795d0abb7140c71151d388ca474aaecd5031c49575e2a485a8abab3df470855d3aba609bc71255d39c3e039c70a80771c4a1aa4ae8c6b9120d573e32582a6ab9b56e43a2475580c21d52ae5c38125030e4c70b510ba50214fc1b1910aa40709cc1f892032395572603f82d70fd9571e1c98e0c9e93475c7a455c580ca53ec0358e0f005a07ac01a802b23ae3862ae1c01b2251) (q (ReplayFast.packedGroup 6 0x36c0368da501b238840108e110336031416e82d51c4e384c20683f51c321fbc8b0882b101215ec24584910e16110435094a489270084adc8e108363387c0868e0d08c6036c0108e1105b656e4af1410d9c3e118c0108e11001e06c40db81b51b4a382c7118e1701ae13a444e40d99c3e118c0108e1109c60364706800f036206d46d28e0b1c2e035c44e40d989c6387c23180211c2201740cd8d7301b616cc06c877122921fcc406881d07de0fd47ee848b254e146428d800d0ab61fb4167904881b300847089571021a03621f5c0211c22097c1f58e2323961ce48bb87671fae385c0df81bb1c12382c2708f5f294d081e0108e1100ba066c89b807d1c1606e40dd8206807b097c16e803c87d70084708819b0382070c70492551c2d081e3db8e1681b30c8c70b40d5854e10f41a284928043036406a8767040e385413d80211c2e571c0d984f310c5030670681951b49008606a876707d603640cd81bf037604347048f5f1c3603040978e2700423d9a103c397072238340da8e16821b066c0df81bb038638247af92711c45035606c873901aa081c6d240d59c4a03642f680d51c2a09dc0868e0e81ab0354a8143eb81b20fac6d28f0304ee385471280d5234e036478182771c2a0c543934f0387d6369418a85ed1c1e00cc03887390ece362c70b83150ece571c431c1b30362218a393c7670e4e362e0df81bb10c73efc7044853832a56ba1f5c0d9040f06548e88e0c81b34914429820701b2386a103c1951c1a17b406282071b1503669168315032a38344318e271c12066c2388f1f0e7a385406c82d307d63c0a78fc0bd2b85224e865873f2395218e8aa80bd003644a4429ce091b4a218c4298e0890c738340da8e17036e388c0d88e0b1e3e091412191550c060c54713912f08e60b7c3b78893105e03544314f1f9c1a06d470b81b11c1617b40f891ed1c25214e6d285ed01a6214c713915503d6383c019806b0e721d9c940819b037600847af812e90a7369406985ed0336559442993990002000c01991431c1e0b4c16c92811c2a3c7c70953998bda214c069819b273201ac0049000a73301642f6819b01a6214c8e791371c160b7c0dd8e168cfb00cc70743eb89b617b405e83eb1c42138c8948e1b008e0124ab98e0f1c3e19f471343eb8816386c2748e2303860fac70b522d817a48b22f6c5ed27324b02a20c7710fe60fd22f6c24b048607ac2f65399a7320904712873d04de38529ccc7e50bdb17b470752c1a582389217dc2fb1c294b061398da4a2ab0914a468e1b04860c54301819b2582388c23792451c1213a48aa5245837e06cc922533d9c464b060e192c09b171cf46c552c1836e49169408e0ca3db0d74a2051558266394e3b887f30c81218e8aa8e148c8313a41fa40c1849619040da80c11c19190670b864110c5377e39c876707d9218e6d28e1705be4a0470681b1036e382c711847310c600cc70782771126035470a486383623d7c125948907d903060dd8e0b00fa47446d280c11ca6218c6ef51d184f6362a729c1c31c4611cc0dd8e0b00fa3d7c0cd8da501a60304a248e531c3503060608e2490a70c5405e824329de091c0f58e131c1e01fc16c918d10c6214c6d2518d8636385a781d2611e0601fc0068e1307ee180c8014fbfa25e382a6efc1eb1c1d224e079807d03360c6c8a140c1818a02f40608da5014e0b6416f82d31c26385c70a81f11f9206fc0dd81c31c1a38247058f5f1c463c7c707803304d601ac8e787390e820c543b388510492224c939860309c2386c71084071bbe564c3214f1fa58a0dfc7d54e5380fa36a43a884e1006a38842038e18917b019c063457185ba097c22f847b08ea19fc7118e1f1c3a035cad185710921227e303953507e9218e0da81c31c1a3efc7114853847a570a010c1f11c2607ac707802110a618840f188bd1c35214e0f88e1303d6383c26d802900421ff470d84e909c6388c710847f20561c5c8f58fe301d5213e31087fd88fa10123fac2d91c4e0b3470a81e323d51f7e0f8873c8e8b097c30787448ee711dc711473d81ce09ec12291291c4a011c024900f0092011c6ef8e0f04f609a448046779c1a182e19392808c0b03a4729444f88c600cc9328743101a1d0442887390fea1fa406b86051c4e1a8c3038f1f09221234321873d22b60e742ab8e1d089e11dc3fe8e2310aa15b433b867f05b21e2a302c0c508c600cc93287390fbe1dcc3f4847908fe387471183a122b652a427484e50c06182c30284db1c1235c46b9813f2732516c07683271c16343c70b81a70a5a0d240a991fd083d20b6704881b864e1c9a3e8c0650db6475c07f9085096d1db623e86988cfb16cc70c80410cfa386c233876d1b4a47443ddc6a31c491db606d84671b1638640fc827b29da1a8424888090fce213c3b68e1d0f760f0c712476d88ea081c1228e250c06377c321467d89c652ac3f787f32196206c3a192651b4a0654706819f0b6604cc19c851a8c9309ec2b7c56f1c29191e0ca959c8bdb09a471243eb832a571a19ac3a107e10656712800f032a386c19a83eb04f2192470744f3863638221f5ce25066a17b47108647032b065419ac24b1c4a3d341348e0e832b003c0ca81b3066a385413d8fa6866b0cd40074195801e03940ca8e23036e11ec8f9433589e61c9a0cac76d1c121f441f58603001e) (ReplayFast.packedGroup 6 0xa7423e847b1c4e388c16c8d0f1c2619f61ad8e0a853b007c00795b3018d01ce70f80b30eee02b41938e09062a03b409690cb0e7e01a41af83810836009c00f8025001e0a74713847d291a1884063824b0ffa57dcaef90d30962141c03980ea853b02c400c80250cd20b646ce8e13053a1c9c114867c8eef106c05880ad004a09247b387228e57388c6878e1c816302b40588e2705b2384c8cb82df06ae385a0f1c777026902c605680ed004a02c423e847f08f2386c7118e1d03c6092418a872b1c1213a493f8777a19a52a2395c025015a078c12480ff064e385ca47880483c702c423e8e1b08f238741d0847f1c4602b405b80ed0c060fc43f5912703c60d1468785790202382a0f1c0b10d2a180c23c8e1d08fe388c23e8e1b015a03b4012800f054e384c16b8e17071e47d418a87291c1102c605680b7014e007c012800f018e02c41538e13059a0b5c70a8e170eaa369436786030c3a18840f18e251c36383c96283150db60c9c90182730202382400391cf1c151b3e34c82f5048902c600f800f018e02b401280b10af2092434c82450d3e0bd41c086cf1c2915e630e86da8163009c1a280ad01da009400780ff096a04042588e09087a382c70e80b10c06188470d810d113649a4711410d86c24a541ae40b184921a7c1c0921b06b902b670882db05aa385c70983571c220b3c70a800f015a1d546d282db1c2e007c7e78e0d1c3e0b5470982dd1c4e02dc0538027004a0a9c32c838b263e1c5c40e868f1c4603fc3fe8e092922386a056ce1105b6385c00780ad07160b7471384791c3a11f470d83a108fe388c16a8e1305b6385c05b80ed068a0d6c7058d0f0eee4584add40ad85ba389c23c8e1d08fa386c1d0847f1c46387c16a8e13059e385416d8e17016e02cc05880ad01da0094385869305420a9c15d834506b6383c70581e10a5a343c3bb877b0e5620c401985791b4a16c4086481d8cb21b6a403c4790cae3f623f3c3b708310f0e2338e1d08820f0c326839f2ad115c630482dd04be08cc3cf880d0faa15c23dbc64d1c25146e449812c802300cc12580c1001e38943db806b23e61ce407482f505de1fa43b388291c1a1f9c70483ed0022146c8f5869d1c26427cae5907e8fcf38343f39280900b0b5c70947e7801e0c9c76893f71c461c2c23281a30b6215ec26d929703e6187412443ed9c1a003c0cf83ed025a385c18a9591070d1f7e0d5917700b60304ae48e130e721fa40078009002220ec16d82d11c2238543ef8da50a36400c7ff824b1c1e38943db91f3072603a470647b788fa113c70d451b8c0618844488e1a826706ac02d80c10bda1c9c39c91770fd21d9c099812d09b60024008851b1c4e55cc70d84631122572430190031c251c9e06091c68bdb06ac02d80c10002001c0018033025a383c3b891491ffe1fcc30188911c361884713851b88ce0b7c3f6451984ae527a240ce1b2bc2386c1ce846307e2458440487bb1141108623b800f075f1d5420942998fe6386406083af1c36118c953839d05321a8435383f109be389c3018e23248e12021d7c5b3075e388c23283ebab6238921d7c5b31c4a56c423383af1c4d0f0e0608e1d0882118424543af80ce0e5470b95d1205508be23e822d801e1d52103c0c11c22386c0f0915d0f3e20340ca8e0d0f764a9a0f3c0d3238d06e613d862881b338942278e0e80df01fc1559108807b49841f74021801e0b4c3aa8e14801f387c00784652679003e70f80c1004238440cd8d73007a003c706806f1b4a06e41038e17037e06ec0e18e091ebe388c2d880d91c4213849418f55025e0b743b8881d1062146c28c8f9d1d361b949f240d980de369406c81e6840f003cae341b99c3e030406c8e1b0042384403e80ad1c1606e40dd81bd1c12385c71195e309c257b2037ce1f01820084708806f00fa00040048e0b037206ec7048e17258e0eba037ce1f018200f40108e110336389412f806f05b6385c0df81bb1c12382c0d9d1cb0e721d9c946400f9c3e03040108e110336003c0d981b51b4a38249958e168183035c06d80c0821b0654706403d8c06036470d8e1f00423844062803d1b4a065470684090816389470c8e210c1216cc713810d01b2386c70f80211c2201740cd820729d6136c1168757107620ac402848b087e42ac29385950aee388a116c0d91c360eb40108e1105b60b5470b8e130376070c91142079c3e0084708805d03363874220839f0916202440388050fce1fdc41d83c308420b541678e0f0c96384c70a81ed05760a8201ec03d0042384416d822f045a385c4498d8a807b180c0108e11007a3884712825f07d60004103403d81b2386c0108e11033603142038e251c32097c01e80351c4e52cc086c07f010201f47098e1d1c1653ac32d81bb2a4e1a7a06cce1f0042384423180d91c1206fc0d98e171c1a0b6c06d810d1b4a56e4392849384be38920d8c25b0e49043670f846301b238240dc8e0b00fa066c0108e1100ba06cc70680db037e385c16d875710561fb48b081c11c4603148e986a10362388426f8f9d07ea3f7438586030d3a389a06cce1f08c60084708819b021a383406d80d909d2388c0e181bd1c2e382c7af82db064601f48a141b1881a389488e8e1881b3387c0868e0d01b6118c0d88e170376382c6d484931c3e043470681b11c2e070c71185b108c6)))) (q (q (ReplayFast.packedGroup 6 0x386c6d286130361094e22f80bf013a385c0538e1100ba03f4705807d00e61d5c3ac87ed0eb644d4889882f22c21fec0588e2704a611d470d86130526004c8ae824b056e3854192864b237e19ea192c02506ae0a9a149c45f07e1094e07e8e0b00fa01cc22f80a71c2201743ab91350eb61fec0588e270fda458407680251c3a0a4c15383451a1e094a149ce1d1c4e117c03e807300ba1d6c3fd87ed22ee458432581b90a5a094e711847b1c36184c19a41b988be108c1d0839f1c3638642048da51c4a097c8e540b188be03b4012847d08fe11e470d8e231c3a14b468783a1037102760538e1100ba03f4705807d00e603b401281a701620b5c1499135013a117c23e847f08f21d6c70d8e231c3a1fec2968d0f07420d2c1298422813b0a4c89a80b105ae03f470580a71c2203fc012809d0c06055470d8e2506421da40d3807301da009c0f2834b06f245940ac84690f2e149c70e9167087a192c14d4321801e096412f8e150eaa369204ec293226a02c416b80fd1c16069c0538e1101fe03b4013802508e61cb404e8e1d0ce6486c8608e130a4e579204ec02701620b5c07e8e0b034e029c70880ff08e60a4c3e9913501da00946b8809d24361a7c709870b06960df436d8159064a0c842e4852e813b017432586db0cb20272396c0b105ae03f470580a71c22009c07f8473052644d407680251c461cb470e8d0f06961da6709881d24351cb670586730e1b151421e467380ba192c32d809d813a384a239c4731c4611bc2358e1b1c3a1ff440386da88e711cc324d5a91c3511ce28187fc852702c416b80fd1c16069c0538e1100ba01f407f80730eae0a4c7118e1f08c6118470d8e1d0a060554a7543198cae1b6a149c4651c3d02c616b80b084a7192c90d8e128163389c07e8e0b034e029c708805d00fa01cc14984730eb21d5c3f691131056458405884db04a6386c30983f7002647ea129c4db01fa382c0d3850309f6388c710870d04a502c607e8e0b00fa01cc0d380a71c2201742398759105e444c18c8e230162146e3048e2481631c340538e1100e60094a71864b2436384c5f7831501610c660538e1100ba03f4705807d00e6069c23987ed22c21d6488980270686386c3098319047349ec11c447381fa11cc238846d1c46386c70e90d329d502c607e8e0b014e384403980252436384c18c80b08527180c71380fd1c16069c1b680a71c22017403e80ff00e603b40138019004a1b6c2ee85d52436384c1ae81e50696146c149829b0552193470e95650eae0de489a824b02b208942938e0f218207fc71187210e1a314a28dc07d00e603b43d49167226a46cc0ac847108da149c70d8c991c3902c60d3836d00ba01f4145834b17de0d745e4879b22f61f4c3f6867306f9029e00780a7064e385c058823f07220e4c70a8fa71c1902c616b8025048a092c0588e1b01fa382c05383271c2e069c03e80731c3e118c1c88e151ffe09ec7078da5006652ca16cc471049619246d295e10e5902c607e8e0b014e0c9c70b80ff0db604e4013861f0ffa53ac2028e271c3a11ec711854b0e4214b438689a8814f03fc0128249014e386c056c61f0db5029e07f8025049215e4713824301fa382c03983e7014e02b46d282d7016206a471184771c3a387c16c867885af030470f41b988460d14ae740b18af202b46d28e2708e2092c301807d0e5902b61f38195037256ba053c0ff004a09242bc8e270486029c6d286491c3d029e00f800f018e032407f8025049215e471384710486092c30180fd1c1601f4039872d003e003c06381a9033a388c7068e6d1f8219e2039c025015a0b5c713851b049201cc70480ff0af101ce05882d71c4e0094056851b04921a4434780731c3602cc07680a7001e49cc0978e2309b6138c2d38e210b7a0fb2053c00f01620b5c7138025015a146c12486910486092c347860300e6386c05b80a7004e00643b890cb0fe61cfc1f8864107ea001c1d0839d1c46136c271806b1c3a38642d485a71c42369429d853f1bc23cb4a56925c8a370b5c71380731c3602c405680b701da003c18a851b0c06187434786910af24c7c07f84b51c1216a47118e5324fd146e18a82d71c4e02b405980a701da0094122824b0ed238541688e17064e382428d87778c8e36923b4cfff04f6383c6d280111c3d0b5e0398e1b016202b405b80a7004a19a41698e1505ae38741d08723048a09ec6d28e250c0e480a16cce1b0492090c9628603049606e47078a971b490b5e16f8e1700e602c40568025001e0b5c124953707190b5e05882d91c2619741698e1505be385c3348073015a029c0128315064e1b6c70481011c16188c1228fff049609ec7078da50066473a039c0b1015a01cc70e829d1c4e0b7c16b8e16853b009c310865705390b5e00f800f00e6387423a80c7015a009416c82d31c26385416b824305de564414f42d79c3e01cc70e80b105b2384c32e80ad016e02cc05380ed062a0c9c36d8e09096a04b485587710f7610fc9ff4073816202b405980a701da009420d8777062a0b5c70b832700e638243b48e2705b20b4c7098e151f56383c39182450e7a092c6d2803323ce04b23b4ce09004e18843fe84b123ee040a16bc0b1015a009c16f82d71c4e384c3108659053b4c7c3fe4073868a1ddc18a80ad016603b41938e0900e636940968769224e) (q (ReplayFast.packedGroup 6 0x38240d2807300b603540d88757219603b40128249062a04b20d8c0a50c9103560a380a51c36027400f8025001e035416b81b104860c5408184b509620a7422f847108de031c7138e2305b31c5c9f3429d813a38240d2807d00e603b48a141b19c3e08fc06a82d70c06027470481a500fa029470d805b00e6118c16c875b1c4e1fcc3208ed11c4505460528e1b013a382403e81a501da01cc8b984e31c4213a4711805b2366449c1ca81511c1a05cc9184143814a386c04e8e0900fa0694076807322e6138c71084e91c46016c8d991271fde05cc1ca92311c19035670b80a9814a386cad4809d05ae38240d2807d00b601cc0768757219603f409640a5814a02a407e8e1681530274704805b0152050c0d88e110536382c0d2807300fa0b5c3ac882f2366449c71286211c4e187c30180a5062a03b40138019003e00940079593070e0d1499080ad096a056433f867b01aa192c64c870b0b521caa14dc10101590a6604e831d1c1106c604e8e09063a0292054c45f014a02747048e1f08c238740d880a884a7003c0634237806a03043fc848d1c3a10fc61b41b986b6384a0a1c0a5062a02747048025049202a618e8e10814b0274704805b00e603b4052845f08f611d423e8e231c3a387c71381ad010203043ad9173101a138471084071c32389435194d8814b0294865873f046e36940548e1102863854af495d88363027423384651c4e388c14e95a70a56040a0a1c025001e06c48f995650286387a054c2371b4a0294865873f0ede444c039814f0372385405481b0846f02943b8880d032a10242058e0d1c3e388414c8e15036208bc3c641b980e6124c002c00500d5053e12b8519000b001411840a5813a382400781b9014a02d40d6819f034a06c47118e0d1c1638540ca81011b4a053c708825704a608dc73688bc84a7027470480ed09b604c211bc1b11c2a01cc013800f080a180c0aa82371c4e1e7c353880d0faa124433f85ab0f49053e052814e8373027470480ed025906c604e8e0900e603b400f800f018e1d5406480e91b4a38340cf812d2286432c000949c829f007c00780c7013a38240768027004a06b40cf81a51c46383470581950e7636940568245080a092c26d95412395050e2308e271c3a188414e86ce81fb027427940d588f611d4711852d1c39029e3108249080a0c5426d8d08813b007c00780a71c2206c406380c904a6053c71381b91c3a035470686051c2a02740a18e24813b007c00781b1018e03547068e6d029e389c3028e1508ce094c064809d1c2e029c70880fd1c1601f4192880a81ab053c713956501fa382c0ce8325037238740a78e2704a6007c00781b1018e03240538e1100ba01f403980ed004e00943ab8759226a20bc14d83790d02384c32580d4864b053c71380a70a36384214dc0fd1c1606740538e11029e389c385851b014e384402e80fd1c1601f4039801f001e06c406380c90eb220bc3ab9135037238740a78e2704a6027470b80ed004e451418a838f068a0564293843d0c9614d433d41b9829e389c129801f001e06c406380c9014e384407e8e0b00e611b40dc8e1b0c260a6c706819d29d10a6e0648293832a4b6c6d241b983721c2c0a78e2708da094c00f800f0362031c064809d1c2e029c708805d01fa382c07f8073004e0a4c20286030db617747129593223e19fc0ce88611c1a45ec30282332b4a3852149c1b90e16053c713846d003e003c0d880c70192029c708805d01fa382c03e807309b6434c71181a90a5a1d5c415857c8373053c713846d003e003c0d880c70192027470b80a71c22017407e8e0b00fa01cc07681b91c360a4c09c90d3071e388c1a281a92246343a149c1b91c36053c713846d0836094c00f800f0362031c064809d1c2e029c70880fd1c1603fc03980ed004e101430183252bae388a0dcc14f1c4e029c70886130699053e129801f001e06c406380c9013a385c0538e1100ba03f4705807d01fe01cc01381b906ae192c18c8e1d06fa11cc36d8659071a384c18a813903ca47fc3cb917b22ce1fdc3f6829b029e0a4a1bec0ff06ae0c6470e860302aa0d3470d43578372094c00f800f0362031c064809d1c2e029c70880ff01fa01cc013869f0d36180c0aa86a11c360d3470e870d086e10fc7688e1f062a118c2469253046d0d36129801f001e06c406380c9014e384407e8e0b00e611a4a74819d1c1a06543928da4864b017403e81a9228a1d5c18a9135071e0d1468741b984a6007c00781b1018e032404e8e17014e384402e80fd1c1601f407f807301da009c012870b0e2e1b6c71181a903723874235852d0eae1d643ad91351056444c3fd8d0f0afa0d1426d8293054e384c93a91fe8527192c2ee84230ffa0e8470d42538362029c70883211c4906e632b870c8363029c7089599014e384416b81b11c26117c02e80fd1c1601f403982531c3611ec23a847d1c46387471381a90a5a1d8c326875b0e721fec0dc4253814e384416b81b11c26079422f805d01fa382c03e807301da35c46b982531c4e11fc23c8e231c3a06a429683a10eae1fb43ad910f226a45843fd86110c2a343c0a994a9083e0d3427291fc84a7079422f80fd1c1601cc8ae86130f3e0de43f981a90526388c1d084771c3906c622f80a71c2203f4705807304a606a40ce8e231c1a11fc23d81951c4e) (ReplayFast.packedGroup 6 0x1bc3ac87ed1fd21aa48db9161052a0fbc1f8864f2a0a139c27284e90eba38241a387be83630544306414d9c2a1aa4af4847d08ea389c70e814d03d607c47078e1304ca0a320a6c4751c3a11ec711847d1c4e57a400f8249048a092c0a8814d0eed05460d681af2a01053602c808105a6117c98b94b31d7200b41d290c8828701a4711846501823ffc707803301fa11f423a8e271c3a389413586a300d61fe43a18e19101a12442d6914080d311ec07e81431c4211ec032800f018e01a471241458d5238920a1c47b080e13dc70c94eb006a387471280fd1c2a09c435487f881fb003c8f980119ffe383c01980e91c1a387c064801f01fa091c83f824b0022384c0358e2723d61d0c3dd8e09101a22840a68e2281fb38940748e0d01fa182c70440fd81923ffc707826b23961ce43b380e91c1a0c548f5912f1c26382c1c9900303e2385c1778efe80d3385413880690a1e02ec00f95792bba0a2411d8f490831036601980c903ce01ac706826301d2385206ac01f001e136c2718e09064e0512058c2572bd245dc8e540a9862a04f2052c5d70bfd01ce00f800f1fcd01b60368e1b048a0e74039409d84e63892039c6031c4a387c0608463240501b612183271c12091418a860300ca007ca4680af015a389c712873d2aca564c6d2802b04e6387c01680c10e4e473c3a087431c16214440682c9091a388421f84071c32110423a85410869007e01380a51c3602a47058101003e117c238846f08d2389c7118e1d0a7e0c6421e401f80da389c06a82d702860274704807301da007c0588e0c803f029470d80d91c22007c0368e2701fa388ca948e1502a206546d295b9259105460368e2701b2384407e8e23003e054470681952a52369412b8e1482a301b471380d505ae050c04e8e0900e603b4058c19f1ea901b616b8143014a386c04e8e090032054470a8e1f0162092c0d88e0d00da369411cc0e7225106c6058824b01fa388c00f81511c2a050c06c8e1100e6029470d8613032a3f040748da508ee4a2c17f8fdd04a2387435087f11c1e20bc15d87b70cf502c60528e1b01b2384430982d70286027470480730162067c1498e0c82a3029470d80d91c22184c16b8143013a382403982b70162067c70681951b4a56ac70f414385ae029470d809d1c12138c71084db01b2384407e8e2300e6050c0cf81ab1c1a385c0ca81591b4a389c12d92da8287027470480d91c220c7404e8e0900e603b40a18e2701aa450a0a1c0d91c22029470d809d1c12016c039861302861fb48b0917b0471050e0528e1b01b23844309866901fa388c0548e0b004e01fc04088b71c26387423b853f087a197431540d981fa388c0548e0b02020274704807301da007c012800f05ae050c06c8e270af2035423f8249018e0c548b981ab1c2e1c5c8fb829d27cd03660a18e1f01fa388c16b80a51c36027470480ed004a05446d2806d1c1a036430183f50fde1fcc86587430362090c18a81308363092c8e540d982a236940528e1b003e0094122824b0cf23ffc06c8fc08287387c16b80a91c16040404e8e0900e603b401281431b4a0654706819f02a2389c2bc80d504920c548a14151814a386c0128e250e7a072470a4143814a386c04e8e0909c6388426d8e1f01fa388c16b807301da00940a88143033e06ac7068e17036202fc14c429d82ce0e2a14cc0fd1c4616f400781da8363136c0528e1b013a38242718e2102b2389c00f8fc10add056623f87171fc5054607e8e230152382c013800f0102000470e91c708ee14fc21a87430b4210fc40691f08287016c8a1875b0ea20c543f980070492180c44840fd8152382c08080a51c360274704802509d205447088159062a092412185790496389c07e95e91c2a4b1413d8e0f1c4a3694019889e81fb02a470580fd02b20c547808e1300fe050a0acc1511c2203f404e8e09035a029470d84e90152382c080807301da0b5c8b9807f0102384c70e835b232e197436d40fd85ae385c0528e1b01da027470480fd24fe1dc43f981511c2206b42748073004a45cc00683f70c060cac12441518532029470d81511c4e184c04e8e09035a13a403980ed05ae3de48b9415182a203560548e0b004e009403f80811c26035470e415185ae050e04e8e09035a029470d84e900e603b47aa40d588f2196c1538167087902c63ba94e707ed02a60528e1b013a382402d807300fa069406a8e15016257a430180a90e66388a054c0a51c3656a41928e270152385c38b80d51c2a007c00795e90286031c04e8e09034a01f40a3805b00e603b48d9912702a20c541c7834502b2040c29384b127cd054606a8e152bd20a7206ac0d51c22027470481a500e6003c16b81430eaa3df46d24143864a389c04e8e09034a01f40528e1b00b601cc22f847908fe1d6c70e8e230fe60e8427483ee8163027470480d51c220c740528e1b2b5238540588e172bd20c94713809d1c12069403e80a51c3601cc076917309d2388c35c9246816357a41928e2701aa384404e8e09034a01f40528e1b00b601cc012800f036246cc44e814302a2449c3fb84db09d2138c70983451c46388405882a70c96196c70e83a10846149c2d085bd2bcd0c9616b809d1c120354708831d014a386c238809d1c120694039807d00b61d6c3f987592226035470886130471035616b807d013a))) (q (q (ReplayFast.packedGroup 6 0x8400980e91c1a387c0a884db019200146d28fab1c1e078424d92a5166202cc16e8e171c4e449438b870b1c4616c42bd40d98152008400980e90ced02c627a84168153003c00f813c80df00840028da500de384439c80c90176007c06c91c5015101be39c80051b4a096c033d1e90041004e0a880131c36140c71184fb1c4200146d28e1500ce384405888091c3e11942d683ea802738540338e11059e00146d2825702a2136c03787390fd244acadc823300260fca037c0051b4a38540a680679c2a003c00f881b0279008600f800f0286386c033806f08f6388c0d68e09027e019c0a18e1b00de11ec71181ad004238220a8c01f001e04fa0a6ce1104ae57a48e5406f8286054470d40219c3e05340a18e1b00de384401080051b4a13ec2818e211c4616b4058880907d5019e0a681431c36019c010806f1c220b3c0028da52bd2016400781950fda020470e8475018d06560028da5004201bc0588e108317067c7064151801e22f20a6c1431c36019c007876a8287387c010806f1c220b3c0028da504ae57a423195b90e4903f69078365044d01be70f806500420b840028da5001e389413880c701fa053470d81c91c4e01bc23f84790492388c70e831502a220b427481e32952000c0c540fd9c4a03f41ff8e1a81fb180c22f80051b4a0084354800f0392389c23f84791c4638748ad9161101256c445085ab03b63832060c2cd0361008670a80211c4902768bd8bee804300146d280210c06027407e8021001e18243078e27210e386a010c02100ca018c196802100ca38440318e09063a22c2010c0051b4a09cc0108e27001e050c0608e108287050c00791f307fe386c70f80051b4a007c0ca8e0f03d63d2470c8073006a062e3f9874324c9050e0028da5031603f670880fd1ffe383c0ca8e1b0286387a0d0d0f5048906560028da5089e387a0c5c0211c4e003c060c0c705ba00146d2845f05ae1c9470d847b08ea387c7118e1d0d46568c2b881a9035e07947058e171c260d6c7d581e11c1d00860028da5001e387c06380c108be11f423c847f1c363874711915b01021fc48b09113004202743a680331c1e3ffc7088fd722ca062c70b409d800a369412f826b1c223ffc70740219c3e00146d284791c3a11f470d915b0fe61d0c3f8911322c2020423f8e2308be030434a80211c22065404e806a832b00146d2801f006a00cc054ce191c1e01760f58f48804300146d2800f1fae1d148e48e16800b003c03080211c4e0014ad986471c2a017434580c6800b081470d8e25032a38340d08e110c1e001405f80c901ce0c8470a8e1f03ce0b3c23180a91c8a53a2002c2051c3638940d08e110c1e008471381951c1a01840078207000a38540ef8e1f018e3874231847f0742388c1f890af1141001670882051c4a01840078259018e001470f42079c4a1a8402e8f131c29017602e82fe8343081470d805d1c4a06547068061001e091c80182450fca06847098e0f040e031c70f82cb045a1a8435482fa845b065470680211c4e387c23f8e23018201fc1028e1b00be01748e982cd25163852103c07f040a386c02f8e250192039c70a8e1f059a0aac132846327b508160108e27045e3854ae980211c4e11f40308252804301747128061003e008430186090c0e384470d90031c26387c06084670d460814707804703d600ac1cd83a5075a3864ab58e1c840b389401086071c361824708860300ba0814ada8244840b389402e80210c06181c70d8e1f0c1238448018e13032a383400784090816386471085b3078611d48f941b185560bb2010ce1f004238841028e1b1c4a072470a86a301820654706840d1c3201cc24091611c4620242108206804308b445b82051c36389435180c108e2017c0ca8e0d254e2024406916107e20fd41d084df09c638747118e09036211dc010875a845b081470d8e250392385407386a3018211c433481951c1a003c31491f3045a38642068e21254e20248b083f107ea0e8426f87731c3908b61028e1b0cd218a4712800f0392385407391f30d4603040ca8e0d00e612048b08e23101211dc103d4d91c39081610283ff040a389470f86a3032a383423d8e230b624edc69d840b0b890816116885280bb0b5c3238e1504fa383c13d8e1103c2039c1258e25032a3834030801f001e1d5422f805d01660b7416d82d51c3e389c70b8e13045e077c23f95eb1c36387471183a10b620fc43f787f11056444c11a83152a0a15ec2bb870b0a5a1de4705405d9c4a003c3238e150eaa117c13d8e1104960654706805d1c4e08bc23f8e1b1c46183c0d194e880bb389400786471c2a1d5422f827b1c22017413e8e0f049606547068609243245ec10287ed0346388cadf847b1c3e081c71042059c4a38443048669010222dc3788e1c83cf0b3c231860f2b6220248b0917b252100f6231819f09c600f40068dc683bf11e43aa41b19c1a003c0d1819d1c46442c70540a9832a383400f85b10b6656f4711403d833e138c01e407388c637d2002ce1b1c220014707824d1c4e56ac3bb4005859e030422f82051c4e11e423f8e1d1c460014adc94e8800b007c00781a3035a3834704819500e63694a5487f10fe6444c3a180a9000901be71384791c3a11fc71183a10102077c02f80c108be007c0078d711ae608ac0f581f11c1e384c16682ab0362) (ReplayFast.packedGroup 6 0x3545f4858903b21004290850b0a0a06fc258813c81ab035406cc58903b21004290850b0a0a0c9c36c862681ab1ba44c740c185d251fc3ed86ac81771ba43738d1b021e33ba05ad50b130902ce23b8fba800b001472f8e5105563962055c2791e9902a6677856d1a35022e04589b3131614444cd408b81164ee44c0408b8a2e445203fc33f127101ce6ba8d77267101be032805c80db1ce4a83406b876e5542034c1470696152420d857480cf021c2af93a8806b125c1de855b098100ce86886b8805b070c2d34021885e199200fcb0b0aba156466640139a5e325466640118e061b84a00400f95fe1c3a005c66b0b9e1eba004d57706ee32e2003c46501a2110c29681530ef644d43fd874b083e001c0454005800a3fe41578fcc800b0ac41568fc480071a5c34e84790cc900060058e09000646340018315001e3844009800b1c1200146d2800900020084064801f00224b1470780330fea01ac709873903e21d9c03f8f5f07d9004600280090021000e0078e11001638240028da500020084064801f0006385416682d11c26385c71281f12a0601fc39c92211c15000e0078e110002002c7048021017600146d2801f006a385c0168e130fea383c0f58277000500b601a8e17001e3844009800b1c1200146d280210192007c0f8807f1c16473c01680331c1e09dc15d8222806b008470f800f1c22004c0058e09000a369400080b70166032416f85ed1c4e01ac39c87df2495003e009800b1c1200146d280091c1a000405980210192007c00782cf05ba0b6c16a8e151c3e389c70b8e13063a454488980351c160d6c7ea8fab02e6383c8bc83692a7216c415186031c460e2c3429246806b002c7048021002600146d280c90365004e00292c08013000401080051b4a03a470a82cf05a2384470b801304c600247074013800200840748e1505a2385c1668e1305a6389c1678e11016e02cc0058e090026386c0338739211e136c06a84e91c420564711401380020b4470b82cd1c260b4c71382cf1c2202dc0598021019202fc0028da5003e188498584db2b8a423c39c401181d60082000c001016a002c7048021019200146d28e1f2baa56a470d80051b4a11942338e231c4e18840344009804207ac12580bb000a369400f8f4904da38640368e148003008405d80051b4a007c00880131c220004125826d04ce385470781eb000701740368e188003002c70480030316000c03387410f7a1ce43f487a3001638240d68e23034a382c00880131c2200040378e150042007c73680091c3600d470780731c2607c403fd3871fa901ce01080c9052a030432586a10d4e3ce47134035804239b40058e09017600146d2801f03d6017470c8073073a52ac30183ef1c42091426d867902b2389a004c0211cda002c70481ad1c46069470580051b4a01a439d80ac800700440098e11000201bc70a800b1c12008406480051b4a016489b802d000600d401991431c32383c18a81428003002c7048021019200146d2800f00fe01f405580010012384c705806b06b61ce43b392750259004e0058e092b32004c70781e101521ce4895831d046102a60098e0f000a369401995990151004e06c8e152b3200440058e09004200146d2800f0266004c0d281ad033e382c7118e0d1cda019c39c8743225620340a28e1b2b56389c7688717062a0e2c8ff81b8828b00840058e09033e383473681ad1c4606947059599017600146d2801f0e76053470c8145046d053602a83a521d5004eacc8013004104ce0058e09004203240028da500fe01f40558e131c1649f488d40d98016382401080c9000a36940748e0d033e3df2037c00b1c1200840748e0d033e004e06480051b4a016488340118016382401080c9000a369470b81ab0022384424992548023002c70480051b4a00840098e1501d238340088e1701924b14707803300de43a403580091bbd01be0028da5258a383c01980210016382470f81ab0192016412594ef1c2657248bb8726802700440028da50026098c12b80d91c1e07ac7084013804203240028da500b2002c7048e170356004c3f6917b10761ce40378e110646053a037c0110016382470b81ab000a369402c80210192004c41d873900de3864099802d0066383c0a1c1eb004202ec0028da5003e0924301802b28a60e9470e8e1b21fa3892099c00b1c12385c0d580051b4a016401080c9002644da037c0051b4a00d403740138022385c0058e0900fe00040048e130026383c0f680d91bbe01ba06cc0051b4a092c12b82431c2101be01080c9000a01ac6d240139c2e00146d28009001638240d5802101920c6c03740119c2e004c0088e1081530084064806a80df04b488c94fa802300440048001062a002c70481ab004203240028da52002471a008ce1f001638240d580051b4a0c5400891531c29004601080051b4a002c7048315002208fc0994013801608ac197400b832a01bc89580210026054406480051b4a02a418a80d91c22053412582ef23fe384c00582dd1c4e230436d95cd0a02386a005c0d91c2201bc89580a9062a053412591ff1c2600840098143032a03a470680c9000a369402c8231001620ec194819d0cf9053606c8e11000a369412d814c832b387c0a8846308ca576c70d414d82860d7c68c414381b23844037912b01520c548ff8e131052)) (q (ReplayFast.packedGroup 6 0x5b474980630552075485f876107163b4c06480e91b6a3a6400084631d6a00bc0d382d10c16453433b8ece86470d841b4816d06ca049438585c70ec20eb41c58e98814f25fc085892e80db0d840e5858b0bda1c2c1c5836102920da40e5858b02da161c1b281250bda137c29084db0552171c0ea80c901ca03840748e99075a3a4c7428eb51b6a0004053802f1d560c8c12b8d090ece01b21d6c3750c9e249a053ce931d0a3ad47698db50002069c02d82d1005e182c7678677253a45344448edd08c61d24764914909fa0eb40534677887e112c8f18ec28c17110c30545ed8a4216fc29085ed0b8d190625284d08bdb05241b0858906d2162c26f852103aa03a42f689688c1711848a645ed8b1616241c5816d0bda3d5c0a589a88bdb26a40a583911e9d137e1b48365242d0cee0e385c082930524290833a87d7262c475810b12750ceeaa3814982920d841b486bf06ca506a0a4c4ad0c8215142b0836106d20d94154860b0cee0fac4d9850f1caa0414256845f01ee142490b89670ab20dd40a4955b08024dac9bf8bae82930dd40e685590dfe1b8c2f684df2146439c19d807d029222e424643eb8dfe12b42a2856106c20da41b2867f06ea0fac396867706d21d945b843eb8d761b8c8728b9f07d6283a396c6ff1366217c41a85b711d519de256854506c20d941b48561055226cc4b392fb0dfe007c3648375214623ac334807d003e4bec0e6814921ce108c17086a70d6e19dc466824b09191aae08192988c171b7437f84ad0c8215142b0836106d21afc1b2833d0e62182c453885f0d561cb2398c33d0dfe12b432085450ac20d841b48365124e3f6c1ba88a711321aac52685590eca280a396ca4d0eca2dca364c3750dfe21fc89c87c70d92518a33fcc49146a2d7c0e6867e8e573f0ca3146418de20da41b084a30d7e424c32047278aae157c539472586de53da386ca590ab2333a378c36518f91b3e1ba836f144d1afe2c992bd0e3a0ed432346ab8dc2217c74d86818aaa281a33fc6e329a919f633e8f850d4a3ec233ec6a90d463e3233dd0dd02d119e60e694d48cef4d945db464189461902339cd3d1a822ea46a2465d86ea44c21dac4ad0b26553c95e871d28be0e142a1847909460ed4463865702d21434012861b0bce555c34c465187d621ca327c8d70216255a326c4ad0b264af425185068c9302b4196409981320482323c1bb044519061c5832a8c2b4dbc4d746139362073447446119a860734547460d918e150a305cb591fb62e82304c4f90c0f128c7544605ab16301a2f6c6d10efa16922ded46b0afe061a2ddc1471b7916c6342954e8b4b0dd4a4b457d8b3639e22bdc6eb0dca2fca2bbcaff1a6503360ce80cc85db1bb41764575876a201a237c46f0c8100f606d803c851f1bbc14745718856554a2b7c5512179150637394e08903009424041918a46064205dc5ab017514d602395a08a5f1c5ca8c452b8bba548a28dc4792949146628f8df28a171c2c9fc44f3894a5472273c061290d1396370887489bf1b8c92f449b8e061afa249c47f0b491246380937a891b119c9e0448180324f8223dc701212111ce37292b488e323cc19b446b8a9e39c2234c73128a11196902865e839f014487540cd819a073a22fc121024a014c739445b8d160ffc957444f8236045494c4441a38245a487c435986b244ca211c70524bd10862ab83bd0a2e380220fc4950db24c14260418b8aaa062a1fbc5570b750fce2e580350c5a4b640a243ef84560ca20c7c549031e11621f6c3dd079e17e436c85db09ae35bc9a743eb9d5e16da1e1c7c729ed0e861228fff28150e7637395848737165c1dc438f8832477420b438d8baa5464311437d848207da1bcc6e11b650d6e2e485ee86af1b749774351847e1a621a6c55302964b721a3c39110e10d1610a93488667156c5a6432588021294282432180460daa093c4a7024e4a1218ec31102490c6e17486330cde43fc99743198632357c3388d64863319b43378d5a85ff2d5c19942fb9ac635ac3358d6885db173c338861685bb16642a381bb0e410b6e06385970d26151c2a182c30db24d5c3908f010ccd0b5e6568431018e0b562ca815a859f021c2af909705710b2e347872285930ca43eb832c857710bca9d84b50246014c025845a856f1a7432f42b1a7261ae2157c50901ee4ff20d0c1a106590a9e987883c853b1074411865084a719bc12942998b96051214ac705060a21da149c593095a366a146c51116d109ae01086d91bc100d6288803484bf0dd438941b3832619920d8c1b30361096627c945a84a743fc38a4251894e10bca9d84d6849f1634126c6950e31091e283850502723dfa11bd0ef114e1f2441093d506a108d623b91d48467006c0128122846323944c2810b126908be382885e845b09ec1224223870e1c72103c291191508162fd8ade83db21ec36585ee83cf03ec9b041e5a53e48aa0f0cd8d21e1077e25a84b32151076e5cd93a0839315342b38feb0a6506e657f8d44836709746e041b19b82096c1278dd4835f16140ad41a980520a7a0cac42f219d062e28b87b282b3009400c822482a735b42fe4151890a1aaa0a7c6850e350536a4081811ada45fc7374145877a17ba0a1c5d52479035636386c30aba36ca05dc0bb01a904f6200864482670d7c89240d58dca26a205dc0bb133e) (ReplayFast.packedGroup 6 0x4ac39f917f0db64174195810108c240ac7ae8ef920c61384066c52d0b5a11a201ec00d081a102413c819f007a440c18a80cd2006180c3ae861d026a22543b891490fe61e241219061251205cc0bd8e6b057e44fa121c60308c601ec23783f50cb6138c36d920720e904d676d8ecb08c655c406dc4e32881033686887e504f21024206803d22061d7430e8603062a067c0e3800d03d60184066853507a6010c2bc8f49020203b43a0866501b61ae429781350ee245243f9878900f641847658e37251104d60cf88951dbe04d206dc0db033e0b4444a90cd0111033613c87e50ed254bc68c408980f64014822905d08c24cc203dc4630ee500f613c81eb048609e4204905f081a41c4271800d1dae19d43b887f32952419c18a90d1246639dc3f2808905520ab49149294801b1034204807b0ed604ac3b7800d20e2417c27180f91ed603ec13c81eb008e48cc73b87e502ee142476a88dd0226089a006c76f01f203b403d876b033e52b418a840d081209e409691490f1200348308f5d0b6603349198e6a801b03b40cf8315025a1dc43f980db01f603e413c81eb08c6091430183f507e2138c006803d0af241e486882d3206d1dce1fa833509c641aa01ec19f08c600f48a180f31edd1dbe0f580611e911dae3b7876b21a23c3a3b7c39700f51dae03080f700b9032607b9191027d01ee204827923863e8c7d78463081a3ed402381eb00c24344a56912924663e2c18a80c91c961f9403d8f4901da03dc07c80fb1df63d042bc84e3034a3edc16991728ebb1d743b4c27903d6011c07e476389c6078a168cec11db63b5c7658eb705a200f23aed2af0baa10242fc475b8b8e06dc2df4757899a42da3a8c5510b9e19ac9a944458e0220fc42b885f237211148c4474d8dfe1c14632474b99f2350c689851119d104be449812e83571d2c0d2819f03563cd23a5c74b033a069c777474b9dca3b823a2c07705111d0e28989888e4f1c9c522855919210196032802b048a12d476a474188f209148f184b50af11cfe23c949a8e7b059c367c4b50205016e02d86cf146d1cee01189e48e67018402287a6809301241f24731864e0922396c4ad0a0d1cae9d1855d0ab6291a085c8e9021624e236bc94312a6144c4a246c9894e12d4091446788ce4c5a156d0111cee0ab4819467fa0e61a9481846779ac635ac3168d568ccf10c42a3854920561b6433340f18b02151a067c037019e0ab4078817922e90bee18c82fa8cb31ae422c80e30c15193e36885591b190fa62ad83bd07d20512305c45923b2114a2f6cb6525bd0a7624e814b053915962e184df817e03140ea448f8b061c72246c4ab024102662558098839354ac36c8dc482931b7c11740a78dbe4df200bc365014e24ec1b0801706ca072a00bc0a70292269c26f83690292005c05381c91366073438286e314ea07820e4c0a706d20d9424783ea82130da490b40a7867a042400b814906ca0da450280a70dba0d84493892f12621c140e681e082130d941b49212814f005c1b48365067a123c05b80a7242d02de49885171255029e00b8365067a1f04247814906ca1234053814906ca0cf4497848f067a0d9449581090932182c1a086f1091e0d9400b833d067205241b4836103ae22b44988d190bda07242b0856528321c741c2816d1e7a193c39c80711b76102c206931b271e02dc49c8639115d193e26d87e90ece54fc77084fb064e3cdc9208f2e8c171bc42478365002e0cf40a4836906c2075c498892b09320724a0c85ed0ac21c741c2816d1e8117b643488330b6d13f601585e52375123e0828de4891b0d841b292b880c7159c03143ad8b121c748168223836a088a138c827104a1f3c455872a843f162cac340cb93d20bac54740b7819617e200bc0170a1e0d9405b85bf0b12506a053c14b014d02de10f836506d2052400b82710a1e02dc191c5610b7d0a5e0da832a816f0dd414b893b1256234c497855d016d0a5e19e898b11d6269c2ae814b0932438c2d242718a1e1294279912d024203dc283856104e20a5c371833d134e23ac0a585530d910a5e1ba893b11a6018c49742718f96506a11bc6d90272040a10fc36504170d840e5d2b912cd032e6b6821f0c0101b62ae814b093201b205bc14b046d01b687194f680c7052c2a9823680b71b3c50940598416084c015402f8196416200bc14906d20d941b082a90a4217b4385806309e644b4090801716ca009407b80f900b23ba402d864109e616fc2e38f690b16161c8cd876107163f0406480e51c7a3d5c7a78dbf05a206ac017860b03963d8202cc36905520d940a4852100c644b400b85c70bda1c2c279812101ee16fc2c3858b0ec20d841c583ad004a2d948cd80e51f8201f432084a50b560ac403680b700b2072e3b291e2816f0c8c284406d81921c2c26d841b00da51e480a8659237501b620d83ad00fa01b473a8e2d1cfa3974732829700b642b2036c06d016e1b5c0e58443278e22220e5d04f05a240c202cd0291bf641b4832906b04e20164246406d875a072c230806c875b069c0d28f1480db3c947019073034a11b4036432382aa1a720e5c07d00da380c6dc8de71c0e110c02d86a9091d01b603e8059005e1fb430591491e4a413c1bb8d0880c717b438584df0a4205241b48365024a072c2c5858700da018c28183231d92171c02f836106d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f4e1318ff48fa3098c7a447bf84c652e23dec2631f911eee1318d6c8f6f098ca6047af84c633f23d4c26328f91e9e1319528829b098c0a647a584c6514a3d1c26326011e7e131944a8f37098ca0f479784c64fba3c6c26327a51e26131929a8efb098c8bf477b84c63e3a3bcc2631f9d1d8613187608eef098c440477584c640aa3b9c26321751dc613190a8818f098c063402b84c600aa3b7c26321091dae1c081d88ed3178c974425984b20caa3b1d45b06551d762c18d9a85bb06ec0b484b50cf50b6e2c194df280e151a0fac2630d0a10bc16d819505ba47e435b41958d0a10bc0fa819485b7098c05f80c505b51d3e34287188e97098c4ea47478d0a11a2161c2c30a8d1d0614892ea8e7f156c1de84210d8a1b1c42285ee86670ccc976473783f21ca6082831281c316fc2e3842501c24944305801d218104c6098910c8787052c1e146ab8f32210c83d85f10516172433046a18106106c22b4675852241ea32dc1f9062516b611f852a826304c442345a983ea044ca7e4463a19e118ca50457b8cd21f322b5c41d233914eea9b90ab0595044ea2781130ad514d621780210cc61774923452d885e0084a7f854689d3098c03094bd0055138e2c186d90a86195c23444e183261b6a245c33d126d064e131819288df160c2df44698b061c62233c263041a4f4c2f1806485b710c416d44638bc6531a230c5930a0d10fe2a992dc87eb1c0c85243f18796134208cc263023250a21d9c2410c490cd607b813e85d750c409f42d38d861b3439b42d1892e0de2166c8030be90afe335924c855b08643dc42a98ab61eca14dc7032905078e2ae81e284c7525445d83391161090e12a8dcc844f490c36c8d9a83c7144c91c41b784c6376a0d6c5cb0c5a17ba0d3c4a71c55069636f9336833f53f4332419d87ba49ba0cdc5db03d617ea0bbc3852a4d04d635186a9207104c63da82b2825b346c9438cc6822714ec23b944e81fb0e4c7c540ef9f16397c0bb8f5281db0b8c1758b4481bb1b7c3708cd681b71ba42bd408d88c2110c245874f011902ae06e8a548113148c26c4081a10a135a03ed2e9264101ee03d84e909c2410203dd04309c6414a032c6db00c312d4259802a80bf145c561405d9c6a0e4471a83931c8100de1d98f4280670fec14d802a801b1b643554007808e09e43f28007233e56da003c279008e07ac0308409081a003405590d124661f9402e80db000e03dca0980f90baa187490782270d6a0aa4089811722fa10fc040803700663ba47958f1b1e1601f40ce82d300be119a01bc67d1dda3bc477e846305a609bca584033872e3c447148ee30d4605dc37d8a8e800f036ca56804704f244a43f2800d00c207ac204805d01da475c055803700f656dc19585f7255e090c032931f01120b6420685c507ae48cc8688033033203bc6eb826f1e1a068c00340ef9dda03bc77b40079c523c347838ee3000e39fa06dc04704f21f9406d85d52b6d036e023827922521f94204840d001a0184a5680fd006e04ac02e80ed062a48cc05586230db64c7c04484ab020212d419582d9026204b406d41318256067c5d581ad1e7d036e206804722520b642e292330332180c868840901b604c4acf902320521ca481a40db9d1a036c6d641318d5248cc0cc90d10d7209bc4f340fd808e09e43f281eb00c20174a0985d501f904b623084631d8a39a482d8f9f02f64a248d2889481df1aa43a540dd9476157c63840db81b604b201ec5130a2e2b22003c175000d00de204840d006e00f413c80ab21a248cc03d808101de0664a56831500c2017408186d90c46022406e8f3b1f5a3e847d281a50ec5037671d88eb019b0d0446740819e120e5c77a407b808e09e40f5806100ba03fc76a80fc807b02ac13c9233033252b418a90d103d6011c0308e911d3e3acc0008177007a3a0ca8483951d7900f60ce8ec71da604ac07984e303c6237476685090962514a01bc279008e07ac030803d006e089a01ec365007a14d203ccaf505d22a6201ec1eb00c200de8bf81010bee1b6a006c03d001a3c9c13c804700f23ebca84839320a100363b480cd03d609e4122861d0c0643440988409001a00f403d8463008e01841e483d3010245fc98f806504861f447438f231e1e3bac19a80dd0fd61d1c01b8e2f057e010a01bc03702f23dca040c0cd03d609e4122861d21a204c4204803d00f6011c030917f286245fc1e482450c3a180c231805f1e463c3c782931f00ca090c040833501ba0b3477591610fda066c77c81a708fe16a438b8f1882630224066c27903d61d741224089808e01840f5945304f21d041e9876880f709e40238f1d00f25424a868fa2807b52b4006840d081209e402381eb00c20c5401e8ed720e2417c271953f29161dc41e987f32952419ca298741255e091201ec27903d6091401e840d00c2180c0448463019a1dc43f9807b08de0fd42718fb520ea039405940cd862a00f4006840d01563a947da80ef09c604c2044c75d0c3a180c18a803d001a10342048279008e07ac0308fa320c23b2c072948b07920f4c09a82431eba06dc0d2912f0ee220343f9905d08c21994077906100c203342708088836f11e40328434819b03bc83080610cca41740668089a0c611fc15681b70ec202240688e6a855b4aa42978e6b0d42372a121d17f02021b6a09ac3d30792) (q (ReplayFast.packedGroup 6 0x1652450c2eb01fe02f425b801d075244a4209489f8d6600e244ec2eb06552246290849291031b642ef887109a521d61af838a90e3047c438476386521d8c0864629aaaa0a6c525459581be23c2284c6210c3a142409d945f230513b6a8d84d2892716fc15885c685071b642808626839f073c26b40df8072037c11f93a50ba61a241418493018e1f7c44044938b161654249428390661b6411f85d308024c6ca0a87af0fbe01d414180550825037e01c817301be08fc1b885d3067a13b428786790c5221a64958513125913b619e803902e6037c1b8823f1bba4b842e984ed0c5224f4495803911a63a6c194836d226113b601c817306e20cf406f823f0ba61f6c3bb85612aba5064496886109da125c495486186c6249a276c37527ba13b2416c99d0a26263233cc7770b8d18a63e2955d10d248ba2e9c68b07fe18a2227c35f0ba5037e19e80df06e224c206fc33d01be0dc449640df905a1bfc19e80df047e1b742b6851510ea113c1b8867911a5113e11f83671256113c497482d867a0dc449e444f90c2113c25e43738836279206fc03901be05ce34493bd02e5037e11f8b2501be0d7c1b940df847e0cf4a0c892d01be24c2340c55d0d0105ce34a91c121f2070c063403982e600e431c954282e700e431e8639120e05cc01c8891047e533c416832d0d5213ba0b9c0390c5e18e44e18173007218e431e89069127483c4224173807218e44cc833d112608fc0b980390c721b7449c836506be0ca4196891f12ca06fc382813f05d603dc07f85c90bba0c4c4e481f90522019c4bb8dff0e8626242ae84971692219c6f5489b81f205ba44ac5731fb5202629c8d1482e700e43178639138600e431e8639120e00e40b98639136105ce449855902e608fc01c86390dba0cf449c835f06520cb435184ef070a516c17585ad0592085c10681171012020442183d110fa532461f4173807218e44d88525047e00e431c8889112605cc0eb889512720d7c19686a328b613bc1d182c91e6603dc8cc8e8c912b05cc183812525ce2622095c7050b9a402206fc329065a0db409580de912700e4449863911d1224e1b38039112318e49354889936214544cc44ef847e0e8c1424039937618cc4db803909de18fc29080d91202100441993a50bba54649a647c38afe1f0a277c4ef137521c608b802a902f1f5c31344ef8c6626dc31f8901132600e4438823f0b5a224412793d110a2222469186dd0dd2238c449954507462c947998285070a0cb416491990ef2085c0b6812b01ee47947468f2d0b86104c4b9856107ce157c40b84ee9127348c36e850f12be268421fc14b093a16fc2b0843e91230e049c883310b1e516c09f835d004a486a444c24f0b064dcc38e87790f7a220603b8f3290ef144c4c148718c7e21c448048758ae61274194832d06da04ac27648738aba153c531487186e25512434c5231d02395422f80f928261774a644371847e0d7c19683711649218e0ae86ce90c3129c5bc84d707b20f441e3802b0db617742404039807221461b39544905b08fca67883308024e942ee85e1065214bc34d931b219201d414287d1082500e63ac80389057140436d475986be5512354c1390f190e8e34a823f00ee50ea01cc6dd0df626ec31f8039105a2b5c55485590e0a225c41c81cd240216dc354856108460db41ba871d15c900e6471803913762144aa289ab047e0cb435183290d2a0e8c03b84a30dba15643ac886d045e217c3c9c70118991a561ff869526b51d669e8823f065a075c37d8f33050a0b848cc878d01ee03fc09c8e8d0a4a135c20383d126b619a4357848512e51a8e11f85d386520dce1968371837e0e2a104c0f71d1900e64dd86330c7e1bec42886dd256e34d446488b714f24aec380855910fe21f442a879910560cf40e6920106ca1aa43518483090e2cdc92f829105660dc41b982b50ca61d6401c85d30f260822428c9bb0c7e214448045b58ab21bdc37d86dd0b69214e1b2883090a326ec31989b70bba211e11f8833108b50cca26483b86ea15b475d4833847e31a22dac56d045e16d2418c52b213e4c52417d3d90aba29b2416ca7d0c7e2782415c33d174520a62ae8378904f079c36d4823895e1f52410c0f90245114624284508c831474320472d8afe1cb22e0c50f0b81207614893028e47159c91d469185224e7223ac691241211d439145ed8bda41f240dcfed054920360e6880b810e01ca231c68508c520160a5849d100914de20e849d02964d9c29b4809862607e410b820d0ede02049d886da900f1f441894805904642322d4c2912729118e2d4846290073a8438d47fb8626085c10687f98ede134a0c3c4a71caa537c2c181868fef172403247f5a5be53d2077c2e901dd1fce17780c68e3f1b6c9af84c908a506d638f81b52525166e2cd80c68fe3163c38e424d8b3609320afc42f02bd1fbe11d802a8fdb0a043aa82848fd747042c7879684c7038c050408184c602023f2c2632171019613180648067098c019406184c60182006c263001901f6131807c89fb098c27e41cf84c6073a02cc26300b1199e131866688cb098c232444f84c6113a16bc26305ad0ac613182b087db098c1f647df84c627da0d9c2630365054e131815283bf098c0ef40b384c602ca0f3c26303cd1f6e13188a48faf098c94c47d584c64f5a123c263048d) (ReplayFast.packedGroup 6 0x4cd422e8ae507da139c14144f7993213dca064119a316176c2ec86d907a63c849a4934b15921dc4110821d08ba48cc572841925fa0fb422981191932139c0ae810295cb026c8cc8e569593462c36c83d326924d2c0d08ac909ce106456bd23308b9139e2738524959306741f68aa889cf462c2ec86d9027213ec27392fc957323940e689ac955303dc090805114f12a5e83e802294f318042fd83e30f75257e3dd87d10bf121463dd813706be0914a3845d38ee217643cf45a78272066a141d5830659066e196819b0489018e68285a68093175476a931f00de0a0c19640398072174c03180490fe355bc249863c8cb3436ca094493870a1fc21dcc6b307721962024c04910a2124a024c0490c5e124c1b389e08927124c03185d300725574291875b09be18f232ec6870fa616143ed44938cba124c428487790ee264a32ec039092655144df88e313061bfc74d835f0cba257a4b9c8e312e6021c48d4a6da2e2010c20c4a13952e2612249c04909260d9c50944938c5e00e42e9938f0092124c50989850c5e29b454b8a790dfe271a54bc513132929e64728975132a15746694a6d8c5e289c32c842f06be271c36e88e5132a268c4b0855d06ea4dc2249c0630a4200e424980629497156c5204a47883a3a8a513c6b327061962031c06300920d9caa28a138c5e2782507c007082927de49a836512390b762aa855718d9018e16e8063135526e692d83d1271e22cea758b7e80c70b7403188e2877319a445940638df6018c16e80390f5626e438081cd0072174c36e94d50ac21c741dc88bd870a18f216ec0490c5e26b4031862f009222f40eb89f70f260b7447247938a2a265216ec1cd00721eac31785d300921b7419e893506ca0d7c50782dd187e53542b0871d07720e1498580c70fbe1e4c03b80a301d50b764ce94c909460b741954a0f8d66496c1e886b908ba1a349af8dfd23021f7a45ec62f00c600e402480b5067a24d41af88e50c5e1b742ac81cd117a25824fbc0390ba6018c499c1770eb3549431ec7df0d710a3686d931e80c718f44d5863d137e283c4fb86e70c7a018c4c98a270a2a15b42ac81cd14263aea031c0630c7a0a346f2811d2a890a36031863d03ae1bec47181cd067a24cc1b2851f0eca257c48d897306ea021c7c88e49224a0282031c63d135618f44df863d130618f4031875913260a34513c85111c50a360e6828d14270dd44af406380c6283e31e875880c718f40318a079356145c4c140638c7a26ac4fb863d137e1b9c19e806306ce24ca031d3d912be238c1ba81cd00c63aec4d085610c0e0cac8998ea893ef18f402489b68c7b18f4317804913ed28161e3879a93ef0cf41af893493cf0db46ec463d8c5e01244d6862f0092271c024862f007218f44f0c33d126918f61b388e50ab21b9437f86dd039a25841ba863c88cb53ac23248cb867a2e1231ed48524be229c17088cb0e21174e02485d3009218f245ed3ad115f1c148ac8f9924bd18f6317863d1205229628b8abe914300a400e8224913b157c635479387b201d4209477ba0323b62311c7050f25174e4808637136d11de950847707650b5625682d48b2b13b409043b3894e54ea12cc13b0389037e36c8dfe80931654024803901be09642e9811f022e1f5c08e86890ef60ecc43845d3823e045c3eb899d1142142644e84010a3e103a12cc0df009200e412c899d277e228420084a50a3e188c89685090c4d096612c80df009200e49df86d91bfe177c2ee81c309ae0f641e887d720fa2294450851f0ba64c1a452c54902ce43b212cc0df009200e487c8259133a46ec450c59f2aba22bc917425980921b6426b83d100921b646ff803921f2037c1ec878904b2167c200851f28ed096602486d901be17742ef907d0a92096472a489d823e045c3eb84cd0db5037e2ca80392382227406f835f117922760248595114a228428f803906ca1ae406f91af113927562f98a7a914b00e44528328927b1a0c35948a18092275436d88a1127a1dba4eac595009226a62f08880933b129c36d493d848212f246bc14b17c523363b786da91430f6420c804509b1227e00384128c370fec25b80ac89e332bc66242399572145455e4049807222bc45084f10a4a186c120804901be00e411c889f0d1255cc2cf938500c913c630d8049119a100431182410af201f42789384919b186c01c88a58c3a1aca30dc049114200e430d88a5277e00b2452d0f92822169a30dc4010c4e0cb42e9c401027213e41ffd3850fad012645080df0072229429280490d160ffc2e982390c45012645088a50a4a00e406f861b048208e444f86832ae6105c2079385246601948eb91e50091186e01c88a1114a227c06f8525108a186c20b93852252039c35c42398c3e187420b938504721ad2464d01920ed22ee0ac84b691630dfc06348a58072037c45291c1116209042ca86b30c3a22ec36d84f5065622f61c58365235e1ae245dc401270a01f2458c03901be229420091c10c4e1b64a0a9470915f1a2c35948a586be23c2450c0391122227c3448595115e229430e835f21da22842c2889c914300e406f8891113e1a242ca88af114a1874ab9835f21da22842bc48a5915e00e444f8689114a43b419448af8b8600e406f859506ca437c35c48a191420caa456c4b3096a10dca5a8546915700743bd48a586be))) (q (ReplayFast.packedGroup 6 0x2b4c57b8ac30c86067456784990a9e4a1c4268573101e1fa4275881f29f214c21d0c3d323263c8464c840e833b23e4289803280ff2ac42af89d880bf156c4eb4031805a00e4018805f07ae067403f405f806200b402f833f8c7e18dc4e1405f8072116c03f8211043a0cfc023802d006244a405f869d00be52bca51405f80fe0d7c01680310886116c03f8039067e011c00382110b0e44a429283a106ce1df41e9923300be1cf4197836d0b690e8605f83a1081d01fe016803100fe1192428caa10c662a8a02fc85100be18cc4528ad880bf017c56d48518c7e18dc69d851719b90cfe4788039067e00b401883d7033b180410e8f2110a206741b381f90dba218c31f863704de35645428b3d193e1c041674863805a00c437b45b58dba218c3198aed15b22b2c55585b513c5218e57b8ae90e4e3fea428c519022e174a0cec5f9033a1dee36c81a101ee04fc0df8b0a8def240c3198906867f116c01c88f1067e161c37b85f710891cf601881d717351bde97a8587865a14fe09c85d288cb241c31995668887110c577445b867e00b4018803911e2081418985db065a03dc3be8600888718cc57343e38e022bca1f0c60100710e86202802716bd0e36292838e847308e431f863719ba155469d433f806200e412285db03d600b4018820485ef17ec01c4239847218cc56c8555157d08e656d8555158501fe31f807e806300e45cc80308067266431f88fa806300b401c80e307b600c4894840907c202fc95787b90d3500c601c802d01ae1754422803901c60f6c2ea83c9005a035c0f485250db6105c9a58315048255cc01580650066504c07f859f215623246ce82392a5e00c211cc03901c60f6c1e48241005a035c29281e9005608e41b3934b14da2b2211cc039005a035c29284172ae64d2c2ea80e307b60f241208065215636740f486db005603fc2cf9413119200cc18a8031806244ea0f4ccf90c7e00f601e823881c7467c01c40d78baa1004322824101ae1df41fe838d2635035e44f85fc8063167c3bd90191eda3ca4702906f0062035c19f91ce80871dbc76a402d805a0d94016938f11e100b601c802d0d661ae407181e9008608641b387b904f32e94104c47f0ac9010e01c802d01c6053435c81e905ea1acc37d80430f721a1c3e98277026e0cbc3de81c30b85010e747825d28361bfc10480270d720bd43598ba5018a11e423f91932afa2bf42e183630902453c02183b70ab62d245c18497131d097619e892a8087180402183288413148425883fd0272141c2c38ba483d30bd40a6845b047e012406340e391e20d9c01c81e9005a1acc35c82f7284a175c07391af0f7223c43cf84650a1e3c841e487fd231619a474784731e420edc3dc83a105ee039c07190df0b8615849f3835f063a5164a22853f173e38d46d6943f04121574ab1855f16b1082638788a7102208246d3827328b9082657084c704ba183c55f41e9807200b435c82f701ce437c478919f24ba17541ed821100ca078c9f385c283c71484813419980320f8c0cc8a78839f154c2af8c8083330f3c2fc86d9039d027e252851d043d012609b832c805b00e40248181029a006401683d70ede027c08cc11509ad027e01c802d00920f5c2d1814d003206043b7809f1552135a04fc039005a0f5c3008049029a2e640138bb5065a010e13b80070d6a1ff4209402d80924e3c0f18039009221440a6802702320824292802d28b603dc221804303d20662016c20910a2012401c81e3013e0d8c3dc814d004e149437b818102325114a75802d10c610d4343829f294500b63dc94450bae14940c0814d023203ec20b829f00ee09e4330832f0d0e1f4c016815b23c5110e5ab8416813f078c1b38209007201240a680270232078c240859f08762144292808b00324064abe906920de110c73d8043013d08260f1803900920d8c10443fd8bae4c7a104c14d02720cb419584b103020a7c1c590ed282a463c35941e380924e3c37d80390092053442881e304321ee4189835f01ee0cac1c580c51749078e1fe80390092053408c85250032028c0eb81e30412485a0f1c525147a506c90b86ff0dee0edc19e892b0dba21ec40981e312591bde300941708310ff601c8049029a060409c83fd06560cb41af829f21da0e2c359918f26350ff601c8049029a006409c8181024a01f42eb811910a212c40818ba10e7a2e3c0b08a3d0dba1bdca0d832b065a0db442f88a7283a43943348561277a4c6c1fe91f2974344cc1954b318a2e144c63b485180720124423c5d5108d012601c80491662364c2ed83d711e218041108850973708245cf4465871e105c05f8464966323c41b38b30813f027c5bfc0bf071d2cc6478803916fe08741108119014601240eb8b9b0a4a08445af8b31173e066c104d45b04112e7e467863711c92e6e01c88f116fe08841088b5f0092169a5bfc039009223c45b4c60107b6502c2fd885190a2066a5afc77d0f7617e25acc63715612d5e3fe86b2969b04e40d04b31816a18dc47c851711fd2c2e2ed8245065101264788367007204648cf925d11e20f243b8952f173245c4024852501162b260eb85d51daa504c0808e8d0199139e6118515184d0f8620480070c890a0e6678515196d04661e9934b269204640a6845305061064207827928ea53aa141c3d326964d24790811907c2) (q (ReplayFast.packedGroup 6 0x3c8423483d323c502ae01680390066124c2ea803105d60cac1c086fb007200b401888f124ba038c0198493025a54bc9a583671daa077c0558c3f0baa0bac195836d03f2116c275403391e200b401c80330bae1ee479086db043a08441e483d303be0d7c14f94a324f21a4c21a4033807223c4018803301ce07a436d822104222d7c07f819a83d308842ec85f70a4a106489480bf25c5039e478803306be04b40f4836501cd07a636c820481cf00e436d85db054a04b447882f9006200e40198525269208e40f486dd0c020edc1b3917101ce075c7278f751b063e1c43d826516b6204c91c8a94806723c401680391daa00cc16587b91e4211d401b81df07a610d2019c03911e23b541f080331696077c92e44eb8dba1c243da87dd09d60d041cb8a93154a0acc5604443a826048a019c03911e200b476a803124ba077c2218381187e04b41f0849503d21b748cf83b7112e2d24412803302fa261c4b5913d12fd13ae1cc834116b60ba45614443807223c476a925d044208441ca8b5e87c34d2c01c43af8a1e1052055ca3b01550e5607f832a815701fc31f80aa825b00c40168039277e1acc34688f1261604b41088221048a257c1ca83850d721d5420985f728650e569df86b30d1a4c2c38e819b072a07041d786b8825b00b4359868d277e00c409683850e2e1ae43aa87790b860e321cac5f70db64efc0cd80ff00de0ca2096c02d00724efc058cb0b0bf500c601c955b007200c4096820f016217dc98f877c816300b41f080b1007200c41fe833d025a0864087820f0436110c1ca82dd0bf2053436c85d908a613ac283850d09ee1a04501855916e5110e09c802b0f764ba21cac395005a00e41f080b100620ff419e812d0432042c1c082150bf217242da841b296e24dc221863316ce10745c84395805a00e41f080b100620ff42fc86d90bb213ac1ca45b5926e1b746f58b010c6624e2096c3e1016200e401883fd005a1b7408793490c020b741db83db0c6e17ec1af831306ce16d41da87bb020a30fc09c8db1112e1db440a8561025a18cc4c44637867a00b41f080b1007200c41fe810f269224dc2da87010c020f6c1db82dd04ba2d2424a86db0f7604e43b68593170624ba1f0c031126600b2058c039067e00c619e80390c8a00c405883e10b4f169c2e943e180720f841ed863702721eec2fd46378c8a066c01c40e79bae18dc55c40b1975a2142018c645005a00e40bb9525018e1ae407380b1007200b432281770d72549406380e70061191601c85d508024c7c32282410efa403c3cf8d188edb17ec0a690b5080e4c6a096ccdd025a2f5c63645b5816a18cc23242dd8b6a18cc16e44eb8b26430422943958e321db4286410b865604e40a640b187b6066c09c87bb0db6140405840318bf2106420986d909f60682016c039005a00c4085833d07ae3c842d184eb072a1fa21d2c3d707491fa601c803102160f5c2d1802d24d51a6e63c85570aa233dc9658cee874b374430084a905ef12ac06b419d8aae45b4147410b867a00c401c82f70f72086434d8633021606745bb410b85ee0e9434d863300720bdc79083b700621ee410c833d02162e145d88513092e1bfc3f4469b80720bdc79083b700621ee410c802d067a042c5bd8bb917121bfc289849707a6524c5b542f7805a1a6c17b873d931218cc4c242f78d3600e4018833d02161cf431982f7126a284c4ca821906260d9c24b8105105223923f4c3d31692156c5b3473d8d3600e40168031067a1b744e189d1139224e410c835f0e7a50bc4b243a5807200c40cec5d71e4208fc32283a52866067234dc031005a00e4275c23f174e191423e869a821700e4018802d067e0ff434b810b067a13ac31987e8901f08641898367020a28ec91a8db08fd30ff44e389c1126a27dc29083a10cda08641b2835f06260d9c3e182a312c2239444d89a30522052c7a544eb807200c41fe810b005a0cf419f89c30dba24e43f4821909d50e861d0814d02721cb23f4c9890a9e15744d288e90afe50340a647c3862e4e243e1473d9312156c9a4897689d713ac43f885513a227249da9349083625dc18b8a471349042e01c8031005a0cfc08586438432131e19e8939072b18cc49a410b807200c419f83fd2692042c319839505bb0b74646855b198d0e5617b80b50dba21fc43e90890e6a271c3728975135a2704242939f0cda3a9c1ca86ae85ef1bfc3808d5c821700e49a4802d00620ff436e84eb0b6a11940858313020a225c3008815076e131c4c4410b805a00e401883fd09d60bdc2ec86dd067a2ee45ce8b7b269216d4300814d076e042c2408b9508864cfa085cb7b021636c22dac5b51996155c63845b58aaa476a275c6ff0e02359a232d3ed1311110e5b58937083a2e521fec7b91e420ff40c087d0867f1754419419da4ba035e0c0821b005500c601c803101ae06746f683d70a46180420c800701930324196419daab600e206bc02d01ae0cfc01686f701af110c31f88f9005a00e4478925d0442084406b84430c7e06742ea85f9269601942758b8f08c913ae92e82110baa088403285f908ea478c1af91a088cb08442ea822100ca0d9c51d845b876e3b5424a8b48888700e401688f124ba088410880d70baa17e49a58065076e54bc30185e9088607e436e826f06ce274448f897711d21bfc16744439a2a) (ReplayFast.packedGroup 6 0x251227bc7050e02258a11ec50f135213da0fbc23d054607da4d4c23f135212f227bc4f7041a280227bc50f09ee0edc26c8a1590e20fec2074a0389a219fc26c44f78a1e280c27b880f135513de36e833909ee3a544a74a03a1ee3a7433fc4a910e104d609a867e940308f4140828500ee0bf216ecc570c5e313a0aac2dd005a0ce40aa8633129a00b447994d1005a055431c821a93574f7c4d549f99306157447149f799ce30c49338b2a93c712a43b849039aaa18bc6b0421d8a42162410e890282ab055401683ce93af148c7398e8129b654f41e3843693a312742b9834c9333550c4dd43258a3e0c924c7c027086d050e110814284cb263c3199520841f09942af820e8e871d0c4cc49c9890a48024e1c9490a2e250a150c9c305422f724e1c5170a2a2f624d6c7011b61268e38082d0931f2a143178a7c930f154c633497f805a300c3178c0892ef25dc2aa855d14dd25de663855914a1227e44f9563149525ae4b58a030ab628024b5c55d0abe2d8242cc85914a6156c52148598aba157c63740ab815621624afc5170a262e0249ccbd30abe28721f1c6ff07c50fde0e683f6920f241c52a85591995241e2aa855d14e5240e34c915690b331c42af8a5490a3147c26a481987a211720e2c38903ae07123d7c3d900a213622cac62f02c10e0e20087ae8543144c5f542838506145c40c415582aa0d9416e4161978e563a0aac59510b20554428905707061ae42ca87df029a060415081610b1e00b438e88f19f52170a2a5c087029638e21c1c02d0e7a055482b85950c7a055442890572aae16540a68027086e060415081610a960dac10c85a3076e30fc51e802d0df60c4c0828db1279905861c1816106b9152e25a859902c6152a464cae11c6236bc79748bdaa4e1ea438d489d8e0a1c045564863960631ac2a88cba8c1b183444e445b8d8e1bac3738e4708b62f52278ccf509e1131e1c1952688b72ecc5ff41998dce116a08cc1990db204643dd40a98152159c98e4155898e05520edc02d10c505560aa81db04f309e435948a58d72515c359489d913a293a44fd56314a1218e5fd862f17f1076e2ca81db10b321441eb85a305b921460aa882f805a0ce48e64825a84a4ef22dac76507a222cc92d41db8df6076a17fcce10a2e34fa0edc5b5005a076c17f441f95123a6c67042ff86be0bfa0edc825147a1bfc41785b502aa00b436e835f2702076c428885f10f618bc453881316a2053420f8027152e2d545d485610ace150c9ae48258b6a05544128155005a0d7c5a8862f10a30ce419e8b52905f20bc2da484d97c23a6c50f482f805a0d7c54d471197f6145c5f045b5805a19143888a3d28ce0ce401686dd10be16d2388c155005a2094388958d0c5e0ce4606471182aa20940168031005a519c0aa8c930dba217c453882f0c5e1814388867126c520be016946702aa2f1c36e885f226120a619c8bfa904b363c9a4804d15c9203e200851f094a0abc6f247e9a2be2dcc2ad8b628ef30ce41ba8bbd0ab62efa3b6c23d243d1cf61b38c7c89cb0ef427244af804e12bc9fe4645867225520aac155098f0d9c16e41558c8a0554158c7c5056255720aac4c705ba19140aa802d067213de27b85590abe2f4237bc6f714b2156c52446f78aba157c63a4681867201fa322c4c7005a190e19c863f9286157446a4031867200c45ee8559142d18de2ac855713ad05561e8925b08ba44fc2098c99094e37f408f809b02aa27e2306c55d0ab628fa2f6c14b1945131e9df82dd005a0ce44aa86dd005a0ce4263885f06be16d668f91308b2b00b447944f7942a155c50d44eb96fa29c2263c6ff0e02304203fc07f179e157c50b407f8aba156c50a405f80fe157402f44c1a7b220bc6624039807238fc55e417f8abe05fa23ac7050e02315222dc6e90dd62fb21f0c5510aae346a1b9c56106e504b609685951ca90f3e19c8950879b0f34522855114cd0f362af85531909059e2b0873a825b059c09642dd805a31f2132ca630aa228fa10dc3391295083e2a98c7e825b129c95085490b0217b2071c7050e023172055c55d0ab62912021c6cd098100e62ae855513bd00ce2ae855514ed00c62ae8858805b00e40168031006609941eb80ab0b46038c107821b0086131a055c039005a00c40198265015600e4019955f025a3462132c3d7277e1acc30083cf03371ff498c412d8422088402140f9867a2932071c0332abe00e2019c02d007200cc07185ad0f56190c3dc40e3806600c4016803901c604b410c831306ce168c029812301ee0cac1c280f9033616fc2e3858d03aa01dc1c7419b806600e40968219005a0c4c1b385a300a6048c07b832b01f2038c119838504ca08e4287934906be30fc407873c81f300b4019812d0072086418983670b46014c09180f706560e14132832d01f20edc1b2823306be0a942fd86d9020a038c018852501164d240cd82dd014653947278c3f1b622c8c3198b2685971c143808b1284cb4a3c3d486b28473160c23480610f0e150a10ec4df0b89081636c85830c1a11a20f4c137065504b609680e3098d066e90582fd017e0e32096c033005a1acc34688bd005a00cc38e86b3251e0cac0e087a881cf0f342fc40e381c600cc01c823f0baa50cc9e880d681c700b42778033825a00cc055c3410ded00ce019802d0072093c05582cb0d1e)))) (q (q (ReplayFast.packedGroup 6 0x253426a86410f960edc4aa80a71422154c20d8317128d135646a86dd1292286c0e680a7076e39cc26a835f128e04140f0893e8bbf0ce44a5807f0a1e1cf446a85df0abe154c4a08e81128d177e19c847100fe251428a85df1291213614d95550aa625ba14dc8df053623622efcc7d01b2055405383b706be23142ef46f191b6144c46e407f80fe23ca32cc5d5237518fe4c48e9b11d101fe19c894f067201fc0aa87010e7a1bc463e80d90cb2556c31f46f1867231f406c884d0e7a01fc0aa87010de2221441f86590c8619041db91b90eca24e2426cc7d01b20ce439e870102aa286c32c46f1a37a253232cc7b30dce25322d4c65902451676412852127d61d6c0ea459baa4a043c17386b90b264af443287de877316742cd407f80fe0afe19c894e80ff1c042d48155067231f406c81990dfa2214445873511a601fc39e86f11d3621344f682bf144501fe0aa8c7d01b2066437e8885067216a41b2873d0dba01fc42b8701109a173c1dc407f8e0201fc42f495784324d22469c3390b52250a462c5230f8a3744207858d095210122d4c5a90332055437e8885110e0ce463e87c1129e1c0463e83672a2620fc36e894b237221ec1db8a1b0aa6148c7398946911f374422992070f891f061eb85a28eaf1f04469472f8dc61cba39fc5170e7d0ea61d487568fc31c0449b4481804e1202073c5d901cd037636e80dc869b1c141a646bb8e021f820f6c6df03d9078638281e081ab1aec06a47a38db21e8a16bc4ad05ad2026380903e83cb12b40f247eb8abe401a3c8ca1313891de62ad88c48bd7156c9a841838ab2060a2d4c0d918f912ee9ba88e288ef0ce449f443992ae144c4ac40d986ca0362042ca65237202145044295876610dc062812908ed05ce8eb80db80a60f9206cd4d101b6036411f8329065a06fc0b98874847b12ac254878d0625038e50e8dd081b70d7c40480d901c605544e687eb08721acc35c8a4b0cd21a2c170823d01b6422c2b087db0c85036e0aa80db14961bf444288572b1a0a545e68c110b522c3214ac1551496563406d86fd110a215c3e487b10dba1e444fb8923076e12ec22e84530106106c15c93f30bd60a546304439a8ce27fc06d815514961bf444787dd0c8a1de443c866911461ad42b082e1087127fe0aa8a4c939b1004290841700ee16fc3ad877290130d7c40449b1894a44b42798881822e1f52404c0e301b2203c3f585de8f23055406d958d2aa227322efc36703ed08f6a33815512c507de291955d13ae16fc26f922e81c707dc0718367006107de06c80e306be110452240e381c60d9c50d40e386be203c06c93bf02aa1b74a3380e30a1e26ac43e83391086253c88691b903f20edc26c811f022e28543eb81f681c7055419c835712a903664d8823f06520cb40df823d02aa038c06c813f108a0d9c012801901ee03fc2e4831303f2177c50c8743101227fc4dd45df9102020428785df10121bf4442883f0f2226ea2efc3d10e4d03662ef8a1901b20dc250cc367120d038e4d8823f06520cb40df823d02aa286451f8743027e21141af80f70b92038c18981f90dba1ecc43e86e9108617c46814a3f93620dc44d8823f06520cb40df93c90272093451f4a19936208fc194832d037e08f40aa84bd0bc2177c09f835f003203dc44080e301020c4c28783b703f21ecc86386e91a05177e11f832d097a177c09c8a18936308f41e749a5934a15344d84a938fae2332542ca810aa6349a53ec23f065a04e49e4878c94a733242ac8a5294ef34742a6855314ed29e664c82350a191e462e485df0bc217bc4388790947f1e343f64a198f1a13da3a9c7530aba153c50c475397b6154c50b44f7894a46ec5bc83130bbe21c211eca3f047a0dc2067d0131ede3b6c73e80cf206d08f627b8a3f047e0ca41c08695065a06fc11e830702aa2114a2d82c923be1b641b380f700ee1fb479981f905c20b14074860714e61494a6f875308b229e461f88590f6653343748d0094f34acc38086dd10fa1ecca6687990dd22cb41598c3494e73dbc76d8fb50ebe381a303c50f0b8e022a27bca3f047e0ca411e93a50a5e0d9c11f832d274a19a406c83290702055436e860709ee0b9c42f886d0d5a0b841d18f32947f0d9c51f4a6f86ea4c32531cce71d362a3251fc35f147d258e4b187b2947f08f43218a3e93db2c1c74d89ec8447160c9b982230e3928fe5319467147e08f40aa8339129e29bc06d86d70f6529be0aa86dd27960edc9be894a94c728fc11e815509ee043c526c96314961eca1d6c3ad14970ce436b4a3f847a00c451f4a458dba519c42f888502aa0ce44e191ab0c890a8619c82a0947f08f40aa86dd09ee217c4428a3f148a292619c89c2948b1b7442f888502aa1bf4a6686c70dd607e44a187291b6528fe50386fd0dd6252a11ec367047928ce2a9855f190508f61af823c89d72df4275855f191d08f611e8a331ba2022436c84ab0952047c51f4a438a460f44740840f0832326489f8456947f00ac3c681f6946728742f0820d03ed28761ec83c710e226a63b78dfe85971c1438082cb1afa28cc0438c1c847b055436e84f7047a08fc4d48329065a147c0df82eb027e1b6408b831309ae07e41db83d1081a101c143935b05c219a495586ad14f6407211ec15509ee08f440789630f66286e19c88d50ab225224b1c6e90dd6) (q (ReplayFast.packedGroup 6 0x3dc07d8b0d08161434572c56115c92e6e17e8661213e0a025cac11f022e2e2626584e092ab0d9c4aa835f06ca2e245b985a315a52e4603f8b4700fe35a4632926718252e264aa835f07120d9c5c484d90626083410b8a39172209f40eb8aec97232e2420c4b8f82f654525c4c9551712083410b8081147214925c4c95506252e065008ae692ab0d7c4aa83650b460c441b38b81227e2e1622e8ad897032b645a8cb6305112556188836506ce0d7c2ee8a0112aa2b9c20c807703ae0bf403a882701162d42573c11f0f6d25561b283110bba28044aa8ae700ea209c2924ae795ce14924aac3650622177450085a306ce0d7c08f876f10e206a44aa4b7d8b922b225bdc661213e2d8c13f451b8cae000e28d800296ef51e457e4235874e08d42b2843c96e708f426b4b6f8bba510a5b5cc5105222ce25b3c38905762af25b1cb4f08b92d862f3958083e302fc50682fd03e209fa5afc9cb12f226f42f5898a96b72d6420991d71e5a105a5acc0af21924c2a5abcce519da3fec66f437795fe254c1bb89d296ab15fc274424985fa09241404b539396259c4de89d3103a24825a8c38926892cf662c8b3f1ab6358c69e916f18152cd6a108c64939b33944e68c2e964f2c9c994932c885b334466c866f19a906a60d4842c965b02fc34e4af38bc650aa322caf30c892c9e675931319cd1d4e37f91468aef0ce43a940a9815215da58cc05b0aba2c4a4e1c9c31982154c52b4b1798a2354c6ab940f1a9505865e581610b2a172c56486ff0e0a0ce45e64b1397ce0dd41bb8bbe961b09241424b0b9a8a345c654803519d92c0e37f87051af228dc6108087162d2c0661c946d16652b3e5258643131615744754a4b80120374525874d12ce273c490895313a623ac036830505d24fa489c8061159e0b3c2b08d9b12f1292e52583cf299a086a4a5c94b15ff273c4e295111379252e19c894a92074fa47f846d78dae0ddc4164677920619da57ec9cb12ce273c4908ef313a52bde858828895d3075c5744af3905e21e2572c0dd0ca2292400f89532736274a328cae512a6274c475865113652b964178ae49333361c3d946138c262664577c9c50c5a273a4ccc63913312b4e03f801f15a52bb6045934495d31b7c25d8d8095cf10042094ae59146191255ac2d3127102f605e8ab481c71dbc07145958c0a16545e54ae18b962b224aacad910e2178c36d495186f6274a4a6cd631a7a15b4685494b92a225344a594bb12a92b6e03f880495b301fc5b88ad392ce254c1828acf80fe00244908967137a272c36f8ebe95931b7c9bc4ac3a042545210dc21b13792b060138a94957f02f417e46138712075c0048f9511da184c25d94bb15712af62cf901920a52ad617e95309563443486c8d5a900b272c475899b134e259c4de8979100a2482556c80106f126be2fa8ee7077a327a4cbc9af11aa265a1f9c99b1366262c4de89c512f20fcc4e7443388660eca555c69327852aa6381870518812a96381870518792a8e6b293091aa52a862b8802a94a7294c3d94a9ba612431c64e8ee7077a336a481c9030c6618e46a64a97853e283254ac43329e9293e3c88a4e94e31834055889f29761bda50ac08726d927466218db1196a33b452b8cc113a230ba036c8eb142a269c4a9898b00da259a46fd2b10aba153c46f4a6984fa0e3a216c42d0cc9299686c89bc94b31034143462799f615121fdc3fb23ae283c31345918862164252ac3bd19d1294e26093bb10c9293e694909b19bd29361e28412948b4eec77389c0815302a469585631a1915de0548d3e83732bfc0dc85770ac6345a393c4eb0e4e2dc47588a6084ab3fcc12a9036948313d4196412f8e4e1eca079c0f3025d28fe4ee8af094731774411d31f104600aa519c5dd2375288e2ea877a85370a6c4268a3294332cd45a34a159336269c2b989d294274a8c12b4a118dc20b3a506c0030cc1095e0c98660836f06dc91b8dd304ae3f2a0dbcfdf036e3ef2504c053088527fe3b985c493ef06643d949f1804e007409146a78dc24e7a12dc26d04ce096c7dc4135826a41e481b86a720e10dee4a9837b12cd27b6a6e94f30e39277655b841d15a9276614886ba939b0a4459449c38aba153c53443e98c5a172c1f449898a421f0a05cc5c70eb602e24c3ccbf0aa629521f0c3e119021534646496f839e2902494c9290aa224ba314c629130e28e24afca590aa6330a4acc4d10f8a103c3ad90fa929f3a043e14947928e157c2a889f4928f27c42a98b189287124c439858308d20b0c23c843705b6009c0b4488f93ba153c4ec48738702123a433c83f10ae46e443393f28f1721cc65d8553149d11b61e8888e857f129c15f83a70a910f0655a855f13bd0bfe37386e505fd0e7e3c59395073e11b41e0493fa76a2ea420d9422927303543d9492587221ab246ed1870b8d236e0a5835291b3052ca3148d58dd214543d9445b88b61eca469cbbf17862f1439f8bbc918b28345ef486594a615542ae8a708e7b121484146d1910a221c41f81ec88c312b423045df8a260cca2ddc5b70b761b4226ac95f16de14545b942bf894e50f4950407f857e0ce403f84d51286270c36b87010e7a235474d88a7067a2494087895508e20d7c06c859d127e2534a07895089ab135463e87c108e1135619c807f0a1e05544a585df0e7a235463e847101b2) (ReplayFast.packedGroup 6 0xfe069807b06ca0d9c02d803e80e31acc068931880b71ae422e82f5227e46640a0809a807f016c03d85a3002a034c1b2836706be028401f8071011b02e435c40718712002458180dd03ae28f4046882f112e1e04038408d9d82399c5c78f94807f0d9c1af836501a6005403d85a300b60284125803f0d66148404680d1a9d61ff423e8029076250ac5d2403f860e00fc205808da6320c4a01fc52509b60e240048a3d0a1e2c0c06e803f105e363404640a1a51e0282046c1d7071201c647589b312f224847218182807f075c1c4903d1d823e546f8803f0ebe01c43288f5b0e72068c251876728a23c6202dcb73002b034c03d835f07120d941b38311002a014c947809b00b6557c3dc85fb03022084091807f0c262c3407b8bcb0812086c92c80f280b70d9c00a805306ca01ec188928f0136034c1af838900b608cc41081230c262c3407d84090436075c0048ac3055e022a02dc367002a014c1b2807b251e026c069835f0712133c1e881ab03ae002457486b30cd2016c4178b7112a1016e7ca8e6720aa41442d9897111c10056188810501a601ec1af838906ca0d9c3008377046607142d586b90d662c3405c8b4f0ffe0a7c03a852108ba208409181e301f6192c22188c72a76005402d808d105e01b2046d03d1fa241447338ffd0082034488b808c838b0d9c1bb823313e20c4403d860101a60d7c586807503ba208409181c50bce504a0e2d28f0c02002435987d315ca07121bbc07b06ce06ac188860101a60d941b3835f06ee16d456c4377823e01ec08b80d30d662ed4343930b1712103a069c07b06be0d9c069893d0d6601fc33488eb13a6262c370855d06f5078e11989f10a4211740f18075024603ec0b08ada83c70a147b3841281a701ec1af836506ce2e6405e81ab01a60f4456c41ab8d72148c05c40d396e60d7c1b2807b017a2e641b3811f251e026c5c240bd8bba1a0ca32909f0c4901ee03d8367017a034c0d581e300fe09240fc821906ed092612482330625092610d8b0c83c706ac069836706be0ab428681ab01a60d9c03d80bd04360d9418982330c262bdc2e341ab81a60d9c03d80bd06be0e241e881ab00fe1a5c17d89d71796367c9fd8950835701ec1ec80bd03560c4410689a8835701ec1ec86050625034e1b3807b017a086c1b2835f01a606ac4aa820d0432085c0f18ab4835702f4069836706ca0d7c15681ab041a085c51c8ab4843701dc20681f0835702f4069807b06260ab42ee836506ce0d7c02989f10466048c1f280fb285610a414f86610af20a0455f87ec81a701ec1b283c7143a083412440bd86be0e241b283670a36086c05e807f0d2e0bec5e58d9f109d02f628d835f055a00240d5835f06ce146c10d82ad001201ec1c4831100a627c411983e50576184c05e808b157902f603d851b0622086c1b382330c260d7c15689f100a60f9415d812301f603dc1b280bd00ee034a05ec0bd260d184e2068b0c84370d9c03d835f06ca0f441eb8ad900f60f5c321836706be086c28d865b0c25190e03d83d90c0b045c26684e08a37534428d83670c0a0d7c1b28ad28c0b01ec28d859506be0e241b282ad0c0a083410b8b6f14720e9c292808b07ca10bc55e460580f6146c2ca82ad062617741af836700a627c4119882707ca14940458b668b2b0d7c004451b80f60d7c1b2836707a20f5c56c836500f60f1c2ee8249062208f436d4249862628044384161aa2e41f4a9d40d384920c4a03dc35f00f601fc5e5864305f6168c1b2860480f7190c2d1835f06ce01ec0fc831116e6058203dc3130c8601ec1b2836701a601dc15b82498466092202dcbcb0dae016a15bc52303e31d6c0ea85c681a7190c1b380d30c8601ec1b2836706be148c08f811709a239cc2ca86d9095207c415b851b16f610d2321c5a306ca0d9c321807f12062dcc4a581f9149644fc22e8b5e9497252c10b820d0b460d7c1b2890316e601ec1b393f11569252e189890386be190c03f8bcb06ca168ca33807b07120d9c188894b01ba255489f807503ba117409182330e5603ec15287090f9e2e4452589030cd22bf2525c5212419255603f8bcb07120a14144909f16ee0bf24a5c5231701190e03d85a306be0d941b3894b16e6255489f807508ba2b3c0fc820d1472292c321872a959f01ec4a5831292ab01ec4a58b730b460d941b3835f27e225541068217156b07e4567494b8bba0d941b3835f062228044a5895500ea01dc09182fd173603ec2bc828092ab1774142909f0cc21884209494b823e038a03dc5a306be0e241b2836712aa01ec03f869705f62f2c6cf884f176a0d7c03f8bcb07120d941b381d71f2e23b49f48b52909f01fc5e59467003e2d5c42f8709167a229c3e78fd3172118164e289d30dda2d4a286c1f902c3252c3028b1902c101ee2d1895500f60d7c00481ab862607e44a540f383ae022c561407b86ce03cc03d823300ee0d944aa83110491050600d8b0c81e701ec188895506ce034e1198b0c80f71434188895506be0d941b38bb5023e134473981d702821b64254876f113601ec03b82fd17360a04427840e80f70e240d5859f049607c40049019080a3e4c78b8f591bde034c03d80f28a1b0c444aa85a306be0d9c5ca850d0a4916560c98a9680b7016c5898b190b2a2ad45e5450d846614345cec12300ea2c32286c0090466))) (q (q (ReplayFast.packedGroup 6 0x10b62e4942a83b70354018802d0dfa221441f84211dce07e418982bb0157076c0554421805a089c1ab83cf8dce271a06ac03101aa08fc19680d90d1e0ca40df85dd0c5620ac17540d586be00c406a88df075b00b436e83ad110a46f437e89b70d8a1b0c3638ac903f20c4c08283791309035601883b501aa0b7637486e71329035606a8031005a1bf4442888b107e212c16e81ed10ca25dc51e84c12aa20edc48383bfa5fe1e7216ec2dd0982165430642dd85ba11a427185950cd2211444f822b0673172c30b42dd92ee28f477382bb0cb5035601883b5067200c401680d5091e11a408384e306da19a410b8845062608ac0829373038e0b7429c86e90dce030459742dd8dfa1ecc44586cb0e0a0b4c42586171851099637393ba83b711cc37e88832112222c39a81db04ca1574216924d1641099654083f7145d076e23986fd110642244458735110a0efc2ae826503b6503c1ba8fdb05be0f3c44f41db8e0e20fc20f86f724ae076c16f426585ba30c41328c28877f11cc37e88832112222c39a888506660efc1fbca6f281e0dd47ed889f15060f3e1578878877f1c1c42b883f083e1bdc4fe9257040e0edc86b8a8c86670b7451b8a3104cb19bc9264227805a1bf444286dd06ae217c113870518a630c41328333184100ce4838977145a503c019870c87770b9c2618a51197a30a4ab08cc6875b20fc408885f0d961c1455285f10e6e1812083c10703d90ce6018802d0dba089c44291bd0dfa11d436286c70dd221ec384884110261ed419c81f90be2312c6a48b370cea351a19cc313020a0ed42618cb0844f00b436e883f10be1b2c38287010c4617c461581f90e520b4a06ac02d0dba089c8de86fd0d8a1b0c374887b19fe296c65888410be21cdc06a4227805a1b74442888b111a217c39a88390e0a1b0c19c82650c96313c5888561044e493219cc6dd110a217c19c86c30e0a143462743398dba221442f8705111a20e4016833905a6041418981f91d16306462283f7145d0ce66138a2907ee3052079c95f0aba03ca16fcb27249a2c3c591940f16550b764f7855d161d0a864c3855d0a9e299a0fdc5ab0aba154c58e41ed8926160c23487870585060ea7e8534820f124c2c1846909c60b0c03292c3041a51ba018c35f06ce002401881070a1e060c0f686830f96544c36e833908ee4f3c21f894483db00c4083850f075a00220c1c46f0011041e004807f006220c416e81070f96544c0c3868313ee154c9e741078062002403f88310ca20b740838577021e27da083c65105ba002403f85950d02116a018c36700fe0d7c004883106be07b4004818305422924018807f079e0a4c16e80310dba217c43d87b30fb220d440986c70dce1bac7238b49116e287c4148b09117e30245ff8bf521360eec1df92010b6e073497294cd020e120c243856928fe0b7c0fd9120879f27dc16ec2dd0672300c3198bfe85bb18e4317833918110a8603f87050d861c1c34182dd0526066428d82658dfa1b440edc3b721ad066627385130a2e30ca0c1c35f03da002436e8a3d03320994150887b0e1221043c181db0df21bec19c88c50e22234c2e583cf028a2f6c5ee8a17160e052c0c143cf979e062c5e841db947a076c22d42a18e061c143618aa5184a0b7460b84211875099651e864d0a1e0994417845a84cb1c141e74199833228f436e83cf0e0a217c44282a10dfa076e64b82650dba0ce40ed89c912fd0f3e16e833911a507b61b3807f06be002441883cf06be07b450d8765105e1a0c36b89f685bb4aec16e46838e061c1419c8bc0879f0d7c341880f0dba0f3c4178a1b08ee08bc43683391292243c39e89408d0701fc0f680090a760d7c34186d78672252428a89448d0720bc50d89630ca31c1423b464f87a22dca325cc450b6e28ba08ec4a7023a54ea0f6c36706be00242d8807f06be190c0f6850f111226ac73983b7143611dc38281a50f2620a2321c5dd133907b61af84a70dba0664a89882f0dfa22144468887107e1dfc41c8a1b0c8608bc0f683b716e6041419c85bb17851916381870512b5190e36e888510be1c1428d45b18a3e19320c3c523030d118e34285b108c5181638186cd098630922d9c68508c7118c38c45ab93e6153c4fa45958b06138c296871c8a370ce45e2450d983e311c61682dd08411126224908289b7245c84d8912899f24642ac88d088fb0a444e54429885e461416b440f9a9e326c6a58d5728d23492205ca8b0c9e3502204c6ff0e0634ca1c6c19313390e26475855913650dee66f855d150d0dde86a924c855f1584113c669044d092e1de93550289078e4bd898d0e7e26d20e2c0530f59068e0298412828333945948c2f24ce2f92079c54f14d503be89f840d08b9034e1ea959a81a30f1c43840a18e86273a03dc5dd213e15e4330406d91d6273c0778920807f19b4688401581a2104a004c07b06ca0d9c0698015007e37dc05086b9078a0bd430583130f1a09f43598479174a195c217866907a20d7c1b3800901e602e428785210c8a01b2079c3d1263e0e32050c03f014245f403d801501a60d9c079821b0d7202e41898521041a085c5ad40f3814200fc8be8367007e00541af8365062608343c687bf15e62b4a050c0d300f600546f283670356165401f83c7047a0c4c36d84d3041a179c28786b30cae19442b089e52031) (ReplayFast.packedGroup 6 0x179ca2f41e3a8ce143c01686dd03c61f0c29c885f10da229c0fd82cd137d07ee36e946710f6210414c81fb261226bc67142ff806200b4001801d090603cc2878313046627c42f386db28be0bfc2df84ff05350a6636e86f7138e21ec420829889070d7c1bb41fb8dfe1b742418a7103f6227a241d0c515350f3e55f9470803b0d7c01880f30006143c1e7801b003200741b385e70db60dc424184b6879f0d9c01880f30006143c1b885a9062607e41fb80f50872501443b93430a6a1d0a18dc5e700c903ce1af80f28543001c20c41fb872221ba079c36703f600c40168003079e0ddc079820d042e01f436c850f05fe087c0b681930ad208da0fdc367006200b400183cf06ee03cc106821700fa1b640fc850f0306078c2bf824683c71194a6280b5140e0ba443781e281e700c40168003079e0ddc287831306ce08cc2678c4305fe15a409185bf0ac207142d581fb054203cc18d889e8b571b7442f88a70b56271c7ed89608b571b7443d884110be229c14c8fdb265e259214cc9bf12f60a644c6457789fe16fa2b4c01901f604e414d824685ff310c36e82e708ca531405a82ff25ca19bc4c6818b1369133e0188313020a0d9c0168003079e0ddc28786dd0306517c2de85c908ca531405a8a07147a133c972866f03c50dde416843926861d0c3c8940f0cde0dda29cca2b01e60dd453844e7841a018454a878c899f1bfc38286cd1842092c61843cf879e139c3b483670062000c1068217099e143c03e878d0db204e4283858907ed139e0188003079e083410b84cf03f200b432288770f22172c564836711bd133e287846f0116164c2568246879f000c287803106260d9c1b883cf090703d41fbc02d0dba0b9c23294c5140e0ba4acf83f70fb221b492686690e361c641b68561073207344c0899f12ba052c00843f7845e5214381895a879f041421c94090dba181c0e388df03c21bc21b8c50f08de0ed404541078a1e283a019c193005632cca154003806200cc001809f847e03642ee84bc80070d7c0198031000608340838217013e0f3c01681f906660d9c1b884e6879f07e41b3802d07ee045c24183cf0893064c8dd43cf88e61bf4441908911161cd4442883f079e17d42438ee70b9221c40d483cd128e11244b74483805a0cca1fbc1f906ce00b404083b71bca11cc37e88851116220c41f873521120ccc2fa83cf859a2a1204fc003041a00cc1b3809f05bd0b364db83f71375027e01984a70006085c106810700620d9c0168ac110e2027c15acde11b36128c14dd0ed0655027e04083b71caa129c56081f91e5a147c2418473059a29ea001c03100660d9c083802d0006519c15a809f015611b453b8a5d1a4229bc4d241cf876e495a0b2c29b0055027e01681cf237605941e6894705d21c9c320809f23ae179c1c58b8c82cb519c36e87b310fe0d5c373816510aa0f3c6ae8c5b1a5642345a041cf88e6073c1e6894705d21c9c226c52303e31f149f381f0856b000c01880330626045c1b3812f0ae221c411d8765289904be1d98cb30529000e01880330626045c08f810706ce00b40c991bb000604bc145c31306ce06a4438823b07a22d8c140412f88e6073c37e888b0e6a0f344a3924d0cd2095c14582b48007041c018802d00660c4c08b811f032646ec23986fd06ce10cc1d98871085e000c11d82570516073c38384cf089a04ba267c4a71ba23cb410d85c7216209fa226c88321120ad44918911281e247215ac88b0e6a22143d8924d05d2420c15a844d12f619bc4ba41cf8dfa221436e885f06ae1c144b4410786be00c40198367005a041c0e781f9041a085c16f876f0db6172419984e7090e1f2c52e8d21099e269429ac29127890b7e253899d05be146e9cb953a85bf26746fe90db0fa1073e083803100660d9c18981170a1a00b41e581cf041e0b7a0e7c02d039e146a1e5c313022e0a6c438823b0eca0b2214dc3cb1966114a0e7c29b237a073c472429b8dba2214443829a8a3730fc01686dd10f61ecc42086c505ba50dc2f7450d8b6226741d982c904764e5a23ac3850655041e018802d020e11d40fc8333042e0834019836708421dbc08b86db0b92379424384e79342154c4714487890e17c2083c475042e07e4018803306ce00b42d8899d020e0e342e4811716e60edc0d3848313aa121e421888b05ba1bf2241c1d7201612ec6c3847785ba1eca23ac0310066116e189843f823e045c210c1930db612f411d876e883f1b74442864510bd00ce1b3803287ef503c337924d16210f3e6a68d5518a62cec1038d5086e30dc437386e5138d0dc637e8885107e29120edc33303b642744314333a0160b7e55287b30dce26da0edc9eb0a9e156c64040d58d8a2b22019c03101aa0dc40194183857610bc189820d28561b646f08d9b0946060c195403386be0354018802d0066310c46f80ab86ae0f3c3d9403381aa00c421080330dce1b94670855d151100ce01880d5084200b437e8883211200cc055946b0946148439640ab81aa00c401686fd110a108438381db0156107c44287070c7e220c844888b0e6a0b7c2ae83f7066502ae0ed8031005a035421086fd13f2221441f9257076e1c1c055863f110642244458735110a1c1c1df82df14c61574a07833283b700c401680d508421bf44fc8885107e076c44f82bb085e0c4c0fc820d0be2)) (q (ReplayFast.packedGroup 6 0x11741e281ab0466079c09181fb01ee29e20d5c313051a1e320bfd5250d7e4cec070c6b905ea182a035c0a901e601aa04fc11f022e0592035c0a9002a01ac287808b07ca0d9c23780e080d7000c0548015013e01ac35c86b305ea041c1b38a26820f124c3d4406b8152000c00a809f005a14940698da105ba041c4128367013601ac23b4107a0ae09ec055406b90ca1304035845c8153027c054836702fe12940018015020e16740d5850f09a62ed4068c0d10476089e196832902760e2a107c1d7097625cc72541f7894a1b6c5da85c91b1106ae1b3802d03ae147c7da88ed0976185437294372aa105fe054817f0a1e06ac106821714061dbc06884d28357027c0548313022e05fc14c944c82ff041c00a809f01520d9c0fb8473005a1bf44419089110a215c41f836728ce1ecc5308a7b09d606ac8dc81f9076e0c4c0bf84ff0ce20f820bfc3b308364ed434d817f1836097c64641ab94f64eec2754107813e02a41b38015000606aca928177237612943e585b1041e143c113820d0bce475c05780c7020e4d3419492bf2779089e26891d70501083e04f80a9035600541b385b1187e1f2c01682c303f2089c10784eb04ca0f82161c09f015206ac00a8003237605dca9282c30503179c11d87df05010b0e8eb8bb48357027c00a80a9015608ec0d583b10533143c04f823b079906ae04f8015015608ec0548367005a06ac0fc91ef05be0b2c23b820f090e173414c41ab800602a41b381ab002a027c054831306ce045c2868c3f005a1b7423b84eb07c246f44428887109902a61b380a88333517c9cb83168153027c16180150332519c05481f9005a000c2ce83f9147a133c50343f9844e21643068265113d0b0e1b382c287cb143c9a187910872501441688770b7e0dd433882910ac24442161c003013e00b400a80a903f20664a33827908e61b7451e83e510fa13c442193091dce341c46a8d3883330d9c0cc4227844e1eca141c3f916c1066600a809f005a02a48f782cb0332000c0fc859b021e0a0c05a8ae1140d0a0e8f782cb03f2294c113c6c50dce2b244db4199802a027c05480032b0602ae16490db108902a600a809f005a000c1898367089202a42278173045616a402294670dba167451e80ab10fe143c05a8a07109210541f38540815300542249467013e0d9c0168003044e09e423986dd147a0f9443f887d09e20664141908910863f6c0548cab0b9605145984227889211cc04f8367002a000c161808b044d0b0e3598ba5018a160423c82c2844f28f41134605a8be4e5c0f245f180c2116a224c09f000624cc04f831302e60d9c00a8003046616a44f88019008a179c36d84b712860e6c292840508290f9651e87b284fb179c991401586be0052079c3670b69005600a80f30006027c024c217041a1ae435982f504ee06a402487d2802b0d7c1f280f3041a085c2f88015050e0c443b78081081a134a00ac00307ca027c22480f30be217d410b820d05ea09f47d58605022e095c06880148c0b0d9c15b876f005a134c28786b30cd2113427f43e5813e03cc2f885f506be0f922fac217041a01f419685e30d510f96224800301e6083410b807187ca01c22f8c0032b0603ca2dbc7fd29d62bca1f2d17d07ca1efc57940f3800603cc2db87650b7b0d9c18986b3046616f432b807d14121eb22dbc0f306ce000c4dc80f306ce0d7c18980030b6e1acc32b85bd88b22d3c35c45b793e20e3e15d932284f71ae413d838e81e70c4c0798085013e03cc1b3835f062611240018233053e113c21986b30d0e1b64119829f0b560cac09d863c8b570e2c876918f282910ce36d942b0cc21a1c7f04157894e2b04438823b089903ce04f831302ae045c08f819301e610ca226c45b065110ce04f831302ae045c08f844903260d9c1af802d0ede00aca15829f08660e9c12b84d10cd2143c22684ff988611cc37e8883211213fc6908a0b06ea507227fc4730f65055e1b38313000608cc4f880db02ae011427f82848a731b6429ac45b0656128c912854489ff1acc3fe848282af027c18983670006048c07b832d13e2036c11986b302ae120e209822d0d7106a60c981a90055116e89990ed0a8911263d58002884310842d98008884300c4004409f800600243d5807e80631d3c2cc8597003b1f7c80640038062007404f8002810b045c08f84488007021410b820d00060074287876f09a6034400e8085042e08343b780030a1e1342042c031010a0d7c21083cf84760f3c14044218006143c00e83cd859a0c4a079c23b09790216018801d0006143c0798085041a085c0f1828d0fa2280a042c01d006203cc8dd85c9094a1f2c1b380030a1e00b436e831306be047c08b83b509a20edc1e58421100630fc1b682ff010a17bc25d89bb0dba217c3ec947f12350bfe61f883d1086215443e8d2107c229741e68207128d03ce018801d000603cc17f820d0763085c46690db0bce0eac1d8810728990bfe0018031003a143c1898117289a08ec166c117023e00ac8eb8ae681e7000c018801d0a1e03cc106821703c710843b7811709a503ce018845b003b00c400e80d9047e0ca419681bf0b5a21d4194401d86be0d9c079801d28ce00c4016800309061b7417f81f9041a078c0fd84ff0f1626fc42f886d114e0b3227fd46711be133e9848ac90533172c4e041fb8ae2) (ReplayFast.packedGroup 6 0x217c4538b17112e205443689d3139e293ca07866f0c5a493458a42098412198c21a94c70ac90826104869c80e30a0c0188365055a0c4c106821700e20a0c156831303f2000c27242838062002421f803100120d941568003062608345b982830d661ae4343827705ea50ea141c3b703f22a5c2e4811284f71b7c9274141a622355a057c23b152d00c61b280310282549414180af057a00c40a0846304f603662d48233042e0362057c03102825494057828382ee18f2057c0310282118c13d831305060a343c680af095d0a0e106828d100e0a0c98c427baa4a08646fb85a30bf6014c1d5928f03020ee445e80c702b60e14309414182820eec0018b71057a0f0c13d81f907610f0e00183bb04320ec61d88312857b000c1dd8031076237920a0c1410776000c1d880310ed20c4c1068217057a1afc55581e7086a199411b802a828300c41e182ad0776000c35f80dd147a2aa44e784eb02810f0e01884a51bca045c08f84e08777043c01840359a16337c65080351a790dbe9568c970c5a29520a0caa918a229fc6028d2502820f0c43f414198a20dbc602406784ca326c53f8b390282019a13dc0dd04ca21fc43e8855108609ec16fc41f255a43646b28ca724ee33a213dcd4f1aa6352c0a08c8a83c7326c6a78c5114fe34940a0814b083a126a0a0cb6b1a9d02ae23c8718806302ac018814103c60d94a9681051286000c08140ab828200c40f1894303ae0c4c1068219042e0b7c055827706e214949a28065070a532486d816883c7000c0f1827b06ca0ec60eb81052a5a0eea13dc1e3028200c42c1951713ae27c43c684e683c70504018800304ca078c5b8827b011637dc1f9427b800609946fe8313076e0afc0fc820d0432085c1d883c700561ae40b1827a83c70d940a0803100060c4c10c91ef13ae0f9c1e6414187d204140a0803106ca0a8c0f1800307ca08cc4f890b70db6179c206928f029a415c07b8475018d1036292808b018630fc4e78aad098227346c8414183c600c41f483e505ce30fc001808b02820fce20689bc82830d940a043e58062000c3e083e487d300c41b280031bee20120f1c00303c600c41f2c36510090ade1f28077056d078e10c836503c61804a05928f0d7202e435981070c25078e00180310f8208646fb81050b460edc10d82892162181c0f18ca718c633a46b28d310bda2a3a0f1d3e3187e130455686c119ca330465a8c73185e295c4e685368283041400193e3187e133c44b887f102a1f1c0a08801098a0edc2d140339d1221fa018c1e300660ab422880310622000c08283f306e20fa21f9c3f309cf08cc2c19517173911463d5800306ca0c4c8f781e3055a0f32210c21722fa139a0f1c03303c6045c08f838c83c70ab401987ab094e1b6c2e48dfd0626000c1db81f906ca044e4e7892112f226f447582e9142900ce01982ad06ca16cc0018aa927c601764e784eb137900ce001805d020a0d94a968103022e047c0c9836500661b6c01483a90996044c2df865f0b1e0d0c3f280770821040e0eb83ba80bb0d94001831303f208642d984e50842079c1b285b30626085c10680031552038c06183650626083410c821723de038c0fc800316e6040c0f183b708a213fc02e8a8e89ff0f1402ec1d709fe09dc398805c89ff075c2038dad0a1e296446482e10c1e31646a58d3d15721b7c45744518586431c64d8b391a6e354c2288a7e88430d94189842103ce27b40814421843207e4001842109cb2aa49f180dd047b21ec42084e482070c4c10b820d06ca08f4081803289e3000c1d883b716e513ae4bc89c513160ef40d244e5939e29944e244cf8dc2262a260cc0127c62ab443f8cc119ca31cc66f8855259910364a98967060a1032224d0c5083f17cc7bd85cb1ab50ec64de83b1218d10364a98979138a266c4c586f50b96125c27243f9939e25e44e2899b134e26cc4e5849d0ac61d421f4c9cf12f227144c583e913790f9e3a393730b06137c45682db0a86263ca5a43e5856e148c5bf43e193f62a2c543847b14fd0f3606e872b139e24844bc89c5131626f447583bd0c5a021c6be9336878b2a1c3168a7e87772dc4490897911d620344d943b3876e37421d8c9cf05bb26f431689c48587075c36f84bb1b090996382870118bd079e0b681bb037a1c72001c3650005056e01581e701ee141a06cc045161900562cc815a8007000c00a82ad01b100560018957002904d622e804b0136114c05f9358802b000c00a85a281e71b743d986fd10b228ec44288870c5100560018219002a0c4c029826506ce54b4079835f005a0b0c1198123054a03dc19591250716031434f8ba505fa0a24002821b081a562409a891e85870f5c0014265800609942d142998e12225c36386e70f0620541dd4281928e11da132c01500060864189805301e60d7c1b3952d020a00b436e83d70886048c41080f729920b2c195832d070a08ac132810f147a107c384887f112e1e0c424881505021ecc8de86c707750a062e4802d0a1e02d4a3b86e707ce1862132c265043628f4045847684cb0a24132827ba0ae1f7a132d0b10c0e4acc23b40f3855a000a00ac003055a01fa001c003002a03649df8009015308fc6ee401586be02a4079801480d74494194401586ce01ac00180a9002a05fc412826500360f5403a80d30506104a132c60b0136))))) (q (q (q (ReplayFast.packedGroup 6 0x374132801f185e2f944e6803280b700c4033800300b6248413f8525011608d40ca828304660c4410482a51c9e0bd435987a901a6166441086c90a890a0e02d827f0a4a019c35c86b306261a34534423580b609fc292806700621ae435982f50d0a1a34069809b23c9016e03380310446016c35980e10d0a08d213fc5b50061019e1b2806684b30d540f0caa917ee00cc0a58a24835701f401581a9272e0eac229413183560dec098855d14fe2a3c4fd83c513222a2a098cb2919ae33a467282e90c5a04c20d5ca350aba30ba0a0cc5918a243646314071985e30e44618c4880cf00c403881730282019c149857103c206aa033c14102e6000c033824983f208f2033c0030282270c554817301ba01c403380310626226c08789cf138a26f499b83b716c609243d685a88493075c5558745045b031c1dc838504b105060ab807180ce00c4001807103f2083410c8217028208f40c181e58ae20c6a0a0c07100ce00c41e88b73022e51340038217041a2d64526802a80e3019c0188003062604140b98071046627c414f814103060dc414181ed04ca179c2d484950a4a007c504804b06f22d8c7278b28828327c485b86db0b92273c4e189bd1552037408282dd218a17bc1db845d230e181c4e18aad131501c603383cb0061019e018800302e601c403381e503f208340a0823c83cb01c435f8067000605cc03880c5003e037455489cf138a21ec42089bd0c5a495c1db83130466082422e803082af1d940184071800605cc0188071139e24844de82dd00ce022c00f81e502ae0c4c0fc801f1d1621b436f924d0cd208b443e90c50d562ac2116c70512cd055e08282bb02ae262a0f2c00300e205cc033808b003e2aa411e81f90626041455693b280cf01c40b9803103ca07e410680670ae221c40d34067800626f436f89cf05ba2aa453a8ac909e2172c0828ab900cd0796018800300e205cc4e789bd12420c4c08281e5094e04742178e810a1e09941c486df290a225c1f088350f0216ec69e847b1a8107960388313023e00c40018173137a1b7c4e782dd12420f440018aa914ea00c4972866908a6117489f8b4f0412026c13f802903e602fc5bd843c80e3000c0b9803103ca08b40fc823d0b061654038423d81ba2aa44e1823c845b00c40f28249062608cc104845c843710f48608564841344fc5a7953083cb00c40dac5231d3a0f4429188dd08b905ce4ab803082af0994370887f10aa0b446858c39040e34420a0c29303f503160ec858911e101c69b9805d89be1a640da4035a86a2d5a018c36706be00c4004803500ba050425681e519e20314156815701b6116c19584a30c1207747548503082901760388035041201741068219042e086a02ec003006a0824018800900e204bc227823b045a05cc14186c9008a017413c92f480bb1cac3a6805c850754ec9cb86da845b168c2fd83c90db20316a9d843720fa03140948544841301c4018800906ca0ab401a815702e6113c84f822d06560a0c36c866529d60822141c0f70a6908b61b2909f0476449422d91330be212cc3338045080a104a104c23b090602ba038c03500620024001831303f2083410c8217045a1cac03882832b060cb41048064850703743a6828280e300c401a822d0626085c10c820d08420af4003806100e2128c36d85450bc60d0c20942bd806200d403884a300120c4c10c822d01ba000c3958217041a0184194854506da15844e982778a1644e2038c0090626085c1068070845b000c18982190e9a129c3fd8dff0a1e2dc44e988eb133626f44d986df2719089e25181370c4d086e030851b00c9082625194c882af055c00441e1846618120a0d45f095a0c4c106821901c60a349cb94f481c700241898217041a119c09c80718be20caa01ac031006a01c4071823303c205044f885e701b6000c1b2952d020a1b6c39981030a4216fc2c590fb08210786018800906ca00d403880e301a2427c4f88233028205cca9681050006078421986b30db2120c35c85ab045a0cac27d841883c3427c10481028283038c0188009006a06042d1814d027215a4195840721da4c6a071c07100061cac0188009006a310c18981f9041a086410b80e3028201f42e482df15920dbcac1822681c7000c018800906ca0c4c10c91ef006a01c42fa82770d720f32068c44f001101c60188035176a147c00484a501a2134a033cc59150e07846944035806a0c4403340358006038c39580710062310c10d814101ba0af413c81b910be225c4538815161600d42858ba90762439215ec00300620d94033810501c60af410dc0310012038c001807106ca019ca968105029a168c01280f7053e0cac892821b04f2040a10dc40d05fa086c14443b19ad20dd462f40e380ce000c0388365100a045c0a6406780e200c41b28313043207e4621800301c60eec06e872b04f206e41d8806710be225c95688a7102a19cc585850b0ea62ea459a825f1a210eee01880710626038c0018219042e08340fc8081076e09e41d8cb7105bf310c0a086df089105060a0840e81c701c40188313043207e4621800301c60374395828390be21f4453884305be2c5a071c003062601c410b820d01c60fe2038c3b1006200241418365055a01c411989f101b6113c35985b709050ec6018800306ca0ab41418071020a0af6621872b01ba) (q (ReplayFast.packedGroup 6 0x2452062c8ff0a2a23ea05cc0b90a2623e205ccac713b62b34559854b154d02be44785530aba2aea04fd1c30b8d002e0058af4807b00f456e8ad10a222b1204dc6850d6e4a2c8d785a12526468a005caf115d62a6455780790015021652b89fb01961b8484c4081a64e3502038c1591425019e4fd82b31469016e4f480358c6a2a1a019c6b723323eac22e805504ad003e108822107ae0202006c003066e0026479800386be000c01a800f047e29f4277844e8007002401a800306ce1afa001c36506ce01c40018067002600340828aa9124208cc44d81d7010a0a9402d80dd00661c2443f88970f9e207c40a896713960a444d381e10e4a3cc424c8533242a426a042c00f1062002203ec5cd293101c6004810f006900360338003001a004c1b28df7001e00242208aa901ba21f43cc8921139e26f44b3883113960a440428808801b002401a81d9070e06fc0dd800f0626083410b800c80cf00d4407800e80930c4c36d81f916f900360068822806b003c01a80670092002411f832d065206fc09f945b096a189a024c049001e08fc1968329037e53440018067006a0baca2d833506ce177413294c9034e037429289bd003e21ec420807100f901261b38365009101f618981f9041a085c3fb85f28093003c9df8003006a01249d9808b003e01f4132809b020a0b444cd409b800600d402493b30dc2007c49089cf00fa099443e8799139637dc4de85cd12ce0a4435d80858cb64c2435282b280930d9c1b2800300ce1f044de800f010a272c2e68049277e026a024c067094e021440d8117023e012204dc7c1000637f40d383b7062607e4089408580ce190c007407d9062003a033c00f00ce1a8c004406780062aa401a800f00fa14940098067047e0cb416494d1108a03dc4de80dd0b920c4c0fc90c50be601c61d187e680cf0d9c001803500fa4ecc37080131552019c4e5870910fe1f3c40f836500e101f60078003155200d403e8365047e0b241b394d1108a009400c811714ea17242ee808106260edc0fc83d104f6078a03ec367000600d403387c106ca2aa453a89cb137a1b7c43f881f0e121f3c038c92112ce0a4453a89a724ce07845fe91a917e1019e429800e806b019c0078035047e0ca419681bf108a516c36c94df0715019e033800f006a08fc194832d037e53441b28003108a0cd41b3831303f20e2c4de89c30bba172455480dd049e4d6486285f3076e114c4024067806a003c11f8329065a06fc4228061866a037a01ac367001e00241b288310006534401a80dd0446270c490806112ce0c144a94035801e002401a83651062290a030c2650e121f3c4e5896705220962024c00f0fae2a4c36d820d0ed900d61b2800f001220c401a8367009100d6127803480b753440074049801e002402482190baa403c3e08a091bed01264188ada806b160c16d86470e3900c630a866b1571003e1af8367001d00761ba881c801f00c41b28067001e00740b98035041a021201ac03102560c4a00ec01d0012003c033805b06ca00c402485bc801f003c082807d00ce016c00e8365000605cc13c808b0e9a037400f887b102601c44e9803506ea0de416886d51601003e03e80670062016c00e800900060c4c6fb820d042e1d3406e8279003e21fc844958313a6003c5508061044e1b3c1ac832e801f142c4e589c50ce2003a03ec07d0622019c02d87b901ba007403e83650062000c15d89c30136075c292808b0b3e06e47d989d3072609da04dc9c301ba041435c8b4f0172117428783b713a101f6018805b003a00241b280490625019e1b2827e80b7019c03e805b032a00c2033c06700b60d940188313041a0864042c21701b101f60ab806780fa019c00e805b06ca00c400181730136037417d89bd13a6142c04f837b038a048c0429517165233a4a1a856105d218b4129409f93a6142c17d80dd006a0714042409b80fa05cc00e8067020a000c02d82fb06ca1d3406e89c310fe422443d8813139e293c4e982dd25ca503c58a408582461b24a8b953b0ac2106c3a9837b0aba0c04545407d80ce0c440188067003a00241b2807d0ae20f3c438407d803a000c02d82fb0d2e00c42368a750b3e06e46d189d30a161d4a033c05b003a0d94001831303f2086403380dd02620bec3a6887b10fe21048448141162e01f433b850b210101f65588aa280b7007400483650062027c02d808501a202bc36c809b042e01f204dc01d00120d94018809f00b6021406880af0db201f4029804516a101f611981230ad203dc19591250716070c04d9415080e117202dc0090626038c106821700fa1b640c9823700b605b204fc031003a0d94001809f018a05cc06e81050e9a0aec4e189cf10f621fc16e89d310264224527932f0cde4b9450c40c5806200241b28117023e064c0d4820d0515027e00e800906ca00c4033818300ce000c18982190491019e327803080b704dca61401d86ca00c4033805b013e05dca92801d02fd027e062805b0062019c3d5809f032b05cc095c1c50b5103864f8823304f9027e0188117289a08ec04f40d3866a0cb2062c03100ce0c4c6fb820d042e034c06240d9851a06aa069c19503c9031603380310f561acc9af80e080b7019c02d87ab04fe05cc06c405b80ce37dc13f805b018a000c49086b30cd21a144de80dd003e272c09589668067) (ReplayFast.packedGroup 6 0x47c440405b80b60304033800305f2002c08f811715be032c04290f70101032e08f80af899a02ba040d52d010253f4065405b80ce002c08b80cf00b622ac3b8800b022e019c067805b1daa133480740cfaa56278c0e4405b8016047c08b805b071a04ba02dc00b022e016c36d84a90ee2002c02d86db075217fa02dc00d00b6002a060c1b5001a002c06088ab00ce11bc06786d90a760a8c188837d10e1033e08f81170f121342060c0030016019c04f800d092616fc2c68117027e11bc98580c107521052060c00d00060682033c00b023e045c265806716f22a4a033c00d0016132c287800305f2047c08b806715be0214040811f022e0b2487a8164810b000c9424081aa5a138440d82cb025e0014140880480cf003400584cb0db6016e001877a80170d7c1b2800b277e086a005c0670182002c36c820d001a000c18382f9010a020496780f31d3a05e425a831300b605f406784a30a7a05a41c2872106621884003806f0829033e04581d71d1a033c01689bd036f18ec547417d8626000c006800b0db203cc026889282f3000c00580c100ce03cc74e81b681e702049a58066810302140eb800305f2019c060800b0db20834040808b03ea2b7c6d08fb5206e375c25d80f3004218542e6831303f24c24243801e81e7022c173847701d902ee01688ea810b019c060800b0db2083400684930b7e16340be92cf240e11643b085c68103030474e806786ca0834005821b262a030403380bb23821224040808503ae28f4045831303f247bc74688eb11c6239c0aa93088177019c060800d0006020405d81d701160c4c0fc91ef11420564ab680f31d1a128c0b4838505420cc2079c08b147a085a05dc08100ce0216060800b000611bc0db4081801a002c03380c10db20c4c0018845241e015426c406784364efc005831303be086c03381bb0006003417c831323de07e4106800b262a022c51e81d701821b641838c3f07f612dc0808e8d019e00b40408a3513f60a440424067841a086c98a80c1000611bc9df8c3f05f237b492e81f900ce02849a182e90176262c4758a1112f102ee0aa940508720a447fc4067a3de07e4106821b262a000c17c80c108de30fc0f380bb0e5605044e580ed1d6a365c72e8f4f0e1205e43da806681770834005821b262a03042378c3f092a1b740aa88df0b7e158443f80f3103e1ba405d896d0a61079600181e50625032e00280cb12410796880884482fb0304237800b000607d40be81b78626228445d417d801a002c00184ab01de0c4a02ec05d0b8903061b2800b0db2086c0608525094e05f410692cf000613240db417d8016030429284a7041a086c98a8c3f03ca0c4c0fc817d100a303c0aa899711aa4c244c941e5818214940ddcb99043503061b2821b049e0034189800b0db2083400180c1114205640dd8523096e0084249884500de07920ddc313000603040ac88a10436002c106800d0a4612dc98a89428183086c9a5800b04364efc1068223001a250c29181e7187e1b6424982eb0a1e125400185f906560edc203836d255e19a438b85c3038e0304016872b028203b41cc81bb0fb1030661f82f9044e05044e780ed018240ec8128914844f237c1a08b4911f1088e34794a2836f2b5c0db421b86ca07d4189800d000608660ac80ee83eb002c189800d04221b640018245108906de22984130e3e3d8a0abc08b03ae06dc6eb88ef1eea3e041558f86813707d404d40efa2025132005c00d0006055c00590f501de0c4c38d8007064e0914324841283cb114c22e821b0ec24dca005c31300160d94006800302b25132077c00301dd055e005800302ae0d941ea92850625055e0ab91d7001655b4189415782ae135a0cdc331236a1c720abc3132186002c00183d9244d03be2bc824480171b6c0058ed5062617dc11080af8832000c89480bf26d1016e04581d700b600f2036c1d70282016e6eb81551f69002e36d85db1daa000c122800b1bf21492005c00d0db6175c76a800b1286555c0f6400b8db6176476a83130bee002c0cd86b28017003418986db0bee135c110849302da143c2ec85d706ca3b54106800305f2002c9198f4d01de44a421d80bf0d3201b401689cf1396016c0ab867d01da3ab40f281751c6501b617c8c3f00da237c23b400b86ca000c17c83130db617dc26b81f90bae30fc2878ed500163e0c057815508ed08361b2820c842f23ac47194cd11d108361af800d213e53f436c88448413031448441e583ca18d46538087168907966508087167d016e02d8a8e83c72d0c59989a31651055e17c8a3f153227a455b80791cb5002e17c8f83001504468618110807b0be4578803d15322abc03c815683c3312461785111871076634980c6838b34c431d8ad483872b1466b863b19d106ee42b885f0dc21af467289cd0ca506ae0618aeb155e2b8c54c8a3f15e21b7c97941a9aa6e05544e789bd032b18ec4844183895a164caa786990afa11e458f417f894a175c36d4173955e318c31d8c5082af0a447fb414185f22a645788aaf13d201e456a829102963d1a06fc291101102066728ca51a82037c6b280810d4d04de25087e2826318dc1e04113877a411a071c155187e0b9c3d940df9a2235042888ce481a3055406840d982aa22743d940d18e0a1c041698c2a8173055461f80f30172500a065c9190a2a))) (q (ReplayFast.packedGroup 6 0x1ee4005800300f2019c1ed83d3079245c403f86e500be143c18982330246208407d81610ad22dd405c407f8016000c485405f8dca000c00583e300be1eca03cc3d724da047c08b815280db002c001943e80cf1ee40aa405b8f7201fa01cc34100bd002e1b3800a80670d04480403181da01e2006c7bb00c9002e1af8031277e0d940058031006600e402d8003274e002c00683b50072226c001800d05f200c4005824d0102075c03680450096019a036c00d001600c4019803900b6427c98a806d01ba30fc04082e710fa210c44b881500060be408284430246172430f94770352143c26d8005014604d41db8db10bde260a036c00d006600e4018824100164f24438405b8baa19642218a09044217fa01cc365001600341da8039001a016c00580310066000c189920f009a05640b781d7000e0be4126806781d608b202dc3130066000c01c920f00aa001c01893f1001500e6018800b1daa1e8c189403386ca002c0188067006600c4005800300b601b40ac9595010201b4001800b006214ac019945500b603740ac86bf02de30fc173887d0e6a00e420081a9011e19a431286d90092281c4de408fab120b9c61f809b02824bc44e740398102002c018803300b6003435f806d000614ac61f832d02b205bca2a82f903f210040d4803904aa0b9c61f814101b20354480403985ce000c27a80850092011c01c4081821e002a036c00b027a00c202dc659094a021408f805a80670d94018800b0066019e34493ae806700cc1898003001600c400682f906520cb41c2813903ba0934091804b018e019c0eb80ea80cf002c006832d2aea0ca2019c00b09ee00c60018031220200cc01880030626017611982448067000c018800b237607cc122403180660c440198031046627c402e800b00ce16a42f3804500a6532c36d4067806200cc006800b065a04e409180530c0100c61b2955f001a0174018800b0b6254948dd93590f9605dc001832906da1ae41708755236211640d881ab06821b746eb8131084623d202ec00d001600c4a9281770066000c3b480c7015e08cc80682f323620a7c23190cf08ba023c19681390f4900c61b28033062202b400182f90066002c033805d0c9a00c456f806d046616a405282a500960014ac4406d80161d940018033015a019c005805d0c9a00c456f82c32a5a0bfc0fb820e8063019c019808104660a94006800b015a017400182f911360b9c61f832904c20db403681412b12055436e84650136217c174803128e501762c4805c8103556c0054067801a002c1da800d001602b4019876900ce02bc07a80a500060be41fb8080815f045c08f84fc815b00cc18880ad0016060c0058033001a02b405785211136143c082832d09f204e4a138719024615d4029804b08a6040c61f82e70dba0a6407140af8a3e002a056c50f001a00cc00580670a3e14841da80a585ce003400182f9075a0206130890880cf002c0bf808080670d94019403983ae12ec3c7890080670034005800300720c4c0528067114200cc088832d0d72140486884168067002c001815908c61a1401940a5801a00e4189800b0006019c45087ab14820442033c313001600341da800d00ce002a01cc00d0072002c00182f9062607e405280ad15be0ed407a823d05ce02bcac48a0708ca02d417485cb1b322b22056c0a50626003400580670a7e1182052c31303f200e400580030a1e029456f80ad0a4202bca2f829303de07ea057c23d05ce0cca056c003062602940ac81f90072003400580ad28be164c0cd954f070a231c0b49558815b2b7c28781db04790296189800d0b0e002a033c5d300ce1e7a04dc6dd25ca119201cc3650071019e11b813902da0e141984039801646ec001831303de00e4112805b80aa214201cc51900170d7c00583110072002c001805b0466019c9df824480cf002c006803900ce43e41c280d280cf0d94052800b00b600e400180672692026c0954067801a002c02d8233053e029401c800300ce02b40a794a1070a1b6419a81a0815b002c4f880db0a4a16a4070804507364c2c2084067801600340018a231089016e005800d00ce22ac02d824110e1019e005811f0006016c12290f5099602ba02dc00d0016045ca26403da386557201cc00b06220d94005805b00ce032c06480c1019e465c0828003015a00f400f8341007100f6001808b0a4a0be401e815501a21ecc36386e906f225f201ec03d03c626f40ff80ed1f9502b606080670016016c4f8800d0006124c094812f216e03cc056850f0c0e470c20b412f846627c423494df0d9218743108733034503ce005800d092604a4065805b00ce033c06480c1232e27c40828003216e1b6c2e48135076e237c61f80dd01e605044de89cf218a18ec2f740f382aa36c43d986e912f9033e4f885dd071d029600680a50015032e1b280c100ce016c005810500060be4a96909f262a032c292808b147a393c477834103c5032e00680670182427c98a800b2a5a016c4f88003128642dc76a82f9100a0554002834111dd03061b280c08193175450485fe81830034005805b0466000c17c829f014a14940648156814b124c06940818bae282405240678016016c1198003048a002c001800d00ce03ec07b81a080cf5134006405b86ca0034005805b1156019c36c887104822112033c05b0016) (q (ReplayFast.packedGroup 6 0x149c1b1812f0396122c04c93bb0522080c1cf41458aae052443040f9927a1acc07c893681331bf4442883f2aa248fc49b405786ca015a02cc765008500be133802e80af005c1b48057019e097468c8145005a485c2ae816c80af34640ae816b0a46016402b815680b305140b58d1927a2057411f85230132010c10980590ede0cb407b84d2828b2784016814504ba033c1b491bd242e22142ae8149041505164f0814502d6148c68c805702ba055a0a2c16b1a32172c90b80992afa010c2af81f9005a0d840a2416baa6634640b58369242e15640a0802d02db0d5c805941b03f213ba0b5c1412a66278401691bd110a1b7c1b492170ab208bc10540c5868203120b4c13905364c6a0b2c705257101fe33786ff20920e4403f416187020ca204ac33d09a9015e04a821300ea0f6408d805682bb009411d944c82af28143db4155a1ee123474e4153818e0e140f4414595921c140e54141867a322209fcdd101121b6425584a902361fbc25e40998a46000c1e890f71d3a026422e413d812e3e6a09ac42f0b02161422c8091018d04be253815f085e35bc6f0815d0326067a096d40d09d102ce253859728f502ae05980aa80b7016c8b1412b829611aa094c50f1d0103ee2b08300812721e415788a280c73a042918062809f10bc86b8459009e024c16382c10d6e09ac0d981630fa503e6334886681c7129c217825129ea0edc012842d0bdd00361e8800c80c710bc253876507a227946f081bd00c50036291800c8087038c0018043001200ca071c00900865512070c01706d5019e37485de8087010c033800301970d0447b4067808655ea02dc3091591010e021805b01f2155c2af80030682277a02dc04303ae016c0018313019a0d94082952d0682375c40588ee80b7010c0eb80fb005a346402d941b067a54cc3ab873f04ba13bc4f086e700ce32244cc4067867a00b436e80cb125e1c0ca1b904680b7346402181d701f600b436e86ff0dca0d5c42f887b0a1e20d4453884102560cf4a998c890eae038449792490e4642cc3348375274a249c4f08361208e29b42258e4a8087019c021855f00da485a021c04300ce03ec036941b02521f2c68c9217005a1b7419e892d125e1274381887f0a4613bc40f85bf13c21584823856f069a0edc245805b124d028e24981d90e321634063404380ce03ec01686dd00da0974a0d8d190086143c06784ef08de1dac4f086450225019e03380030146157c06640a380ce03ec189810506ca0d7c00186ff005a1b743848783068223bc46788f5010e0dd40c281c701c5023e1de84c480cf04bc07d802d014604b404783570a1e019c09a408f81f600b41ab850f014604b4047813586ae143c385848b014e0edc4ac40a3825a1bfc07d802d0dba028c43d884104ba552c245412d825a04be2af9216825b346409680fb025e04c62ee823f097904be37f86dd005a278482383b70c820ada096c0fb014604ae68c86ff0dba21ec420802d06ae033c12e8113028a03ae07589e081cb0e0487c84c7051a05aa02dc38109261f2c38e85230b1a016c38d85c72616076407284108253129c10286da820f177436d41038bba20ca07dc8f3000631f2079c201059d010e1de804281db144c1ab40eb8b9220ca071c3570b822262070ce551ce6117c1db835b282503760018dd109b212ac985812100ea104206dc51d129d03262f0837c817312a41f840b18802186a052c701148d0216042926280cf129c096405b8d1e1c6a006ce7312b1002692e8009014a003408c85fc801b0f5c004c601014a0da41db8009001a036c05c825c801b002406e800d021e033a006c0090f7202c406886dd01ba003412e957d0ab6217c453805b1a32143c03383770192506a06ec3b701b7002403380da81630d8c052400d87b600243dc83b7014a016c36e83632816034400680b116960374287885f114e346404580c91266506206ec0670012038402d80dd008602b44998a9c81c30d5c06e80431a5902c6052805b0012019c359825d2afa156c0588ba5283611fc6db835681bb1ecc19e87e881b70974abe855b00850036240800c81631acc24980d52ade043c35c874b0fbe031c16c80b081b3129c234858326e6150c23c877681ab160c3a540d38b0210c44f240d1867a2d72052d55f0149032e2d88593296e46ec4639356815f16c42c9873a814b002403387b9014a033c05680a3015d029600b80a480871b7402188850dfa1b0c7a240439022010a052c0a50012032c067c33d10d1032e004825d242e1ee403380c0814b1ee4004806704ba485c05280b90183157405a8701232a0b4a05ac55d0f6624e43738230814b00243dc80b504ba485c2ae957d0dba030428787c3014a0874a0d833d126e24d4523892e819305340c08019096204e412389e70655030600480670f7202d412e92170aba0d5c10e941a816b002402d8067016a28f468c825d1266506c37f80c10173145ca9940b58f72002402d8067016a029468c88df0bf64a3c36c80b928360304287821f03aa27fa060c6e50f6502e60839156816b15fc1908316815f1ecc380848a815b1ba437388ca814b0cf45c940a3867a25aa04dc6d90341023ea9e8e551ce60e9c14a408180be37f203fc6dd0dca3fc203cc1c12541017e5b28294805f46b401740438086217a004c36506ce0d041af86010012) (ReplayFast.packedGroup 6 0x2bbc4e7941b00c60da428589cb0632072c1ba8ea722d64c0c09088a727ea01a458287c90b4901d605c879b07be046c26c4023804608fc196813908020e0c03a841300aa0a1201fc23f10664e9419285dd0a5e0ca2011c003004a1b7c01f80a9139604a438088b5164a506c1b68107047e04a4196945b164a0dfc1b68003116a506c012803f0152272c36f80670186167c0dc80232272496c36386ef2afa429c679403f847e000c01286df139e04a445a8b25065a5134a0d836d06fe516c07f86ff007e041e097887f211226cc389899a807f1bfc0618067020e21fc0dc908922721c54377803e82530094001893b047e04dc1948043037e0db40128003025e1b7c0e58705045e26cc4cd887f114e1c4c3e3941b0b5a04a209bc0250006057411f86df018604dc3b781070652010c132836d037e21fc84487c7127604a611f800303960c0c1a789b31336272c38982912836248434a83a30fe60a1a061d3d102ba04dc3b7802b020e04a402184d728b60f4415f80c2826f08fc00c944c825f26cc2aa898a825303dc021412190d6493208ec6ff0cde413202dc5cb00b5010631685cb0de62b2402081fd0612458c24f813681331bcc337809881f3125c5c382d081eb1bb4337887d068e3fc205ac66f016903b6377856d0dfe2a7c9c540eb95920c341bc40e38dbe225c5648e6310720c241cb85b9214213747b240c58dfe19bc0ce40b5924a4be204cc56d0ea501f65549377081501ce253839b0fe9019e253862680af24ac2aa8930808708fc1964025804a000c03980cd013201b437f802d0682010c02b88f906be157474d88f506ae229c7ed850f0645015e00184a509e644b43208117076e019c27088fd120a154c053404380060d04066806d005a23ec02188f90aba03b2021c00300ae17a403e850f008605643d7920f2899010e00580431d0207c203ec05700060d04066806d0dca1bfc01685e923561ecc442855f0aa620fc42b80cb11fa049c00188ef06be0c4c47a80e3023a241420d807c8133009404c80730006033403686e50dfe015c01686df068202d447788ff1bae12942ac889706ae1e0428784d3020a1d940c28087019502d61a088f9031623fa04cc02500da1bfc001802d018a46ac4428073019a1b7c1a0954d11fd01ce1b3802480b30e043b1402981221092012c5e900ae01cc0148099004a097407c9217005a1b7c19e890d016a143c02c80f528361bfcaa48897125e1e0424c80eb076e12fc229845d0836020c1fa833b030903ae36f887b10823464016904701d617ba02cc25d242e17a4021957d03f248448f78087077a35ec863402589e644b409080250452016207cd2170abe157406dd57d0eca097204cc073067a24b437480990182033c0398029067a24b437480990182143c06d804302aa0f443d68e9c81b7346402b85e90f5e057411440c1805a1ecc1ab87030e0a506c4978873124d026619e8029242e01cc68c85e90abe15742a9957d04ba24bc25380b70252026205bc427092621cc2ca846929be19ec251868906a20cb204cc33d125a1ba40168029242e157412e8553125e129c2af957d00ae2434039806307660262049c32d01ee5132033c4f301b60c5c67884fc80530cf4039802900ce00b402b890d04ba024c05a850f01ea506c43086ff290a229c1918fda816b0d5c087941a81270cf42ad854f2afa24bc7268d95062e51ac24581cb0836051c2e682910caa217408787cf06a6506a033c25d00ae0cf4486802d019e24b405a86e900ce153c37e957d125e221444587350126506c23480d50cd249349354093867a00b4430833d06ea21e4049848b14de19c493580f913c100a602b833d121a01cc68c802d0dbe00a405b84f3225a1f2c320811528360edc37f80a7208e122c4f084fd032608fc49e84030c5649ac33492e4816f00a419e80731a3202d4287813f078e0f640ae879a816b24b4374802d0f661c14430402980ae0cf44868073005a02d489687cb0c820454a0d83b70052122c06d91b9125e20f41b190890f8e072c1a985291fb500a6279851d09fa00a405c8b55125102d619e80731a3200b405a850f027e0edc1ec83d102ae24a4012823b094e11bc3ea941b13c20ca492b836d107a4224a6990ee816b0cf449686e900e600b437e8885110620fc84480b5016e0304a0d846d06c6015c0168831014627840e790f281830cf4497892d112a218205bc02d094e109c05b941b0b061f6a05bc4a710ae0cf405b848b06c624fc0e589e114de03e493540b782be024c1ba81ca816b0cf449686e9005a1bf4442883f00ae24340398d191252129c09f83b724ae026408389e080e754cc0a292170ab2075c02b812f1a3200b419e875700e6097405b873f06ae402cabe941b03f213bc05a80c10e060a4c4974073867a243490b85590bd212943b280432afa47bc0438073010a04141ec885082cb155c0a4c7652af9051619e95331a3200b40a2825d016e15541ab900b283607e41b184ef02ca0e744f04145825e54cc01687652afa155c5da8de5076e0f1c1ec8115014e13f4245412f805a04bca9992170ab2075c0a0833d0eae24b43748998825f54cc0168363025e097419e81cb125a1c14374818a825f54cc016833d125a04bc49787030a9a2352097d533067a015c4868141005a24b437486fd110a0514abe88570972)))) (q (q (ReplayFast.packedGroup 6 0x52c29185bf01ba15841db8533268206b202fc1d32ab901064cd89c50082000c4e58023283619c40e580df015d0106001941b133627143798041134e15cc158804fa8361b7c4e7866f0ea5010600181cb0e0a129c06980290d72000c17887df035e0daa014c4a7138a273c1d981a4801b0074012899b002208fc00685ad00820094008846d002b000c4d3849d1396072c36f957d002a235c90b4015934e10740e583690e822482006c0250006266c00886df283604c44e58015134e15cc24e90a70019008ea0d86ef0dbe273c33687cd0ea6106c2b0857313ca269a00ec025000600442f4801d09260574027805f004655bc0638075134e154c2a892172afa00a43a54075894e035405b89428047008c06c81ec80bf000c012805f134e154c2a892172afa148c03a405f8006129c3ae805f2af9013e01285ad009e124c12780c70006269c2a98551242e4784abe404f847e010625394df28b60cb200ec0250006266c008941b0082271402780730006272c33886ef03960074057d38f124101ce01280031396506c0088023004a000c57789cf138a004425380731d2e55f2039c4a70022000c36f844500be229c11d8afb25f1013e001802500c6273c02789a70aa20036006957c809f000c25380d300e610bc027818f06d501ce25380032afa157c90b81af0c79018e001802500c6269c2a98551242e55f41e8813e80c7000ca0d84a700c655f402f823b1ba20ca41db836d054e06b202fc55f242e148c27681568083000c0128131002a008e4d385530aa2485c0c8957c802b08fc253844c8023009401180150022010409789b300e60e04195813b00be272c3ac807680bf0e040128003131627142e58361029e24844e78aef00be1c0c36689a706c60a4c1f58081849655f202fc98b0b961b7c0d2811315920edcabe820121ae4b4402f89a680e7000c09789c513661b7ca0d86ed00e6272c33887cd0ea6106c2b085670ba2269a039c12f138a26cc001941b0dfe262c2e586df10fe207c03983b7077a55f486b89a725fe4c92039c00304f60d84490820112750106292808b004a000c4cd898b025e0d8c09283eb1afe0b42008c02500e6272c0208011002a04bc011893300ef27144e7847b002e2482039c0410022009400181cb002a04bc01189b30f561c144c589c50b961b7c4e78aef034a044c56487092afa1e0c14989a700be4b4425f82012ac20424490405f931612642e580eb12750106012800303961c1400a812f0046271404580250006262c4cd86f30b961b7c07c893a8023009400181cb0e0a00540978023138a1b7ca0d86ed0022272c33890808023009401180150082000c4e2941b0396262c09789b300be01cc4d384990ace1bb438286df0e4600441a4916280e712b421482b480bf00940018023002a04bc4c581cb00be2714020941b0dda1c142e589b30dbe55f41de887f04f607e40398077134e12645c1872f25a101de16a85910fbe0a2403b82d680e7000c070405f938a506c37687050dbe273c33790808083000c09786df01fd005600185e90082005402f838102c20d8c0a7810d00b202bc072405f8006017c0a480250006008c00a805f01c62714a0d86ed0dfe01044d986df10fe422403989cb014a2ea40b389a680e746ec01286df0bca178c061851f094a3954276808102b60db49d5405f8006506c00a8025004627144d980b31336017cabe836106c616d202fc56d0dda000c01286df22720d8405486ff0dbe24ec490839101e5005602080151266005401280030046271408386df0e9a506c3b2957d10fe422442a8073139602945d4805f276901ce0018015004a008c4e2941b0dda26cc36f80730187269c391836d0103147c2528bb509da0f1c195813909f901ce28f84a51ce6395427683c728be13f42f2856880bf0dcc4d340158082009401180c3138a041c00a925b0f561acc20d857b1395005601280030046030c020899b138a041c4d986df0bd255f43d589cb04ca21fc40f8015227a269a00ac003094e0054040805f057e01cc0b1867a802b0e6c25380150c79030e0128023138a041c001941b004a26cc3a686df0185041e01280031366155cabe8765016501a633886ed03960dd47e99303114e0a4403487c906d2169458240b3804a000c4d9854d134e129c2ac92170aae55f40d38115020e02cc00a815d032e031c0c78c7b08b9041e00180251366155cabe854d134e069c2538559242e506c92d881900c6106c0c689cb01f61512020c0250006008c4e289b30dbe273c5778041020e038c3b2957d090a0474a0d8bb5070205841e383d9065608ec09c802a820f0104012800300462bbc4e789b30236041c3b2957d090a000c36f81cb0e0a41347318669072e439c2b08718820f1b7c3a681072835046e012800302ca26ca020c0250006008c57789cf0dbe0104071811b28360e041b0832b28b60d749c8871b03822304175411b8dfe041e43f885f211221b405a89c481c726cc2ac80a986c6485a020c0250006008c57789cf097226cc05481cb12761b7c382887f0f8e4b544cd88b9138a172c0d286f301c6121402040ff93661d34a0d80c390fe42240e5825f133502a601280031366155c2ac854d2afa485c4d383d1034e129c08d8115015200540ae802b0856152452f8456815326cc2ab957d0a9a269c2538559242e) (q (ReplayFast.packedGroup 6 0x70c43f881f10aa00542ee8b6f28be106c3c281c4804701a41b2801100d2008c1888025001a0be401881d71f1600bc7e6403b804a1b7c034800b06be1d3400f87090fba003417c832d065207741b68dc31bae2bd4a3f8a98805f375c0ff89208047003417c8025006217a40eb806900161b7c18a835f06261d340fc81590046180c6f2801f0092431c7458709095a1ed40b78f8b1d6e3d4c6eb8611124205d401d402385f200c4011401180d20d9c0348365001a0be40128031002201e42f4806903ae01d404993a7001a17a40088adf00d2009403c803105f2075c03a809304820414005835f01221d3484f8133071622ac882919110e2007c292808b0386379c7278fcb1cba36c41de802e80eb17a4005835f06260564a26806f241e013403a852501163ad47c3817b1cb901d62f48173024e135c03a81c50b3e06e40a58f50802301a41b3806906ca0042011c08315fd0046012800d00620be4011800d0bd2056401280690016075ca26920f009a01441af909f002244cc4d988eb039a3902008c06906be075c00580250dbe0cac2519225011e004404e408f803e1494045808f1fee3d3c1a59016813b06e47c440979592172c4e24023801a0be4012803100d2008c1898093115609044388525011640da048c06906260cac90e8329048222ac438852515d9008e034831306be003417c80250062002c2f48081012e04cc8828023023e0272011c2f90bd200c4876951f129a1d3436f801f10fe023c844809106da400c122800503e628345a38b430f2a008a04ec1d722523e2c6f482671bad025e006802505f200c4041901a8123098456e8af904be2b42047cc4903c230e40768c648107075c07e408195be3f3203cc1b713d101de1ba85670256052c1384075a12a05c2039cadd0ab227a201dc86d0f420b946f186b1057200ec18f8749013a09d2034c00d1a31019e23e896680c70e244758709059e1ed44bc82b901062062030c6ed0dde2b2a02fc36700b60864189405b84660914049404f9f8e09b46e7403f84b6090c6e440298dfe4e2a011d0e10dbe217c4538fd31ad250b440440159396274c4b389cf0d222482008d45b00f2019a006c011002a043c00a8025000600344c580110dbe506c01189cb00522714aa489a70a9e148401f4041a296023a01fc6710dda0c8c3a94029802200542908833080251dc1ff402380220094006898b002a008c29086b30d721a1c3ef858b02760a5c2e240238006506c0128023139600a44e280770a9e15744d39217095a36540344029847e148441993a508021b64194852f0a09008e0128003139e1bfc36f8103138a2bbc011957d1c9a269c2a780f480471b7c2ad8112802b004400a87f1004a000c0118015133600344c5801100524e3c412803f1242262c4cd89c52836272c33886f300821b7c40487cd0ea60a4420d856103964b5c2e192f70a8d01062ad855d2afa485c359813d174a11e42c080f108b206242e140298006506c0128015133600344c586df008200a44d34041804a0044001800d131600540118041009e506c37f899b092e1b7c35986b90d0e1f7c43d875b06c6204c28783eb0985013e00181cb28361bfc4cd89c50de61b7c359866921010106001855b0aba55f490b842f08b2024432e86b280470054008802309261e5a011c023002900fe4d3800328361b7c014c6b30cd20072011c23f06521acc3458023251e22c2011d125287100560128003001a262c00889cf002a27145778023139600a401f89a70a9e19ac38086df014e1f3408983b70836114cabe403f82ba0164012800313962bbc4c5899b092e11bc247937303da143c0e987bd0ef208e4055957d07aa025c22b4029804a27144e789cb0cd62bbc4c58029007e12441b08920807f000c2ae80a88053009400189c5139619aca0d81cb007e08ac014403f85da212c454940e80470094001899b002a27142e58aef001a262c24b8011004600fc4d3854f0e061bcc24b805b127500fe05180bf004a000c4c58583091e138c3ed921707d614b42ae808080470094001801515de27144e7899b001a262c00886df28361bfc337801d134e008c0d28113076e435cabe40238006156c2ae957d242e04f409a815d025900560128003133600344c580110bd2057401193d1007e124c45a824f074613bc0638f33058a03a4177937329ae269c21e854f08ae005201fc0250006272c380823f139e266c4c586df28361bbc336832900520db41bf8ff10aba3f9490b401d8dde0072014c0250006072c4cd941b0dde272c380898b0dbe0ca41b69303052224847f8855d0211008e2ee823f108900762b9854f0ea5003600882b10022003432083b700061f2ca0d8025139e00744e28aef0dda19bc0d6883d2112212497c833906da0fba00ec03f001b0044006801d09260e041b0871b0656516c17588c106b9007600882b100220034001801d004a266c01489cb00e6008a014c0250006273c4e2941b0dde1bfc00880630052013c2b989a6803b08fc592832d097a0dfc030400d8022009400e800d0082017cab782b70a4619e202fc0250022007400680410006266c4e285cb0396273c5778187134e017c4e5866b00ea11b4abe4075800615ac14e83b7027e485a02fc0250006266c008801d001a01040c389a7139e27140e580a300be02fc24e8003242e) (ReplayFast.packedGroup 6 0x412c42d86bb028e22a400994610e1d008649d8019004a008400c86e3139e24844e28029004615642ab812f242e0fb4abe402982ba3c842eb83b707b60f5c032808b13162e0c4d340239396016433585cf13b2072a010c01900462c145db8bbb1716008417488a711521ec442b87350052211c5d7402f808650c406b40298cde1abc2428b6d07a64d2479081f9126e0ae4350918880471b8c00c899b139e506c01189c5004b08fc2ea88448047031404c957d0ab204bc1e9921702322e5a010c28f25a619a45d38bae8037013458d4019800a26f200ac3811005004e2ab854d0026288464383dd023246ea008c0b903920bdca95400d944617fa002c06906ce01a41b28019002a0044034800d004a17a44d8800503f2006c010804d00aa00da010d5b7010a00bc196401b801a01a4012892100160d7c3a686df0bba517c36d89c3121200bc196909f28ca19844e786690c764b92002c025001a01a40088015003226c44908313003600140258053121211744e581ff0046262a002c01500d2004400c89b106be006c1518004803700340348011002a00644d883130466009449093c906be002c2ee8a390db61ccc504804b121200bc0ff898b06561174a2c8979077a013a00cc06906ce01a41b28025003600342f48921004224244e581ff131600640ac944d00de483c0268028806f262c4e5802988ba008e2f58978803300940068069001624244c5892103fe272c1af82a30626041400280190096014c01485390db6125422e872b004500a64c589cb138616bc22e8023808225e2002c069062600341af80251242002ca2380f7065604cca2c9129220a24246d5827300090086008800d0036005403485e906be0a8c010831102b25134037808880430c4c06488ab10e1006e034836700d20d942f48025001a01a400880150bba2114120801b0db6002c36f892106be24f43a6909f139e00c417c86610cca19a431080370046056425b80210e56217c43681950d59008e005874d0db6125418981050886282485b873300960aec1d780050e560de40e1401b8bba1b6c3b784ab023e201c044401580d20d9c0068069002200a42f4801500360d9401188a1022200bc880832c805f1b64a138576804717a4012800d00d20a341af89210626511c11980530096066422e803b15e22b1455b89dd061d006e0348365004a0034034801100521474896800b06be0c4404f91bb059a07cc19494591b86242200ac069002200a401e85e9001a002c1b2801506be00bc01d802300360914196832902764494a2c87d30d69008eadb802280770094006892103fe01a400583130466091401d8329008a516401f403da25a045c25284f309c10056012800d00d217a4005802f124200c417c81ff002a0202017c00d004a2422014c00d004a00bc0348365001a01a42f4802900bd00ee012800d124207fc034800b288e03dc197912528b244a401f4029802200a4006802500d2002c1af8311007a248448481ff1baa09b47e690df28b23ddc1c98fd080530044034800b001a0d7c189910100470ca400fd14f21da170a00ac2f9002a006c0f580711f062cb48944015844a011c1228f82802301a41b2806906ce0044014802303f20094006892100d2002c36f802f002a007c1af893d0e9a1c243da805d12110056012801503f200344908069001617a4519812706be438436f8a7510fe1f1c01d826f00c500ee57c89e9155e2bc446d8ad4805f242431889c4802b01a41b3800d004a01a4005835f0029008e012800d124200a4008806900161b7c1af831306ce1d3400a802f213e008c49e8509003e1c243da803b0092017613789670566272a024c1d71bae2abc57882911ee100ee134890880470034034800b002200a4012835f06ce0054017831300460172017c35f0652516435c4023801a00a4012806900161d3436f8117094a047c8dd8765176a13842e48b71076e00bc134827a802b1d3436f8023002a09bc1348921127a0e240339098805301a41b3802900d2002c00680250dbe00ec0fc806100e6007c1af831d0e9a21fc56480490f8e1b4c25689d311d6259c46c89a680e707e42f48a33024e29d498489ca80c307e401280690016018400f835f0e9a025a030c1f9004a01a4005800d0bd2049c2048a75159217248dd403b804a004401480690016003436f835f06261d34082803b0a12007c484892103fe2b2498485c928be02f403e403b80d20c4c012800b06be1d34006803b003e018449081ff012d018600f874d0dbe2b7457c89e9158a2bac557802f00ee044c56a82bb156d00ee012806900160d7c3a683130052003436f8117094a047c8dd84e10b9200bc49081ff07122b22017caf900e62bac557942f15e100a6034836700d2002c0068025004624841c4802903fe3a2c45389d31366266c12f896680530d7c03440239bae1b7c56e8af900e608240148ad0802b1b7c00a892113a626cc1c488eb12ce07341ba82e3084500566eb8add15f201cc030820915a220ec557401180d20d9c0348365001a17a40118adf002210040348025005e00540ac8051241e205a00ac025001a01a40058011004600bc08285e915be100436f835f0e9a142400f81c3007621fc42a81690246014c02284150a1e0de424a807b002900be2f48adf00f2002c36f835f062637940b9874d003e))) (q (q (ReplayFast.packedGroup 5 0x506c37f802d0dba004c935866f002255f41d2825d0ab64b92008c001283600b400891ab11064224445873501690086000941b0dca1bfc0029545005a004c00e80212afa008c15882a904b9008e000941b005a004c0029545003a46ac441908911161cd468c926b004a02d44f0402180020014aa2802100464d2ca7591928043000400295450026007468c926b004a0f4c79089e1077e122a00ecd19074a033a008c001000a551468c80130a1e004400e80ce80330cf448640019a320064000833f0002004c0878001002600641d283fd25f6262c4e589c528360074abe89890ab602944d3401d8a420e82000c019002600743f8884700320074009802125f6053435c928f0d66266c4c58027092e1ff400080232afa00bc2e187730eea55fa017d41b03a21e9c3e9940d139611544d34023a6920f4c98c4001802a000200ec019108e24ec0098019133600844c589c50de624844e792fb003a00a4abe855b00020d8c0e587050046028c0e9860706150006abe8921242e04941f580008053464c1e9801501ce363c09e8f2124a24dcc86085c2803b00644cd89c50de624844e7802113164beca0d86ff0cde00744d380292afa156c3848ff10f060dd41c981cb0fd602a2014d193002a106c217814d139603eca06402180320e940094015a6960052000c087000244fc13191ef051100568c983d31165004e68c80132a6600bc00a8933006d00560178013005a00dc010803b00520ff400a80d10dba49ac4f0848b0dce217c335818b10da054406d403b806e00f40104037802600840148013004200dc2ac855504ba0f5c01f85f8806f004c01080ad005a00dc01d8095005a14946d087b2807702b41eb81411e421f843d9402f802600b4010802f067e0ff40a6813906560cb41b6822b2836278424582ed0ce252fa017d41b004200dc01d8559005e17e402b803f8232485a01dc6ff0026008401b884708e600b401d847307ae364c0a094f102321d5c41b403d80261554aad825c807702543d94037867a004a017c3d307ae1fa2014d3d12696175401780088043004c0029544802726cc00980211266008400c833f07fa053409c832b06da00a4aad92fa8053506c4e289cb00523fea010c93b0026008400c928f029a415c0a9402180321b8c4cd941b0dfe1bbc2b68021233e3c844e289cb0ce20c043a9819d083604bc92d957c8043266c37183d70116262c097830a802724ec01086e300320ff419f8013002a273c49089c51396072c33585cf05221aec014d55b025d004e010801907fa1b8ca0d89cf124227144e580130396038c7fd836d0215004e2e786ed0cde1b8c18182070522) (ReplayFast.packedGroup 4 0x211400386db044208443b7836706ca0c1c292808b03ae4d2c8cf91ef0efa04045398e8d017500360008367001e0004188800f00020014006800300b5003600183d70019003e0078001000a0c4c110821100261fe4046831306be002c1b28003002a01b400883d30035004637f80390022028403f8790802b07e4490874d0062273c484898b0dc200544bc8017059e00d200dc45d0036171a009c001000a143c009401792421d3401889cf0e5625e44c586e110be0b3c43688a7152202d4543401386ca0d7c189800b000603bc0f280270bae026c2fb946728b600548f794c90876229417c8697002200c417d8979205e407c2238e60802300b406684770abe032a007c001000a002c0078525062608841af800303ca17dc20c9129000e01aa007c00f062500160008003000a00cc4de400180023462004c6d90bb22d3401540018012005c00040098002004c0088215074a0d1499a934700120edc4cd898b092e0da4abe898b0ab6272c38092fb07d64cca00cc3950db5004e00083690002004c008821500124cd49a383b707ae28f44e5808b13160fac4d6401380020d14008c0052b2d00060098011021e00040098011000a551468c801d074a0094014825d015a55f42ad833d0181004600980211122000468c80052a8a008419f89e10032)) (q (ReplayFast.packedGroup 2 0x400285d50f3e17ea004c001000a001c001800900162da2004c00d0006014410880090f3d003600185a70625001e0078001000a00342ea80930bf6001c2ea82410286019476a94130cfe0ea40588412801f00040058001000a0c4c108835f001a1754007919f0efa007c00c400f80020c4c00680050baa) (ReplayFast.packedGroup 0 0xa000c0008470800b31f4000c009000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43692 : (runProg 6 (evenMask 217) (s43692,get4 s43692 0) p43692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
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
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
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
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [23, 43] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h32 h54 h64 h69 h76 h87 h89 h94 h96 h100 h104 h116 h123
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u124 := (R (R (R (R (R Z3119 u92 92) u116 116) u122 122) u123 123) u128 128)
  have good : Claims4 f s43692 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3675,Z7661,(R u1 Z4 1)⟩,⟨Z882,Z4941,Z882,Z882⟩,⟨(R u100 Z1799 100),Z5495,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6873,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3854,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5046,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z2032,Z5727,Z2032,Z2032⟩,⟨Z2851,Z7047,Z2851,Z2851⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4762 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1239 57),Z5203,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2230,Z5803,Z2230,Z2230⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7221,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4861 u12 12) u76 76),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1592,Z5383,Z1592,Z1592⟩,⟨Z2429,Z6313,Z2429,Z2429⟩,⟨Z3456,Z7430,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3735,Z7712,(R u65 Z26 65)⟩,⟨Z910,Z4962,Z910,Z910⟩,⟨Z1894,Z5541,Z1894,Z1894⟩,⟨Z2658,Z6897,Z2658,Z2658⟩⟩,⟨⟨(R Z297 u69 69),Z3879,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5083,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u57 Z2099 57),(R Z5745 u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2878,Z7078,Z2878,Z2878⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4782 u12 12) u76 76) u124 124),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1352,Z5271,Z1352,Z1352⟩,⟨(R u100 Z2273 100),Z5822,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R (R Z3263 u123 123) u125 125),Z7280,(R (R Z3263 u123 123) u125 125),(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4877 u12 12) u76 76),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),Z5402,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2449,(R Z6695 u116 116),Z2449,Z2449⟩,⟨Z3509,(R Z7469 u104 104),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3778,Z7778,(R u1 Z45 1)⟩,⟨Z958,Z5007,Z958,Z958⟩,⟨Z1925,(R Z5564 u124 124),Z1925,Z1925⟩,⟨(R Z2687 u36 36),Z6935,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u71 Z327 71),Z4567,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u94 Z1110 94),Z5153,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2157,(R Z5766 u124 124),Z2157,Z2157⟩,⟨(R u57 Z2937 57),(R Z7143 u116 116),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R Z543 u76 76),(R (R Z4802 u12 12) u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u32 (R u28 Z1412 28) 32),Z5306,(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2339,(R Z5848 u124 124),Z2339,Z2339⟩,⟨Z3357,(R Z7305 u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4894 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1734 u36 36),Z5423,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6780,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3569,Z7506,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3821,(R Z7828 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u28 Z981 28),Z5029,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1981 7),Z5583,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6991,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4744 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z5180,Z1182,Z1182⟩,⟨Z2196,Z5782,Z2196,Z2196⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7173,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z637,(R (R Z4821 u12 12) u76 76),Z637,Z637⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5363,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2401,Z5867,Z2401,Z2401⟩,⟨Z3415,Z7384,Z3415,Z3415⟩⟩,⟨⟨(R u1 Z814 1),Z4915,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1757,Z5468,Z1757,Z1757⟩,⟨(R u121 Z2548 121),Z6823,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3627,(R Z7586 u116 116),Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3691,Z7674,(R u1 Z12 1)⟩,⟨Z888,Z4946,Z888,Z888⟩,⟨(R u100 Z1848 100),Z5500,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2620,Z6884,Z2620,Z2620⟩⟩,⟨⟨Z268,Z3861,Z268,Z268⟩,⟨(R (R Z1022 u92 92) u116 116),Z5050,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R Z2051 u36 36),Z5731,(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z2856,Z7055,Z2856,Z2856⟩⟩,⟨⟨Z458,(R (R (R Z4766 u12 12) u76 76) u124 124),Z458,Z458⟩,⟨(R u28 Z1290 28),Z5217,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R Z2239 u123 123),Z5808,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R Z7243 u104 104),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u54 54) 62) u64 64)⟩⟩,⟨⟨Z680,(R (R Z4865 u12 12) u76 76),Z680,Z680⟩,⟨(R (R Z1601 u87 87) u96 96),Z5387,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2433,Z6425,Z2433,Z2433⟩,⟨Z3471,Z7441,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3750,Z7719,(R u65 Z33 65)⟩,⟨Z915,Z4969,Z915,Z915⟩,⟨Z1900,Z5546,Z1900,Z1900⟩,⟨(R (R Z2664 u116 116) u123 123),Z6906,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z306 7),Z3884,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1076,Z5109,Z1076,Z1076⟩,⟨(R u121 Z2117 121),(R Z5752 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2897,Z7101,Z2897,Z2897⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4788 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z5275 u124 124),(R (R (R Z1389 u89 89) u92 92) u123 123),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩,⟨Z2299,(R Z5830 u124 124),Z2299,Z2299⟩,⟨Z3320,Z7287,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4882 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),Z5407,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2453,Z6716,Z2453,Z2453⟩,⟨Z3522,(R Z7477 u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3784,Z7783,(R u65 Z65 65)⟩,⟨(R Z969 u87 87),Z5011,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1935,(R Z5570 u124 124),Z1935,Z1935⟩,⟨(R Z2692 u36 36),Z6942,(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨Z334,Z4673,Z334,Z334⟩,⟨(R u94 Z1119 94),Z5158,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2164,Z5770,Z2164,Z2164⟩,⟨(R u57 Z2941 57),Z7154,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z602,(R (R Z4806 u12 12) u76 76),Z602,Z602⟩,⟨Z1459,Z5316,Z1459,Z1459⟩,⟨(R (R Z2346 u110 110) u125 125),Z5854,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3375,Z7337,Z3375,Z3375⟩⟩,⟨⟨(R u32 Z768 32),(R (R Z4898 u12 12) u76 76),(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u100 Z1741 100),Z5427,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2507,Z6793,Z2507,Z2507⟩,⟨Z3591,Z7516,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z141,Z3825,Z7837,Z141⟩,⟨(R u28 Z985 28),(R Z5034 u124 124),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u7 Z1990 7),Z5710,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2825,Z7016,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4748 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u32 Z1197 32),Z5184,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2207,(R Z5786 u124 124),Z2207,Z2207⟩,⟨(R u57 Z3021 57),Z7184,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z4825 u12 12) u76 76),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z5369,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2405,(R Z5871 u124 124),Z2405,Z2405⟩,⟨Z3424,(R Z7388 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u1 Z827 1),(R Z4919 u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1777,Z5473,Z1777,Z1777⟩,⟨Z2560,(R Z6837 u116 116),Z2560,Z2560⟩,⟨Z3642,(R Z7618 u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3708,(R (R Z7680 u104 104) u116 116),(R u1 Z16 1)⟩,⟨Z899,Z4951,Z899,Z899⟩,⟨(R (R u100 Z1866 100) u104 104),Z5505,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2629,Z6888,Z2629,Z2629⟩⟩,⟨⟨Z288,Z3866,Z288,Z288⟩,⟨Z1032,(R Z5056 u124 124),Z1032,Z1032⟩,⟨(R Z2055 u36 36),Z5735,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2863,(R Z7063 u104 104),Z2863,Z2863⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4770 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u94 Z1331 94),Z5229,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2243,(R Z5812 u124 124),Z2243,Z2243⟩,⟨(R Z3233 u64 64),Z7247,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z689,(R (R Z4869 u12 12) u76 76),Z689,Z689⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5392,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2438,Z6477,Z2438,Z2438⟩,⟨Z3491,Z7457,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3757,(R Z7723 u104 104),(R u1 Z37 1)⟩,⟨Z938,Z4974,Z938,Z938⟩,⟨Z1911,Z5550,Z1911,Z1911⟩,⟨Z2670,Z6919,Z2670,Z2670⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z3990 u12 12) u76 76),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1088,Z5138,Z1088,Z1088⟩,⟨(R u121 Z2125 121),Z5756,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7122,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4792 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1393 u89 89) u123 123),Z5282,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z2316,(R Z5835 u124 124),Z2316,Z2316⟩,⟨Z3326,Z7295,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4886 u12 12) u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1701 65),Z5411,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2463,Z6725,Z2463,Z2463⟩,⟨Z3528,(R Z7482 u104 104),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R (R Z7789 u104 104) u116 116),(R u65 Z69 65)⟩,⟨Z973,Z5016,Z973,Z973⟩,⟨(R Z1950 u54 54),(R Z5575 u124 124),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R Z2740 u54 54),(R Z6957 u116 116),(R Z2740 u54 54),(R Z2740 u54 54)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4734 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),(R Z5163 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5774,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u57 Z2945 57),Z7160,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z620,(R (R Z4810 u12 12) u76 76),Z620,Z620⟩,⟨(R Z1470 u30 30),Z5321,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2356 62),Z5859,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3382,Z7350,Z3382,Z3382⟩⟩,⟨⟨Z788,(R (R Z4902 u12 12) u76 76),Z788,Z788⟩,⟨(R u100 Z1749 100),Z5457,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2521 57),Z6800,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3609,(R Z7537 u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3829,(R (R Z7844 u104 104) u116 116),(R (R Z165 u12 12) u36 36)⟩,⟨Z989,Z5038,Z989,Z989⟩,⟨(R u7 Z1996 7),Z5714,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2836,(R Z7025 u116 116),Z2836,Z2836⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4752 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1221,(R Z5188 u124 124),Z1221,Z1221⟩,⟨Z2216,Z5793,Z2216,Z2216⟩,⟨(R u57 Z3031 57),Z7195,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z4852 u12 12) u76 76),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R u32 Z1555 32),Z5374,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2411,Z6029,Z2411,Z2411⟩,⟨Z3430,Z7399,Z3430,Z3430⟩⟩,⟨⟨(R u65 Z849 65),Z4926,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1788 u36 36),(R Z5479 u124 124),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2582 u54 54),(R Z6854 u116 116),(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3649,Z7622,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3722,Z7702,(R u65 Z21 65)⟩,⟨Z905,Z4958,Z905,Z905⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z5536,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2637,Z6893,Z2637,Z2637⟩⟩,⟨⟨Z292,Z3875,Z292,Z292⟩,⟨Z1048,(R Z5071 u124 124),Z1048,Z1048⟩,⟨(R u57 Z2089 57),Z5740,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2874 u87 87),Z7073,(R Z2874 u87 87),(R Z2874 u87 87)⟩⟩,⟨⟨Z483,(R (R Z4777 u12 12) u76 76),Z483,Z483⟩,⟨(R u28 Z1346 28),Z5260,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2264 u12 12) u36 36),Z5817,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z7263 u116 116),(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4873 u12 12) u76 76),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5397,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2443,(R Z6527 u116 116),Z2443,Z2443⟩,⟨Z3501,(R Z7463 u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,Z7729,(R u1 Z41 1)⟩,⟨Z943,Z5002,Z943,Z943⟩,⟨(R Z1921 u69 69),(R Z5557 u124 124),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2677,Z6926,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4041 u12 12) u76 76) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5148,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2136,Z5761,Z2136,Z2136⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z7127,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨Z535,(R (R Z4796 u12 12) u76 76),Z535,Z535⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5301 u124 124),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2321,Z5843,Z2321,Z2321⟩,⟨Z3351,Z7301,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4890 u12 12) u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1717,Z5416,Z1717,Z1717⟩,⟨(R Z2478 u64 64),Z6760,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3546,Z7490,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3805,Z7812,(R u7 (R u1 Z89 1) 7)⟩,⟨Z977,Z5020,Z977,Z977⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R Z5579 u124 124),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨Z2758,(R Z6980 u116 116),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4740 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),Z5173,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5778,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R u121 Z2961 121),Z7167,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z625,(R (R Z4817 u12 12) u76 76),Z625,Z625⟩,⟨(R u94 Z1476 94),Z5333,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u62 Z2364 62),Z5863,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3388,Z7367,Z3388,Z3388⟩⟩,⟨⟨(R Z808 u96 96),Z4911,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1753 100),Z5464,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2541 121),Z6812,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3615,Z7556,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3837,(R Z7851 u116 116),(R Z188 u76 76)⟩,⟨Z999,Z5042,Z999,Z999⟩,⟨(R u71 Z2019 71),Z5720,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2847,(R Z7030 u104 104),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4758 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1230 u87 87) u96 96),(R Z5192 u124 124),(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,⟨Z2222,Z5799,Z2222,Z2222⟩,⟨(R u28 Z3081 28),Z7199,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z657,(R (R (R Z4857 u12 12) u76 76) u124 124),Z657,Z657⟩,⟨(R u32 Z1563 32),Z5378,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2425,Z6067,Z2425,Z2425⟩,⟨Z3446,Z7412,Z3446,Z3446⟩⟩,⟨⟨Z864,Z4933,Z864,Z864⟩,⟨(R u100 Z1793 100),Z5488,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R Z6869 u104 104),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3665,(R Z7641 u116 116),Z3665,Z3665⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,Z7667,(R u1 Z5 1)⟩,⟨Z883,Z4942,Z883,Z883⟩,⟨Z1805,Z5496,Z1805,Z1805⟩,⟨Z2613,(R Z6874 u104 104),Z2613,Z2613⟩⟩,⟨⟨Z247,Z3858,Z247,Z247⟩,⟨(R Z1019 u116 116),Z5047,(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨Z2038,Z5728,Z2038,Z2038⟩,⟨Z2852,(R Z7048 u104 104),Z2852,Z2852⟩⟩,⟨⟨(R Z436 u89 89),(R (R Z4763 u12 12) u76 76),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u57 Z1242 57),Z5204,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2233,Z5804,Z2233,Z2233⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7232,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4862 u12 12) u76 76),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1595,Z5384,Z1595,Z1595⟩,⟨Z2430,Z6335,Z2430,Z2430⟩,⟨Z3458,Z7438,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3738,Z7714,(R u65 Z27 65)⟩,⟨Z911,Z4963,Z911,Z911⟩,⟨Z1897,Z5542,Z1897,Z1897⟩,⟨(R (R Z2660 u116 116) u123 123),Z6898,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R Z298 u69 69),Z3880,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1073 u69 69) u87 87),Z5085,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R u57 Z2100 57),Z5746,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2884,Z7079,Z2884,Z2884⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4783 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1358,Z5272,Z1358,Z1358⟩,⟨(R u100 Z2279 100),Z5824,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3317,(R Z7281 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4878 u12 12) u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1680,Z5403,Z1680,Z1680⟩,⟨Z2450,Z6705,Z2450,Z2450⟩,⟨Z3517,(R Z7472 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3780,Z7779,(R u65 Z62 65)⟩,⟨(R Z964 u87 87),Z5008,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1928,Z5565,Z1928,Z1928⟩,⟨(R Z2689 u36 36),Z6937,(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u71 Z329 71),Z4575,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u94 Z1113 94),Z5154,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2159,Z5767,Z2159,Z2159⟩,⟨(R u57 Z2938 57),Z7148,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z544 u76 76),(R (R Z4803 u12 12) u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R Z5308 u124 124),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5850 u124 124),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3359,Z7314,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4895 u12 12) u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1735 u36 36),Z5424,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6782,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,⟨Z3570,Z7508,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3822,(R Z7830 u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,Z5030,Z982,Z982⟩,⟨(R u7 Z1984 7),(R Z5584 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7003,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4745 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u32 Z1193 32),(R Z5181 u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2198,Z5783,Z2198,Z2198⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7177,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z638,(R (R Z4822 u12 12) u76 76),Z638,Z638⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5366,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2402,(R Z5868 u124 124),Z2402,Z2402⟩,⟨Z3418,Z7385,Z3418,Z3418⟩⟩,⟨⟨(R u1 Z817 1),Z4916,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1758,Z5469,Z1758,Z1758⟩,⟨(R u121 Z2550 121),Z6830,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3632,Z7599,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3694,Z7675,(R u1 Z13 1)⟩,⟨Z891,Z4947,Z891,Z891⟩,⟨(R u100 Z1853 100),(R Z5501 u124 124),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2621,Z6885,Z2621,Z2621⟩⟩,⟨⟨Z269,Z3862,Z269,Z269⟩,⟨Z1023,(R Z5052 u124 124),Z1023,Z1023⟩,⟨(R Z2052 u36 36),Z5732,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2857,Z7059,Z2857,Z2857⟩⟩,⟨⟨Z459,(R (R Z4767 u12 12) u76 76),Z459,Z459⟩,⟨(R u28 Z1291 28),Z5218,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2240 u123 123),(R Z5809 u124 124),(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3211,Z7244,Z3211,Z3211⟩⟩,⟨⟨(R u94 Z681 94),(R (R (R Z4866 u12 12) u76 76) u124 124),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5388 u124 124),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2434,Z6427,Z2434,Z2434⟩,⟨Z3472,(R Z7442 u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3754,Z7720,(R (R u65 Z34 65) u69 69)⟩,⟨Z917,Z4971,Z917,Z917⟩,⟨Z1902,Z5547,Z1902,Z1902⟩,⟨(R Z2665 u123 123),Z6911,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z308 7),Z3885,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1077,Z5110,Z1077,Z1077⟩,⟨(R u121 Z2119 121),Z5753,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7103,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z493,(R (R Z4789 u12 12) u76 76),Z493,Z493⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),Z5276,(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩,⟨Z2304,Z5831,Z2304,Z2304⟩,⟨Z3321,Z7289,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4883 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),Z5408,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z6717,Z2454,Z2454⟩,⟨Z3524,Z7478,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3789,Z7784,(R u65 Z66 65)⟩,⟨Z970,Z5013,Z970,Z970⟩,⟨Z1937,Z5572,Z1937,Z1937⟩,⟨Z2719,(R Z6944 u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z335 7),(R Z4686 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1125 u118 118),Z5160,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2166,Z5771,Z2166,Z2166⟩,⟨(R u57 Z2942 57),(R Z7156 u116 116),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z609,(R (R Z4807 u12 12) u76 76),Z609,Z609⟩,⟨Z1461,Z5317,Z1461,Z1461⟩,⟨(R Z2347 u125 125),(R Z5855 u124 124),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3376,Z7342,Z3376,Z3376⟩⟩,⟨⟨(R u32 Z772 32),(R (R (R Z4899 u12 12) u76 76) u124 124),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨Z1743,(R Z5429 u124 124),Z1743,Z1743⟩,⟨(R u57 Z2509 57),Z6794,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3594,Z7518,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3826,(R Z7838 u116 116),(R Z162 u12 12)⟩,⟨Z986,Z5035,Z986,Z986⟩,⟨(R u7 Z1992 7),Z5711,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2826,(R Z7020 u116 116),Z2826,Z2826⟩⟩,⟨⟨(R Z386 u104 104),(R (R (R Z4749 u12 12) u76 76) u124 124),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u32 Z1200 32),(R Z5185 u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2210,Z5787,Z2210,Z2210⟩,⟨(R u57 Z3022 57),(R Z7186 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z4849 u12 12) u76 76),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R u94 Z1547 94) u96 96),Z5370,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2406,(R Z5872 u124 124),Z2406,Z2406⟩,⟨Z3425,(R (R Z7390 u104 104) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z840 65),Z4921,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1779,Z5474,Z1779,Z1779⟩,⟨Z2570,Z6838,Z2570,Z2570⟩,⟨Z3644,Z7619,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3710,(R Z7683 u116 116),(R u1 Z17 1)⟩,⟨Z902,Z4952,Z902,Z902⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),(R Z5508 u124 124),(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨Z2632,Z6889,Z2632,Z2632⟩⟩,⟨⟨Z289,Z3868,Z289,Z289⟩,⟨Z1044,Z5063,Z1044,Z1044⟩,⟨(R Z2056 u36 36),(R Z5736 u124 124),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2865,Z7064,Z2865,Z2865⟩⟩,⟨⟨Z472,(R (R Z4774 u12 12) u76 76),Z472,Z472⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z5231,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,⟨Z2245,(R Z5814 u124 124),Z2245,Z2245⟩,⟨(R Z3234 u64 64),Z7259,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u94 Z690 94),(R (R Z4870 u12 12) u76 76),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5393,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2439,Z6509,Z2439,Z2439⟩,⟨Z3495,Z7458,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3758,(R (R Z7725 u104 104) u116 116),(R u1 Z38 1)⟩,⟨Z940,Z4975,Z940,Z940⟩,⟨Z1914,Z5552,Z1914,Z1914⟩,⟨Z2671,Z6921,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4010 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5139,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2126 121),Z5758,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R Z7123 u104 104),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4793 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5283 u124 124),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2318,(R Z5837 u124 124),Z2318,Z2318⟩,⟨Z3328,Z7296,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4887 u12 12) u76 76) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1703 65),(R Z5413 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2472,Z6742,Z2472,Z2472⟩,⟨Z3531,Z7483,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,Z7791,(R u65 Z70 65)⟩,⟨Z974,Z5017,Z974,Z974⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z5576,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R Z2741 u54 54),Z6965,(R Z2741 u54 54),(R Z2741 u54 54)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4735 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),Z5169,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5775,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R u57 Z2946 57),(R Z7163 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z621,(R (R (R Z4811 u12 12) u76 76) u124 124),Z621,Z621⟩,⟨(R Z1471 u30 30),Z5322,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 Z2358 62),(R Z5860 u124 124),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3384,(R Z7351 u116 116),Z3384,Z3384⟩⟩,⟨⟨Z799,(R (R (R Z4903 u12 12) u76 76) u124 124),Z799,Z799⟩,⟨(R u100 Z1750 100),Z5458,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2525 57),Z6802,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3610,(R Z7552 u104 104),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3830,(R Z7845 u104 104),(R (R Z166 u12 12) u36 36)⟩,⟨(R u28 Z990 28),Z5039,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨(R u7 Z1997 7),(R Z5715 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2839,Z7026,Z2839,Z2839⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4753 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,Z5189,Z1224,Z1224⟩,⟨Z2217,(R Z5794 u124 124),Z2217,Z2217⟩,⟨(R u57 Z3032 57),Z7196,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z652,(R (R Z4853 u12 12) u76 76),Z652,Z652⟩,⟨(R u32 Z1556 32),Z5375,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2413,Z6031,Z2413,Z2413⟩,⟨Z3441,Z7405,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z853 65),Z4927,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1789 u36 36),Z5480,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2585 u54 54),Z6855,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3651,(R Z7628 u116 116),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3729,(R Z7703 u116 116),(R u65 Z22 65)⟩,⟨Z906,Z4959,Z906,Z906⟩,⟨Z1871,Z5537,Z1871,Z1871⟩,⟨Z2651,Z6894,Z2651,Z2651⟩⟩,⟨⟨(R Z294 u69 69),Z3876,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1049,Z5073,Z1049,Z1049⟩,⟨(R u57 Z2091 57),(R Z5741 u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2875 u87 87),Z7075,(R Z2875 u87 87),(R Z2875 u87 87)⟩⟩,⟨⟨Z484,(R (R Z4778 u12 12) u76 76),Z484,Z484⟩,⟨(R u28 Z1347 28),Z5268,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2267 u12 12) u36 36),Z5818,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z7274,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨Z705,(R (R (R Z4874 u12 12) u76 76) u124 124),Z705,Z705⟩,⟨Z1659,Z5399,Z1659,Z1659⟩,⟨Z2444,Z6577,Z2444,Z2444⟩,⟨Z3503,Z7464,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R Z7730 u116 116),(R u1 Z42 1)⟩,⟨Z945,Z5004,Z945,Z945⟩,⟨(R Z1922 u69 69),Z5559,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2679,(R Z6927 u104 104),Z2679,Z2679⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4042 u12 12) u76 76) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,Z5149,Z1103,Z1103⟩,⟨Z2141,Z5762,Z2141,Z2141⟩,⟨(R u57 Z2933 57),Z7139,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z538,(R (R (R Z4797 u12 12) u76 76) u124 124),Z538,Z538⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5302,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2332,Z5844,Z2332,Z2332⟩,⟨Z3352,(R Z7302 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4891 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1720,(R Z5417 u124 124),Z1720,Z1720⟩,⟨(R Z2480 u64 64),Z6764,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3547,Z7495,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3806,Z7819,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z978 28),Z5024,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5580,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2761,Z6986,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4741 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),Z5175,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,Z5779,Z2189,Z2189⟩,⟨(R (R (R (R u121 (R Z2964 u89 89) 121) u122 122) u123 123) u125 125),(R Z7168 u116 116),(R (R (R (R u121 (R Z2964 u89 89) 121) u122 122) u123 123) u125 125),(R (R (R (R u121 (R Z2964 u89 89) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z629,(R (R Z4818 u12 12) u76 76),Z629,Z629⟩,⟨Z1487,Z5335,Z1487,Z1487⟩,⟨(R u62 Z2365 62),(R Z5864 u124 124),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3390,(R Z7368 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z4912,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R u100 Z1754 100),Z5465,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2542 121),Z6814,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3617,Z7572,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3839,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1002,Z5043,Z1002,Z1002⟩,⟨(R u71 Z2021 71),Z5722,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2848,Z7031,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4759 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1231 u87 87),Z5198,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2224,(R Z5800 u124 124),Z2224,Z2224⟩,⟨(R u28 Z3091 28),(R Z7200 u116 116),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨Z663,(R (R Z4858 u12 12) u76 76),Z663,Z663⟩,⟨Z1566,Z5379,Z1566,Z1566⟩,⟨Z2426,Z6071,Z2426,Z2426⟩,⟨Z3449,Z7417,Z3449,Z3449⟩⟩,⟨⟨Z871,(R Z4935 u124 124),Z871,Z871⟩,⟨(R u100 Z1794 100),Z5489,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6870,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3670,Z7654,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3689,(R Z7671 u116 116),(R u1 Z6 1)⟩,⟨Z885,Z4944,Z885,Z885⟩,⟨Z1817,(R Z5497 u124 124),Z1817,Z1817⟩,⟨Z2616,Z6878,Z2616,Z2616⟩⟩,⟨⟨Z265,Z3859,Z265,Z265⟩,⟨(R (R Z1020 u92 92) u116 116),Z5048,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z2044,Z5729,Z2044,Z2044⟩,⟨Z2853,Z7049,Z2853,Z2853⟩⟩,⟨⟨Z440,(R (R Z4764 u12 12) u76 76),Z440,Z440⟩,⟨(R u57 Z1248 57),(R Z5206 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2236 u123 123),(R Z5805 u124 124),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7236 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4863 u12 12) u76 76),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1598,Z5385,Z1598,Z1598⟩,⟨Z2431,(R Z6341 u116 116),Z2431,Z2431⟩,⟨Z3469,(R Z7439 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R Z7716 u116 116),(R u65 Z31 65)⟩,⟨Z913,(R Z4964 u124 124),Z913,Z913⟩,⟨Z1898,Z5543,Z1898,Z1898⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z6899 u116 116),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z304 7),Z3881,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1074 u69 69),Z5105,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u121 Z2112 121),(R Z5748 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2885,(R Z7080 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4784 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1359,Z5273,Z1359,Z1359⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z5826 u124 124),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,⟨Z3318,(R Z7283 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4880 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),Z5404,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2451,Z6713,Z2451,Z2451⟩,⟨Z3519,(R Z7474 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3782,(R Z7780 u116 116),(R u65 Z63 65)⟩,⟨(R Z966 u87 87),Z5009,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1929,Z5566,Z1929,Z1929⟩,⟨(R Z2690 u36 36),Z6939,(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4581 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1114,(R Z5155 u124 124),Z1114,Z1114⟩,⟨Z2161,Z5768,Z2161,Z2161⟩,⟨(R u57 Z2939 57),Z7152,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z545,(R (R Z4804 u12 12) u76 76),Z545,Z545⟩,⟨Z1447,(R Z5310 u124 124),Z1447,Z1447⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z5852 u124 124),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3372,Z7326,Z3372,Z3372⟩⟩,⟨⟨Z754,(R (R (R Z4896 u12 12) u76 76) u124 124),Z754,Z754⟩,⟨(R u100 Z1739 100),Z5425,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6787,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3585,(R Z7510 u116 116),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3823,(R Z7833 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z983,Z5032,Z983,Z983⟩,⟨(R u7 Z1986 7),(R Z5586 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7005,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4746 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1195,Z5182,Z1195,Z1195⟩,⟨Z2200,(R Z5784 u124 124),Z2200,Z2200⟩,⟨(R u57 Z3019 57),Z7179,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z641,(R (R Z4823 u12 12) u76 76),Z641,Z641⟩,⟨(R u126 (R u94 Z1544 94) 126),Z5367,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2403,(R Z5869 u124 124),Z2403,Z2403⟩,⟨Z3420,(R Z7386 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z823 1),Z4917,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1763,(R Z5471 u124 124),Z1763,Z1763⟩,⟨(R u121 Z2551 121),Z6833,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3633,Z7606,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3696,(R Z7676 u116 116),(R u1 Z14 1)⟩,⟨Z892,Z4948,Z892,Z892⟩,⟨(R u100 Z1859 100),Z5502,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2622,Z6886,Z2622,Z2622⟩⟩,⟨⟨Z270,Z3863,Z270,Z270⟩,⟨Z1025,Z5053,Z1025,Z1025⟩,⟨(R Z2053 u36 36),Z5733,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2859,Z7061,Z2859,Z2859⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4768 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1302 28),Z5221,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2241 u123 123),Z5810,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3231,Z7245,Z3231,Z3231⟩⟩,⟨⟨Z683,(R (R Z4867 u12 12) u76 76),Z683,Z683⟩,⟨(R (R Z1604 u87 87) u96 96),Z5390,(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2435,Z6469,Z2435,Z2435⟩,⟨Z3488,Z7443,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3755,(R Z7721 u116 116),Z35⟩,⟨Z924,Z4972,Z924,Z924⟩,⟨Z1903,Z5548,Z1903,Z1903⟩,⟨Z2667,Z6913,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z3974 u12 12) u76 76),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1079,Z5111,Z1079,Z1079⟩,⟨(R u121 Z2121 121),Z5754,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z2900 u54 54) u64 64),Z7107,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4790 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),Z5279,(R (R (R Z1391 u89 89) u92 92) u123 123),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩,⟨Z2310,(R Z5833 u124 124),Z2310,Z2310⟩,⟨Z3322,(R Z7290 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4884 u12 12) u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),Z5409,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2459,Z6719,Z2459,Z2459⟩,⟨Z3525,(R Z7479 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3793,(R Z7785 u116 116),(R u65 Z67 65)⟩,⟨Z971,Z5014,Z971,Z971⟩,⟨Z1939,Z5573,Z1939,Z1939⟩,⟨Z2735,Z6953,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z336 7),(R Z4721 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),Z5161,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2171,(R Z5772 u124 124),Z2171,Z2171⟩,⟨(R u57 Z2943 57),(R Z7158 u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z611,(R (R Z4808 u12 12) u76 76),Z611,Z611⟩,⟨Z1464,Z5319,Z1464,Z1464⟩,⟨(R u62 Z2351 62),Z5856,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3378,Z7347,Z3378,Z3378⟩⟩,⟨⟨(R u32 Z774 32),(R (R Z4900 u12 12) u76 76),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1744,Z5430,Z1744,Z1744⟩,⟨(R u57 Z2512 57),Z6795,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3595,(R Z7520 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3827,Z7839,(R (R Z163 u12 12) u36 36)⟩,⟨(R u28 Z987 28),Z5036,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1993 7),Z5712,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2827,(R Z7022 u104 104),Z2827,Z2827⟩⟩,⟨⟨Z387,(R (R Z4750 u12 12) u76 76),Z387,Z387⟩,⟨Z1205,Z5186,Z1205,Z1205⟩,⟨Z2212,(R Z5788 u124 124),Z2212,Z2212⟩,⟨(R u57 Z3029 57),Z7191,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z4850 u12 12) u76 76),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1553,(R Z5371 u124 124),Z1553,Z1553⟩,⟨Z2407,Z6005,Z2407,Z2407⟩,⟨Z3427,Z7392,Z3427,Z3427⟩⟩,⟨⟨(R u65 Z843 65),Z4922,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,Z5476,Z1782,Z1782⟩,⟨Z2576,Z6850,Z2576,Z2576⟩,⟨Z3645,Z7620,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,Z7699,(R u1 Z18 1)⟩,⟨Z903,Z4955,Z903,Z903⟩,⟨(R (R u100 Z1868 100) u116 116),Z5532,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2633,Z6890,Z2633,Z2633⟩⟩,⟨⟨Z290,Z3873,Z290,Z290⟩,⟨Z1046,Z5064,Z1046,Z1046⟩,⟨Z2083,Z5737,Z2083,Z2083⟩,⟨Z2868,Z7069,Z2868,Z2868⟩⟩,⟨⟨Z473,(R (R Z4775 u12 12) u76 76),Z473,Z473⟩,⟨Z1341,(R Z5233 u124 124),Z1341,Z1341⟩,⟨Z2248,Z5815,Z2248,Z2248⟩,⟨(R Z3235 u64 64),Z7261,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u94 Z692 94),(R (R Z4871 u12 12) u76 76),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u32 Z1614 32),Z5394,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2440,Z6511,Z2440,Z2440⟩,⟨Z3498,(R Z7459 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3759,Z7727,(R u1 Z39 1)⟩,⟨Z941,(R Z4977 u124 124),Z941,Z941⟩,⟨(R Z1919 u69 69),Z5553,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2673,Z6923,Z2673,Z2673⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4022 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5141,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),(R Z5759 u124 124),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z2927 u104 104) u116 116) u118 118),Z7124,(R (R (R Z2927 u104 104) u116 116) u118 118),(R (R (R Z2927 u104 104) u116 116) u118 118)⟩⟩,⟨⟨Z519,(R (R Z4794 u12 12) u76 76),Z519,Z519⟩,⟨(R u28 Z1398 28),(R Z5290 u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2319,Z5838,Z2319,Z2319⟩,⟨Z3335,Z7298,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4888 u12 12) u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1704 65),Z5414,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2475 u64 64),Z6744,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3534,(R Z7484 u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3801,(R Z7792 u116 116),(R u65 Z71 65)⟩,⟨(R u28 Z975 28),Z5018,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5577,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R Z2744 u54 54),Z6976,(R Z2744 u54 54),(R Z2744 u54 54)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4736 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),(R Z5170 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2186 u122 122),Z5776,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z2947 57),(R Z7164 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z623,(R (R Z4812 u12 12) u76 76),Z623,Z623⟩,⟨(R Z1472 u30 30),Z5323,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2360 62),Z5861,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3385,Z7364,Z3385,Z3385⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z4905,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨(R u100 Z1751 100),Z5459,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u121 Z2535 121),(R Z6804 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,Z7554,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3833,(R Z7849 u116 116),(R u100 Z183 100)⟩,⟨Z993,(R Z5040 u124 124),Z993,Z993⟩,⟨(R u71 Z2016 71),Z5716,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2842,(R Z7027 u104 104),Z2842,Z2842⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4754 u12 12) u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1227,(R Z5190 u124 124),Z1227,Z1227⟩,⟨Z2219,Z5796,Z2219,Z2219⟩,⟨(R u57 Z3033 57),(R Z7197 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z653,(R (R Z4854 u12 12) u76 76),Z653,Z653⟩,⟨(R u32 Z1557 32),Z5376,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2415,Z6041,Z2415,Z2415⟩,⟨Z3443,Z7407,Z3443,Z3443⟩⟩,⟨⟨(R u65 Z856 65),Z4929,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1790 u36 36),Z5483,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R Z2586 u54 54),Z6857,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3661,Z7637,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3732,Z7706,(R u65 Z23 65)⟩,⟨Z908,Z4960,Z908,Z908⟩,⟨Z1879,Z5538,Z1879,Z1879⟩,⟨Z2652,Z6895,Z2652,Z2652⟩⟩,⟨⟨(R Z295 u69 69),Z3877,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1058,Z5078,Z1058,Z1058⟩,⟨(R u57 Z2095 57),Z5743,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2876 u87 87),Z7076,(R Z2876 u87 87),(R Z2876 u87 87)⟩⟩,⟨⟨Z485,(R (R Z4779 u12 12) u76 76),Z485,Z485⟩,⟨(R u28 Z1349 28),Z5269,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2269,Z5819,Z2269,Z2269⟩,⟨(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z7276 u116 116),(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z3260 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4875 u12 12) u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),Z5400,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2446,Z6579,Z2446,Z2446⟩,⟨Z3505,Z7465,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3775,(R Z7774 u116 116),(R u1 Z43 1)⟩,⟨Z947,Z5005,Z947,Z947⟩,⟨(R Z1923 u69 69),Z5560,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2681,Z6928,Z2681,Z2681⟩⟩,⟨⟨(R u71 Z320 71),Z4215,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u94 Z1107 94),Z5150,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2147,Z5763,Z2147,Z2147⟩,⟨(R u57 Z2935 57),(R Z7140 u104 104),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4798 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5304,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2334,(R Z5845 u124 124),Z2334,Z2334⟩,⟨Z3353,Z7303,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4892 u12 12) u76 76) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1729,Z5420,Z1729,Z1729⟩,⟨Z2487,Z6773,Z2487,Z2487⟩,⟨Z3550,Z7497,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3809,(R Z7821 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u28 Z979 28),Z5025,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z5581,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨Z2764,Z6988,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4742 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),(R Z5176 u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2190,Z5780,Z2190,Z2190⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7169,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z632,(R (R Z4819 u12 12) u76 76),Z632,Z632⟩,⟨(R (R Z1499 u89 89) u125 125),Z5336,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u62 Z2367 62),Z5865,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3412,(R Z7381 u116 116),Z3412,Z3412⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4913,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1755,Z5466,Z1755,Z1755⟩,⟨(R u121 Z2544 121),(R Z6816 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3619,Z7582,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3840,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1008,Z5044,Z1008,Z1008⟩,⟨(R u71 Z2022 71),Z5725,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2849,(R Z7032 u116 116),Z2849,Z2849⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4760 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1232 u87 87) u96 96),Z5201,(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,⟨Z2226,Z5801,Z2226,Z2226⟩,⟨(R Z3092 u64 64),Z7201,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z667,(R (R Z4859 u12 12) u76 76),Z667,Z667⟩,⟨Z1579,(R Z5380 u124 124),Z1579,Z1579⟩,⟨Z2427,(R Z6095 u116 116),Z2427,Z2427⟩,⟨Z3451,(R Z7421 u116 116),Z3451,Z3451⟩⟩,⟨⟨Z873,Z4936,Z873,Z873⟩,⟨(R u100 Z1796 100),(R Z5492 u124 124),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6871,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3671,(R Z7658 u116 116),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3690,(R Z7673 u104 104),(R u1 Z7 1)⟩,⟨Z887,Z4945,Z887,Z887⟩,⟨(R u100 Z1846 100),Z5498,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2619,(R Z6879 u116 116),Z2619,Z2619⟩⟩,⟨⟨Z267,Z3860,Z267,Z267⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5049 u124 124),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2050,(R Z5730 u124 124),Z2050,Z2050⟩,⟨Z2854,(R Z7051 u116 116),Z2854,Z2854⟩⟩,⟨⟨Z447,(R (R Z4765 u12 12) u76 76),Z447,Z447⟩,⟨Z1288,Z5212,Z1288,Z1288⟩,⟨(R Z2238 u123 123),Z5807,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u62 Z3182 62),Z7242,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z679,(R (R Z4864 u12 12) u76 76),Z679,Z679⟩,⟨(R (R Z1600 u87 87) u96 96),Z5386,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2432,(R Z6343 u116 116),Z2432,Z2432⟩,⟨Z3470,Z7440,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,(R Z7718 u104 104),(R u65 Z32 65)⟩,⟨Z914,Z4965,Z914,Z914⟩,⟨Z1899,Z5544,Z1899,Z1899⟩,⟨(R (R Z2663 u116 116) u123 123),Z6900,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u7 Z305 7),Z3882,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5106,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u121 Z2115 121),(R Z5750 u124 124),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2888,Z7089,Z2888,Z2888⟩⟩,⟨⟨Z491,(R (R Z4785 u12 12) u76 76),Z491,Z491⟩,⟨Z1384,Z5274,Z1384,Z1384⟩,⟨Z2295,Z5827,Z2295,Z2295⟩,⟨Z3319,(R (R Z7285 u104 104) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z4881 u12 12) u76 76) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R Z5406 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2452,Z6715,Z2452,Z2452⟩,⟨Z3521,Z7476,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3783,(R Z7782 u104 104),(R u65 Z64 65)⟩,⟨(R Z968 u87 87),(R Z5010 u124 124),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1931,Z5569,Z1931,Z1931⟩,⟨(R Z2691 u36 36),Z6940,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),Z4610,(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R u94 Z1116 94),Z5157,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2162,Z5769,Z2162,Z2162⟩,⟨(R u57 Z2940 57),(R Z7153 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z599,(R (R Z4805 u12 12) u76 76),Z599,Z599⟩,⟨Z1458,(R Z5312 u124 124),Z1458,Z1458⟩,⟨(R (R Z2345 u110 110) u125 125),Z5853,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3373,Z7332,Z3373,Z3373⟩⟩,⟨⟨Z758,(R (R Z4897 u12 12) u76 76),Z758,Z758⟩,⟨(R u100 Z1740 100),Z5426,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z6791 u116 116),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,⟨Z3589,Z7514,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3824,(R (R Z7835 u104 104) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z984 28),Z5033,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1987 7),Z5709,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2771 u125 125),(R Z7007 u116 116),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4747 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u32 Z1196 32),Z5183,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2206,Z5785,Z2206,Z2206⟩,⟨(R u57 Z3020 57),Z7182,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z644,(R (R (R Z4824 u12 12) u76 76) u124 124),Z644,Z644⟩,⟨(R u126 (R u94 Z1545 94) 126),Z5368,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2404,Z5870,Z2404,Z2404⟩,⟨Z3422,Z7387,Z3422,Z3422⟩⟩,⟨⟨(R u1 Z825 1),Z4918,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,Z5472,Z1765,Z1765⟩,⟨Z2556,Z6835,Z2556,Z2556⟩,⟨Z3635,Z7612,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3707,Z7677,(R u1 Z15 1)⟩,⟨Z894,(R Z4950 u124 124),Z894,Z894⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),(R Z5504 u124 124),(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2623,Z6887,Z2623,Z2623⟩⟩,⟨⟨Z286,Z3864,Z286,Z286⟩,⟨Z1027,(R Z5054 u124 124),Z1027,Z1027⟩,⟨Z2054,Z5734,Z2054,Z2054⟩,⟨Z2862,Z7062,Z2862,Z2862⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4769 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1313 u30 30),Z5225,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2242,Z5811,Z2242,Z2242⟩,⟨(R Z3232 u64 64),(R Z7246 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u94 Z686 94),(R (R Z4868 u12 12) u76 76),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R Z1605 u87 87),Z5391,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2437,Z6471,Z2437,Z2437⟩,⟨Z3489,Z7455,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,Z7722,(R u1 Z36 1)⟩,⟨Z935,Z4973,Z935,Z935⟩,⟨Z1905,(R Z5549 u124 124),Z1905,Z1905⟩,⟨Z2668,(R Z6915 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z3986 u12 12) u76 76),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1082,(R Z5113 u124 124),Z1082,Z1082⟩,⟨(R u121 Z2123 121),Z5755,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7112,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4791 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1392 u92 92) u123 123),Z5280,(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨Z2313,Z5834,Z2313,Z2313⟩,⟨Z3325,Z7294,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4885 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),(R Z5410 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2461,Z6720,Z2461,Z2461⟩,⟨Z3527,(R (R Z7481 u104 104) u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3795,(R Z7787 u104 104),(R u65 Z68 65)⟩,⟨(R u28 Z972 28),Z5015,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R Z1949 u54 54),Z5574,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨Z2738,Z6955,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4733 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z5162,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2177,Z5773,Z2177,Z2177⟩,⟨(R u57 Z2944 57),Z7159,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z615,(R (R Z4809 u12 12) u76 76),Z615,Z615⟩,⟨(R Z1469 u30 30),Z5320,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2354 62),(R Z5858 u124 124),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3380,Z7349,Z3380,Z3380⟩⟩,⟨⟨(R Z780 u12 12),(R (R (R Z4901 u12 12) u76 76) u124 124),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1746,Z5454,Z1746,Z1746⟩,⟨(R u57 Z2518 57),Z6798,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3596,Z7533,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3828,(R Z7843 u104 104),(R Z164 u36 36)⟩,⟨(R u28 Z988 28),Z5037,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u7 Z1995 7),Z5713,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2830,Z7024,Z2830,Z2830⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4751 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1220,Z5187,Z1220,Z1220⟩,⟨Z2214,Z5791,Z2214,Z2214⟩,⟨(R u57 Z3030 57),Z7193,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z4851 u12 12) u76 76),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u32 Z1554 32),Z5373,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2408,Z6007,Z2408,Z2408⟩,⟨Z3428,(R Z7393 u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z847 65),Z4923,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1787 u36 36),Z5478,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2581 u54 54),Z6853,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3647,(R Z7621 u116 116),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,Z7701,(R u65 Z19 65)⟩,⟨Z904,Z4956,Z904,Z904⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5534,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2635,Z6892,Z2635,Z2635⟩⟩,⟨⟨Z291,Z3874,Z291,Z291⟩,⟨Z1047,Z5067,Z1047,Z1047⟩,⟨(R u57 Z2086 57),Z5738,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2873 u87 87),Z7071,(R Z2873 u87 87),(R Z2873 u87 87)⟩⟩,⟨⟨Z476,(R (R Z4776 u12 12) u76 76),Z476,Z476⟩,⟨(R u28 Z1343 28),Z5234,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2254,(R Z5816 u124 124),Z2254,Z2254⟩,⟨Z3257,Z7262,Z3257,Z3257⟩⟩,⟨⟨(R u94 Z695 94),(R (R Z4872 u12 12) u76 76),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z5395 u124 124),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2441,Z6517,Z2441,Z2441⟩,⟨Z3500,Z7460,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R Z7728 u116 116),(R u1 Z40 1)⟩,⟨Z942,Z4978,Z942,Z942⟩,⟨(R Z1920 u69 69),Z5556,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2675,Z6925,Z2675,Z2675⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4031 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5146 u124 124),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2131,Z5760,Z2131,Z2131⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z7126 u116 116),(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z531,(R (R Z4795 u12 12) u76 76),Z531,Z531⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5298,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2320,(R Z5841 u124 124),Z2320,Z2320⟩,⟨Z3337,Z7300,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4889 u12 12) u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1712,(R Z5415 u124 124),Z1712,Z1712⟩,⟨(R Z2477 u64 64),Z6758,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3545,(R Z7488 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z87,Z3803,(R Z7809 u104 104),Z87⟩,⟨Z976,(R Z5019 u124 124),Z976,Z976⟩,⟨(R (R Z1973 u104 104) u118 118),Z5578,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2757,Z6978,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4737 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),Z5172,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5777 u124 124),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z2948 57),(R (R Z7165 u104 104) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z624,(R (R Z4816 u12 12) u76 76),Z624,Z624⟩,⟨(R u94 Z1475 94),Z5326,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u62 Z2362 62),(R Z5862 u124 124),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3386,Z7366,Z3386,Z3386⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),Z4910,(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨(R u100 Z1752 100),Z5460,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2538 121),Z6807,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3614,(R Z7555 u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3835,Z7850,(R u100 Z186 100)⟩,⟨Z997,Z5041,Z997,Z997⟩,⟨(R u71 Z2018 71),Z5718,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2846,(R (R Z7029 u104 104) u116 116),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4757 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5191,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2220,Z5797,Z2220,Z2220⟩,⟨(R u28 Z3080 28),Z7198,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z654,(R (R Z4856 u12 12) u76 76),Z654,Z654⟩,⟨(R u32 Z1560 32),Z5377,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2423,Z6043,Z2423,Z2423⟩,⟨Z3445,(R Z7409 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R Z859 u89 89),Z4931,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1791,(R Z5486 u124 124),Z1791,Z1791⟩,⟨Z2596,Z6863,Z2596,Z2596⟩,⟨Z3663,Z7639,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3733,Z7711,(R u65 Z25 65)⟩,⟨Z909,Z4961,Z909,Z909⟩,⟨Z1893,Z5539,Z1893,Z1893⟩,⟨Z2655,(R Z6896 u104 104),Z2655,Z2655⟩⟩,⟨⟨(R Z296 u69 69),Z3878,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1070 u69 69) u87 87),Z5080,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u57 Z2097 57),Z5744,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2877 u87 87),(R Z7077 u104 104),(R Z2877 u87 87),(R Z2877 u87 87)⟩⟩,⟨⟨Z486,(R (R Z4781 u12 12) u76 76),Z486,Z486⟩,⟨(R u28 Z1350 28),Z5270,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u100 Z2270 100),(R Z5821 u124 124),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7278 u104 104),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4876 u12 12) u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R Z5401 u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2448,Z6597,Z2448,Z2448⟩,⟨Z3506,Z7468,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3776,Z7776,(R u1 Z44 1)⟩,⟨Z952,Z5006,Z952,Z952⟩,⟨Z1924,Z5562,Z1924,Z1924⟩,⟨Z2684,Z6933,Z2684,Z2684⟩⟩,⟨⟨(R u71 Z322 71),Z4349,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,Z5152,Z1108,Z1108⟩,⟨Z2151,Z5765,Z2151,Z2151⟩,⟨(R u57 Z2936 57),Z7141,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z541 u76 76),(R (R Z4799 u12 12) u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u28 Z1409 28),(R Z5305 u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2336,Z5846,Z2336,Z2336⟩,⟨Z3355,Z7304,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4893 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1732,Z5421,Z1732,Z1732⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z6775,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3551,(R Z7499 u116 116),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3818,(R (R Z7825 u104 104) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z980,Z5026,Z980,Z980⟩,⟨Z1977,(R Z5582 u124 124),Z1977,Z1977⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6990 u116 116),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4743 u12 12) u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),Z5178,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2194,(R Z5781 u124 124),Z2194,Z2194⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7170 u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z635,(R (R Z4820 u12 12) u76 76),Z635,Z635⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5338 u124 124),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R u62 Z2368 62),(R Z5866 u124 124),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3413,(R Z7383 u104 104),Z3413,Z3413⟩⟩,⟨⟨Z811,Z4914,Z811,Z811⟩,⟨Z1756,Z5467,Z1756,Z1756⟩,⟨(R u121 Z2547 121),Z6818,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,Z7584,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3841,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1017 u92 92),(R Z5045 u124 124),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u71 Z2023 71),Z5726,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2850,Z7042,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4761 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1233 u87 87) u96 96),Z5202,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2228,Z5802,Z2228,Z2228⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7209,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4860 u12 12) u76 76),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1591,Z5381,Z1591,Z1591⟩,⟨Z2428,Z6155,Z2428,Z2428⟩,⟨Z3452,Z7428,Z3452,Z3452⟩⟩,⟨⟨Z877,Z4937,Z877,Z877⟩,⟨(R u100 Z1797 100),Z5494,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6872 u116 116),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3674,Z7659,Z3674,Z3674⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43692 ok43692)
