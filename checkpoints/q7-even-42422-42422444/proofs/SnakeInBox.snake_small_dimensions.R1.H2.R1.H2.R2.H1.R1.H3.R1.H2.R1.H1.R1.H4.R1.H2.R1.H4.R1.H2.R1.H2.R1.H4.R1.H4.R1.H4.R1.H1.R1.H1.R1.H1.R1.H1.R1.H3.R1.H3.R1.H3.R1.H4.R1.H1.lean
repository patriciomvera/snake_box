import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1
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
private def s35420 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144008871808172043) (lf 8560289140584953397286) (lf 90117)) (node (lf 1333122666856742920) (lf 126450682888244) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 102762974726246480931749908) (lf 1103489670777962516) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 17114783927) (lf 8191237149027105013768) (lf 17114783927) (lf 17114783927))) (node (node (lf 9195012228) (lf 136348770959432) (lf 8560289158177139441734) (lf 9195012228)) (node (lf 1450033) (lf 786504) (lf 1450033) (lf 1450033)) (node (lf 1126020317460381850) (lf 1103490771363348516) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195149) (lf 8191120057635816423436) (lf 3195149) (lf 3195149))) (node (node (lf 100615985488019) (lf 15435874328) (lf 100615985488019) (lf 100615985488019)) (node (lf 11732696719070564040734) (lf 119852807929928) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 108203214755541699262988326) (lf 1130511271360757822) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3350935) (lf 7969732112650693017622) (lf 3350935) (lf 3350935))) (node (node (lf 35736342700049) (lf 128654404042796) (lf 35736342700049) (lf 35736342700049)) (node (lf 47834058006599) (lf 9150639028225121796196) (lf 47834058006599) (lf 47834058006599)) (node (lf 13503584176538181550126) (lf 8191029983444245594120) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3244399) (lf 8560262115688654241824) (lf 3244399) (lf 3244399)))) (node (node (node (lf 1138823) (lf 136348502523956) (lf 999900284157935664) (lf 1138823)) (node (lf 1053937981793255562) (lf 1035953265466703924) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 65426780905495) (lf 1130512368188047382) (lf 65426780905495) (lf 65426780905495)) (node (lf 2056315) (lf 5682263784414951669772) (lf 2056315) (lf 2056315))) (node (node (lf 9887652990688889487364) (lf 1035947770391609434) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1387172460461703204) (lf 15435874390) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 17047478490) (lf 1130511269750145062) (lf 17047478490) (lf 17047478490)) (node (lf 3211543) (lf 8560199054298754662412) (lf 3211543) (lf 3211543))) (node (node (lf 10330573015638421438472) (lf 116554675683352) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1441187619047604256) (lf 1144040757645852744) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 9076843046387410583718) (lf 1103500669249847366) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342663) (lf 972878684648833046) (lf 3342663) (lf 3342663))) (node (node (lf 15235063971) (lf 954857684774584364) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964745) (lf 1103475376321282056) (lf 48933166964745) (lf 48933166964745)) (node (lf 974947) (lf 6125057697579801018376) (lf 974947) (lf 974947)) (node (lf 3219847) (lf 7231916400593078714404) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483134469) (lf 14630838362) (lf 1044939579503476798) (lf 2483134469)) (node (lf 103915460059277) (lf 8412580088802280210486) (lf 103915460059277) (lf 103915460059277)) (node (lf 66526963769429) (lf 1130512368456482842) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902529118) (lf 7010438364923710062604) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 95668115947654) (lf 1117019160485757030) (lf 95668115947654) (lf 95668115947654)) (node (lf 101717107957927) (lf 128658162139236) (lf 101717107957927) (lf 101717107957927)) (node (lf 15504023779) (lf 1130511270018580522) (lf 15504023779) (lf 15504023779)) (node (lf 3244321) (lf 6494001592850987663380) (lf 3244321) (lf 3244321))) (node (node (lf 10805747853) (lf 128649974775832) (lf 10805747853) (lf 10805747853)) (node (lf 4765294659) (lf 9372062998708729348180) (lf 4765294659) (lf 4765294659)) (node (lf 16712016103) (lf 1130534363923857512) (lf 16712016103) (lf 16712016103)) (node (lf 3359063) (lf 8191102050933888303130) (lf 3359063) (lf 3359063))) (node (node (lf 1026915284114751620) (lf 1026915279752134700) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698504387) (lf 1130525561388253192) (lf 14698504387) (lf 14698504387)) (node (lf 2023651) (lf 7453232278088559411208) (lf 2023651) (lf 2023651)) (node (lf 9060401163) (lf 7969885242734605287460) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 1105927) (lf 16644137080) (lf 1071975470918910040) (lf 1105927)) (node (lf 4228243499) (lf 8486529194683838267446) (lf 4228243499) (lf 4228243499)) (node (lf 1794139) (lf 1130514567882424352) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 6493992581253686394892) (lf 3260675) (lf 3260675))) (node (node (lf 12013756563) (lf 426008) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 1116998268757917760) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 107598678076773038304034852) (lf 1130525564072607792) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3522861) (lf 7969885233938512265236) (lf 3522861) (lf 3522861))) (node (node (lf 6375596059) (lf 1116987273641361452) (lf 6375596059) (lf 6375596059)) (node (lf 46734143692867) (lf 1035947767908532314) (lf 46734143692867) (lf 46734143692867)) (node (lf 1126030764498763978) (lf 7453151213295266594824) (lf 1126030764498763978) (lf 1126030764498763978)) (node (lf 3539297) (lf 7305658338692754096160) (lf 3539297) (lf 3539297))) (node (node (lf 819750800901554310) (lf 14227767348) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5839167571) (lf 1130512367516958732) (lf 5839167571) (lf 5839167571)) (node (lf 2007253) (lf 855785093397463048) (lf 2007253) (lf 2007253)) (node (lf 126452897726488) (lf 909828290939273254) (lf 126452897726488) (lf 126452897726488))))) (node (node (node (node (lf 548871) (lf 105562176487476) (lf 7969786166841337839658) (lf 548871)) (node (lf 58826892337187) (lf 116554675683380) (lf 58826892337187) (lf 58826892337187)) (node (lf 117112149942421) (lf 1130488178931875862) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693419988264583272) (lf 7969885227341442498568) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1138699) (lf 1035944471588290644) (lf 8781695132953935151192) (lf 1138699)) (node (lf 4362477585) (lf 16643981384) (lf 4362477585) (lf 4362477585)) (node (lf 1826911) (lf 1103500666968145956) (lf 1826911) (lf 1826911)) (node (lf 3326221) (lf 7969786150348663422988) (lf 3326221) (lf 3326221))) (node (node (lf 100066162565254) (lf 105558888153112) (lf 100066162565254) (lf 100066162565254)) (node (lf 140200686117023) (lf 139646433149000) (lf 140200686117023) (lf 140200686117023)) (node (lf 128108608643239) (lf 1103509464806129726) (lf 128108608643239) (lf 128108608643239)) (node (lf 3522881) (lf 7231871356900223533078) (lf 3522881) (lf 3522881))) (node (node (lf 10625756950164884619280) (lf 864785692227010604) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 98531217785703672605851654) (lf 138002266234954) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943791) (lf 7305604282303086018568) (lf 16040943791) (lf 16040943791)) (node (lf 3482023) (lf 828753601907441700) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 100064618414134) (lf 7969876242132420296752) (lf 1204363)) (node (lf 24741897609229) (lf 105565330604086) (lf 24741897609229) (lf 24741897609229)) (node (lf 1777753) (lf 1103509462121775126) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 6272559594774731063308) (lf 2089211) (lf 2089211))) (node (node (lf 1417357) (lf 125353386082400) (lf 1417357) (lf 1417357)) (node (lf 1499191) (lf 14630518874) (lf 1499191) (lf 1499191)) (node (lf 139652943790238) (lf 1103500667102363686) (lf 139652943790238) (lf 139652943790238)) (node (lf 3326231) (lf 8781650055176219508748) (lf 3326231) (lf 3326231))) (node (node (lf 1270064574955216906) (lf 1144030862041055256) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 106115691389105) (lf 1026937269984608340) (lf 106115691389105) (lf 106115691389105)) (node (lf 66527500755045) (lf 1103512763877933126) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162443) (lf 7305793441184017317910) (lf 3162443) (lf 3162443))) (node (node (lf 12013887651) (lf 9150539918246993887276) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 134702523547656) (lf 57729259970569) (lf 57729259970569)) (node (lf 1007699) (lf 7010501413119470108680) (lf 1007699) (lf 1007699)) (node (lf 3441021) (lf 8560081973902582349860) (lf 3441021) (lf 3441021)))) (node (node (node (lf 4630814725) (lf 786443) (lf 1044942878038360132) (lf 4630814725)) (node (lf 103915460010125) (lf 1026920777310076982) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526426865689) (lf 1103509462390210586) (lf 66526426865689) (lf 66526426865689)) (node (lf 140204310388959) (lf 6272586616372495335436) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2214731785) (lf 1117021359777448042) (lf 2214731785) (lf 2214731785)) (node (lf 101717107859607) (lf 136354877866086) (lf 101717107859607) (lf 101717107859607)) (node (lf 15772475619) (lf 1130525563669954602) (lf 15772475619) (lf 15772475619)) (node (lf 3227943) (lf 7453232284685629177876) (lf 3227943) (lf 3227943))) (node (node (lf 87971266199692) (lf 1144039658134208536) (lf 87971266199692) (lf 87971266199692)) (node (lf 6644359235) (lf 1053962166686400598) (lf 6644359235) (lf 6644359235)) (node (lf 61030211084363) (lf 6272523563778688778248) (lf 61030211084363) (lf 61030211084363)) (node (lf 3178841) (lf 882806692369694746) (lf 3178841) (lf 3178841))) (node (node (lf 1368103) (lf 9150611975841031946284) (lf 1368103) (lf 1368103)) (node (lf 1663173) (lf 1103463281961631756) (lf 1663173) (lf 1663173)) (node (lf 2056403) (lf 8781397851398063046664) (lf 2056403) (lf 2056403)) (node (lf 100064618266648) (lf 8560262117887677497380) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 581639) (lf 105562176553024) (lf 8560181067388035842110) (lf 581639)) (node (lf 7449600047) (lf 116561118134336) (lf 7449600047) (lf 7449600047)) (node (lf 52232909840411) (lf 1130534359092019232) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 8560027917512914272268) (lf 3350935) (lf 3350935))) (node (node (lf 46732801155093) (lf 125351036878872) (lf 46732801155093) (lf 46732801155093)) (node (lf 16644513974) (lf 1026926274868412480) (lf 16644513974) (lf 16644513974)) (node (lf 1099005867797004484) (lf 138001461477438) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3424565) (lf 8781623037976501747732) (lf 3424565) (lf 3424565))) (node (node (lf 10805829787) (lf 819749695953223724) (lf 10805829787) (lf 10805829787)) (node (lf 11953940559313576148996) (lf 9371972930014716657754) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9224444022773874507946) (lf 8781316786604770230280) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3457381) (lf 7305703374689027883040) (lf 3457381) (lf 3457381))) (node (node (lf 8486322024707295297670) (lf 15301640244) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14295916739) (lf 1103509461450686476) (lf 14295916739) (lf 14295916739)) (node (lf 8121147479) (lf 972878683709308936) (lf 8121147479) (lf 8121147479)) (node (lf 11543085067) (lf 1071957877524906022) (lf 11543085067) (lf 11543085067))))) (node (node (node (node (lf 548883) (lf 116557292929076) (lf 1044936280029069354) (lf 548883)) (node (lf 10994736874783047434250) (lf 6443155508) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 9002984002601856041108) (lf 1130496975025029142) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775456441) (lf 7969903241739952013320) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 614411) (lf 6443155467) (lf 614411) (lf 614411)) (node (lf 12953460909) (lf 125358553464916) (lf 12953460909) (lf 12953460909)) (node (lf 69825498701911) (lf 1103512761596231716) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260687) (lf 7305766414088694906892) (lf 3260687) (lf 3260687))) (node (node (lf 48929945346069) (lf 116553870278680) (lf 48929945346069) (lf 48929945346069)) (node (lf 1144019871287656622) (lf 125351037239368) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 128108608413863) (lf 1130512371275055172) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227973) (lf 8560036930209727168534) (lf 3227973) (lf 3227973))) (node (node (lf 12886220958) (lf 9371810775139363586092) (lf 12886220958) (lf 12886220958)) (node (lf 126457193447558) (lf 1130484879457419272) (lf 126457193447558) (lf 126457193447558)) (node (lf 140203773485231) (lf 6125039683181291503624) (lf 140203773485231) (lf 140203773485231)) (node (lf 3375481) (lf 8560036937906308562980) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1597587) (lf 1035927979182309430) (lf 8560181059691454447664) (lf 1597587)) (node (lf 11068532859376786292772) (lf 119858981978166) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 48934106603545) (lf 1130493676758532122) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007709) (lf 7231790286609372577804) (lf 1007709) (lf 1007709))) (node (node (lf 253963) (lf 136348502524000) (lf 253963) (lf 253963)) (node (lf 34638307581975) (lf 136354072559706) (lf 34638307581975) (lf 34638307581975)) (node (lf 12986944728738600517664) (lf 1130531060959739942) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162395) (lf 7969669061156398088212) (lf 3162395) (lf 3162395))) (node (node (lf 14698111123) (lf 128649974693912) (lf 14698111123) (lf 14698111123)) (node (lf 106115557171361) (lf 9371927890719907987540) (lf 106115557171361) (lf 106115557171361)) (node (lf 8121032807) (lf 1130531063375659082) (lf 8121032807) (lf 8121032807)) (node (lf 3293515) (lf 8191246163922941165590) (lf 3293515) (lf 3293515))) (node (node (lf 3557138469) (lf 1035922479141011500) (lf 3557138469) (lf 3557138469)) (node (lf 12101532535098123517960) (lf 1130511267736879112) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 679987) (lf 8191093033839028895752) (lf 679987) (lf 679987)) (node (lf 3359103) (lf 999900283352629284) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13221568645) (lf 15301959780) (lf 999907981276201030) (lf 13221568645)) (node (lf 846771849111306380) (lf 954863182332723254) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 66526426767385) (lf 1130494776672829472) (lf 66526426767385) (lf 66526426767385)) (node (lf 1148555360443678910) (lf 7453178237092054122508) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1543675923) (lf 11543085080) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841239) (lf 139654620758136) (lf 105015642841239) (lf 105015642841239)) (node (lf 15772442787) (lf 138001058758704) (lf 15772442787) (lf 15772442787)) (node (lf 3457321) (lf 8560054943508725055508) (lf 3457321) (lf 3457321))) (node (node (lf 103364831641740) (lf 819749693805723692) (lf 103364831641740) (lf 103364831641740)) (node (lf 15235326147) (lf 126450683084886) (lf 15235326147) (lf 15235326147)) (node (lf 61030076604459) (lf 7969624018563054534664) (lf 61030076604459) (lf 61030076604459)) (node (lf 3277151) (lf 8191246166121964421146) (lf 3277151) (lf 3277151))) (node (node (lf 6912598055) (lf 9150638997438796218412) (lf 6912598055) (lf 6912598055)) (node (lf 13557596300) (lf 1130491476795719692) (lf 13557596300) (lf 13557596300)) (node (lf 1728691) (lf 7969759126551875895304) (lf 1728691) (lf 1728691)) (node (lf 105562176487448) (lf 828755801064947750) (lf 105562176487448) (lf 105562176487448)))) (node (node (node (lf 1630343) (lf 1116998270033264704) (lf 8560181070686570725444) (lf 1630343)) (node (lf 16040468655) (lf 125357211287616) (lf 16040468655) (lf 16040468655)) (node (lf 104576584816600607743361050) (lf 1130496975964553252) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3547567) (lf 7305658327697637818380) (lf 3547567) (lf 3547567))) (node (node (lf 14295408773) (lf 1026920777309929496) (lf 14295408773) (lf 14295408773)) (node (lf 1581245) (lf 9371999937318829768768) (lf 1581245) (lf 1581245)) (node (lf 1892455) (lf 138002266783818) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 6051252714582900473878) (lf 3359031) (lf 3359031))) (node (node (lf 10671579287) (lf 105564659515436) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182403) (lf 9371999951612480929882) (lf 125908377182403) (lf 125908377182403)) (node (lf 1957999) (lf 6124994647185017716744) (lf 1957999) (lf 1957999)) (node (lf 3408231) (lf 972878685319921696) (lf 3408231) (lf 3408231))) (node (node (lf 3288653833) (lf 17046683700) (lf 3288653833) (lf 3288653833)) (node (lf 981901281160872082) (lf 1130488178797658132) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 8523800631) (lf 7231979435594699227144) (lf 8523800631) (lf 8523800631)) (node (lf 94567060471852) (lf 8560172046994641551398) (lf 94567060471852) (lf 94567060471852))))) (node (node (node (node (lf 1138821) (lf 9060483124) (lf 882806693846089776) (lf 1138821)) (node (lf 783720904639398026) (lf 1035947767908483124) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 52232775720983) (lf 1130507970141470742) (lf 52232775720983) (lf 52232775720983)) (node (lf 1121531563521933496) (lf 8560289124092278980616) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1663115) (lf 136348502523990) (lf 1663115) (lf 1663115)) (node (lf 3557187619) (lf 139652204838996) (lf 3557187619) (lf 3557187619)) (node (lf 69825364418639) (lf 134702523793446) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227925) (lf 7969885229540465754124) (lf 3227925) (lf 3227925))) (node (node (lf 18143619751945) (lf 126450682888216) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581121) (lf 1035953265466703944) (lf 1581121) (lf 1581121)) (node (lf 131407143297191) (lf 1103509465208782916) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211591) (lf 8191147084731138834454) (lf 3211591) (lf 3211591))) (node (node (lf 2886000675) (lf 94564443029548) (lf 2886000675) (lf 2886000675)) (node (lf 48933166964805) (lf 1130491476527284232) (lf 48933166964805) (lf 48933166964805)) (node (lf 1958065) (lf 7305631303900850290696) (lf 1958065) (lf 1958065)) (node (lf 3473785) (lf 7969759141945038684196) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1409359877) (lf 1105992) (lf 8781650074967428808752) (lf 1409359877)) (node (lf 103915728511147) (lf 128655075131446) (lf 103915728511147) (lf 103915728511147)) (node (lf 66526426882121) (lf 134702523695130) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007229) (lf 8191020978444014092300) (lf 2007229) (lf 2007229))) (node (node (lf 1433739) (lf 1117018060974129252) (lf 1433739) (lf 1433739)) (node (lf 11437512784544503578662) (lf 15704342624) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6913040483) (lf 134702523826218) (lf 6913040483) (lf 6913040483)) (node (lf 3293467) (lf 8560009907512451268628) (lf 3293467) (lf 3293467))) (node (node (lf 12684894363) (lf 1053962166686400536) (lf 12684894363) (lf 12684894363)) (node (lf 869299194305052832) (lf 9150611997831264501844) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7047258185) (lf 1130534362850115672) (lf 7047258185) (lf 7047258185)) (node (lf 3424597) (lf 8560289131788860375062) (lf 3424597) (lf 3424597))) (node (node (lf 125905692565667) (lf 8412697176895033917484) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175256455500754599946) (lf 972852294155173896) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2007267) (lf 828753600028393480) (lf 2007267) (lf 2007267)) (node (lf 3473791) (lf 7305793448880598712356) (lf 3473791) (lf 3473791)))) (node (node (node (lf 11074183301) (lf 15704580202) (lf 999910180299456586) (lf 11074183301)) (node (lf 3288719399) (lf 1026920777310191670) (lf 3288719399) (lf 3288719399)) (node (lf 16644776148) (lf 138001058627616) (lf 16644776148) (lf 16644776148)) (node (lf 3195139) (lf 6125039685380314759180) (lf 3195139) (lf 3195139))) (node (node (lf 10403094675) (lf 1026915279751708696) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 8412670166292385923136) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 107598678076773038304280644) (lf 1103490772168654896) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309867) (lf 8560081965106489327636) (lf 3309867) (lf 3309867))) (node (node (lf 4228128799) (lf 954857684640104492) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 1144040757645852758) (lf 14161633475) (lf 14161633475)) (node (lf 131407411962059) (lf 6124985639985762959368) (lf 131407411962059) (lf 131407411962059)) (node (lf 3408225) (lf 7969732118148251156512) (lf 3408225) (lf 3408225))) (node (node (lf 100617059360931) (lf 1026920777309929524) (lf 100617059360931) (lf 100617059360931)) (node (lf 6375989319) (lf 1130500272888872972) (lf 6375989319) (lf 6375989319)) (node (lf 958549) (lf 7305703361494888349704) (lf 958549) (lf 958549)) (node (lf 119855827861528) (lf 8560081975002093977638) (lf 119855827861528) (lf 119855827861528)))) (node (node (node (lf 4899086345) (lf 9328918600) (lf 7969903275824812474438) (lf 4899086345)) (node (lf 12819226791) (lf 139650862661696) (lf 12819226791) (lf 12819226791)) (node (lf 120410684874907) (lf 138001058660388) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227913) (lf 828755799320117260) (lf 3227913) (lf 3227913))) (node (node (lf 84022336846697872777953286) (lf 704536) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823350956087) (lf 1026937269984591944) (lf 69823350956087) (lf 69823350956087)) (node (lf 57731273252903) (lf 138003608961118) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244351) (lf 8560009908611962896406) (lf 3244351) (lf 3244351))) (node (node (lf 14966579351) (lf 119858310889516) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 1117019159478976608) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438324271) (lf 7231799291609604079624) (lf 69826438324271) (lf 69826438324271)) (node (lf 3391851) (lf 8560172043696106668064) (lf 3391851) (lf 3391851))) (node (node (lf 7046832165) (lf 1053947873035026484) (lf 7046832165) (lf 7046832165)) (node (lf 51132995510293) (lf 1130496974890811412) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114800375) (lf 8191210127429340741640) (lf 17114800375) (lf 17114800375)) (node (lf 1053936880133685292) (lf 8560181054193896308774) (lf 1053936880133685292) (lf 1053936880133685292)))))) (node (node (node (node (node (lf 155653) (lf 1144008872681259052) (lf 8781650069469870669862) (lf 155653)) (node (lf 1333122667527831560) (lf 136347495497780) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 102762974726248130400518164) (lf 1130514567077117972) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577781943) (lf 8560172030501967134728) (lf 16577781943) (lf 16577781943))) (node (node (lf 9195012228) (lf 139647037456456) (lf 8781650087062056714310) (lf 9195012228)) (node (lf 4362477615) (lf 15301640264) (lf 4362477615) (lf 4362477615)) (node (lf 6510321755) (lf 1130512369127571492) (lf 6510321755) (lf 6510321755)) (node (lf 3244301) (lf 8560054939110678544396) (lf 3244301) (lf 3244301))) (node (node (lf 819742003734659206) (lf 15704342552) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691372703) (lf 6443155528) (lf 106115691372703) (lf 106115691372703)) (node (lf 108203214782563847118569510) (lf 1130512370872401982) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3408193) (lf 8560027923010472411158) (lf 3408193) (lf 3408193))) (node (node (lf 53328528744465) (lf 136350985551916) (lf 53328528744465) (lf 53328528744465)) (node (lf 56630687899719) (lf 9371999957110039068772) (lf 56630687899719) (lf 56630687899719)) (node (lf 110621361574202983892762670) (lf 8559964864919107715080) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3285391) (lf 8781623044573571514400) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204359) (lf 139646432870411) (lf 1044936280431722544) (lf 1204359)) (node (lf 1417261) (lf 1117018059967332404) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151174) (lf 1130514567211335702) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040507) (lf 5903624713299868942348) (lf 1040507) (lf 1040507))) (node (node (lf 1206988890464952330) (lf 1053962168901124186) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 1387172460461703188) (lf 15704342614) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14967062686) (lf 1103490771497566246) (lf 14967062686) (lf 14967062686)) (node (lf 3227927) (lf 8191327223218675843084) (lf 3227927) (lf 3227927))) (node (node (lf 1269787) (lf 1026937269984591896) (lf 1269787) (lf 1269787)) (node (lf 175926222913568) (lf 1144042956669141064) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870068535266164902) (lf 1130525565549002822) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408201) (lf 999900282413105174) (lf 3408201) (lf 3408201))) (node (node (lf 11476983971) (lf 8043735273822407524396) (lf 11476983971) (lf 11476983971)) (node (lf 57729259986953) (lf 1130496974085505032) (lf 57729259986953) (lf 57729259986953)) (node (lf 974931) (lf 6272631650169745866760) (lf 974931) (lf 974931)) (node (lf 3375485) (lf 7305703376888051138596) (lf 3375485) (lf 3375485)))) (node (node (node (lf 4630618117) (lf 14630469643) (lf 891820490707484740) (lf 4630618117)) (node (lf 103915728511141) (lf 954863182198407222) (lf 103915728511141) (lf 103915728511141)) (node (lf 53332287332377) (lf 1130514567479771162) (lf 53332287332377) (lf 53332287332377)) (node (lf 14093884496544902529086) (lf 8781325796003048243212) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1140957193) (lf 1117019160754192486) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957911) (lf 136354743648356) (lf 101717107957911) (lf 101717107957911)) (node (lf 15772459235) (lf 1103490771766001706) (lf 15772459235) (lf 15772459235)) (node (lf 3277089) (lf 828753600833699860) (lf 3277089) (lf 3277089))) (node (node (lf 12684894357) (lf 136347495694360) (lf 12684894357) (lf 12684894357)) (node (lf 5033730115) (lf 119853210615894) (lf 5033730115) (lf 5033730115)) (node (lf 16712016101) (lf 5460866824533992112136) (lf 16712016101) (lf 16712016101)) (node (lf 3408215) (lf 8781397861293667696666) (lf 3408215) (lf 3408215))) (node (node (lf 125355399856260) (lf 1116987273641721900) (lf 125355399856260) (lf 125355399856260)) (node (lf 15772246211) (lf 1103509461182251016) (lf 15772246211) (lf 15772246211)) (node (lf 2023635) (lf 7969741112153366380552) (lf 2023635) (lf 2023635)) (node (lf 126452897726475) (lf 8191246171619522560036) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 73735) (lf 17046757502) (lf 1071978769453793374) (lf 73735)) (node (lf 7449468971) (lf 9371972910223507357750) (lf 7449468971) (lf 7449468971)) (node (lf 52233044189259) (lf 1130522264463933472) (lf 52233044189259) (lf 52233044189259)) (node (lf 3285391) (lf 828752500785184780) (lf 3285391) (lf 3285391))) (node (node (lf 14161240211) (lf 116553870114840) (lf 14161240211) (lf 14161240211)) (node (lf 136902151184567) (lf 8412697187890150195264) (lf 136902151184567) (lf 136902151184567)) (node (lf 128108474425541) (lf 1103509463866605616) (lf 128108474425541) (lf 128108474425541)) (node (lf 3309873) (lf 8560181044298291658772) (lf 3309873) (lf 3309873))) (node (node (lf 4228112407) (lf 1144008871808237612) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 1117012562409160794) (lf 55531042054213) (lf 55531042054213)) (node (lf 1126030764498763946) (lf 7969660047360073564168) (lf 1126030764498763946) (lf 1126030764498763946)) (node (lf 3375461) (lf 7969741125347505913888) (lf 3375461) (lf 3375461))) (node (node (lf 1035923583015338118) (lf 704564) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6107603027) (lf 1130514566540247052) (lf 6107603027) (lf 6107603027)) (node (lf 2023543) (lf 882806691161735176) (lf 2023543) (lf 2023543)) (node (lf 136348502523928) (lf 972878685722574886) (lf 136348502523928) (lf 136348502523928))))) (node (node (node (node (lf 155659) (lf 105562444922932) (lf 8560081977201117233194) (lf 155659)) (node (lf 10994466657705893576714) (lf 1026937269984591924) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119311307415701) (lf 1130491477466808342) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693419988264583256) (lf 8191246156226359771144) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 106507) (lf 119855827861590) (lf 8781695136252470034526) (lf 106507)) (node (lf 11215908654132681342992) (lf 17046683720) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332690034775) (lf 1130525563267301412) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162383) (lf 8560081960708442816524) (lf 3162383) (lf 3162383))) (node (node (lf 819742003734659206) (lf 981890277923356696) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200551833775) (lf 119853210615880) (lf 140200551833775) (lf 140200551833775)) (node (lf 131407277777095) (lf 1130531062570352702) (lf 131407277777095) (lf 131407277777095)) (node (lf 3547567) (lf 7305658333195195957270) (lf 3547567) (lf 3547567))) (node (node (lf 10625756967207516225552) (lf 8043645201829859950636) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 98531217821735768226848774) (lf 138004682154094) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 17114718439) (lf 7969687068957837836296) (lf 17114718439) (lf 17114718439)) (node (lf 3359091) (lf 7305658340891777351716) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1335435) (lf 100064618528822) (lf 8560172052492199690288) (lf 1335435)) (node (lf 59926403964965) (lf 12214403126) (lf 59926403964965) (lf 59926403964965)) (node (lf 53332287348821) (lf 1130531059885998102) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056427) (lf 6493920523659648335884) (lf 2056427) (lf 2056427))) (node (node (lf 253969) (lf 125353654517856) (lf 253969) (lf 253969)) (node (lf 34638307680295) (lf 125358956118106) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332690051105) (lf 972868787232243750) (lf 53332690051105) (lf 53332690051105)) (node (lf 3408153) (lf 8781695091172493295628) (lf 3408153) (lf 3408153))) (node (node (lf 10404368998033136959498) (lf 119852807929880) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691389089) (lf 1117009263874195540) (lf 106115691389089) (lf 106115691389089)) (node (lf 57731273498697) (lf 1130534361642156102) (lf 57731273498697) (lf 57731273498697)) (node (lf 3195211) (lf 8560172038198548529174) (lf 3195211) (lf 3195211))) (node (node (lf 15235113123) (lf 981879282807259180) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745161) (lf 138001058430984) (lf 57730333745161) (lf 57730333745161)) (node (lf 1007667) (lf 7231862342004387381256) (lf 1007667) (lf 1007667)) (node (lf 3473789) (lf 882806693040783396) (lf 3473789) (lf 3473789)))) (node (node (node (lf 9463472261) (lf 1138784) (lf 1071964475802632260) (lf 9463472261)) (node (lf 846773498580123812) (lf 1035927976699035702) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 66526963769417) (lf 1130531060154433562) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204310257855) (lf 828747003226963980) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 3288473609) (lf 1144042956669141003) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669479) (lf 139653412798566) (lf 135802102669479) (lf 135802102669479)) (node (lf 15504007363) (lf 1103509463463952426) (lf 15504007363) (lf 15504007363)) (node (lf 3260711) (lf 8560036929110215540756) (lf 3260711) (lf 3260711))) (node (node (lf 103364831690900) (lf 1144040757645852696) (lf 103364831690900) (lf 103364831690900)) (node (lf 13356277955) (lf 1117012562409111638) (lf 13356277955) (lf 13356277955)) (node (lf 61030211084331) (lf 6493884492663606050824) (lf 61030211084331) (lf 61030211084331)) (node (lf 3359067) (lf 891813891624452122) (lf 3359067) (lf 3359067))) (node (node (lf 3154436131) (lf 9371972904725949218860) (lf 3154436131) (lf 3154436131)) (node (lf 1663117) (lf 1130484879725854732) (lf 1663117) (lf 1663117)) (node (lf 2056371) (lf 6494019600652427411464) (lf 2056371) (lf 2056371)) (node (lf 1105944) (lf 8781623046772594769956) (lf 1105944) (lf 1105944)))) (node (node (node (lf 1122439) (lf 105562176667712) (lf 8191327250706466537534) (lf 1122439)) (node (lf 11879702699) (lf 12885606464) (lf 11879702699) (lf 11879702699)) (node (lf 104576584825608357357961290) (lf 1103473179177041956) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3449251) (lf 6494001588452941152268) (lf 3449251) (lf 3449251))) (node (node (lf 10182836929063844724740) (lf 136347495333912) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 136352328261814) (lf 8634103152771341254720) (lf 136352328261814) (lf 136352328261814)) (node (lf 1099005867797004452) (lf 134703463465030) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3473717) (lf 8560289130689348747284) (lf 3473717) (lf 3473717))) (node (node (lf 10805829783) (lf 8043600165833586163756) (lf 10805829783) (lf 10805829783)) (node (lf 97926681115941660810297348) (lf 8634112174264247173210) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315742821) (lf 5682272789415183171592) (lf 7315742821) (lf 7315742821)) (node (lf 3506533) (lf 8560081971703559094304) (lf 3506533) (lf 3506533))) (node (node (lf 3288653861) (lf 15435874356) (lf 3288653861) (lf 3288653861)) (node (lf 14295916691) (lf 1130531059214909452) (lf 14295916691) (lf 14295916691)) (node (lf 8121147447) (lf 999900281473581064) (lf 8121147447) (lf 8121147447)) (node (lf 11543863340) (lf 7305766428382346068006) (lf 11543863340) (lf 11543863340))))) (node (node (node (node (lf 548899) (lf 9060401204) (lf 8191327239711350259754) (lf 548899)) (node (lf 96218878664867) (lf 125351037157428) (lf 96218878664867) (lf 96218878664867)) (node (lf 1098995421161226388) (lf 1130500273559961622) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775325369) (lf 8191327221019652587528) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1155211) (lf 125353386082390) (lf 1155211) (lf 1155211)) (node (lf 105564995961004) (lf 126458065109076) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232909938767) (lf 1130534359360454692) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293455) (lf 7453340366678639755276) (lf 3293455) (lf 3293455))) (node (node (lf 18143619768329) (lf 5771952152) (lf 18143619768329) (lf 18143619768329)) (node (lf 1144019871287656606) (lf 128649974775880) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 131407143526567) (lf 1130514570298343492) (lf 131407143526567) (lf 131407143526567)) (node (lf 3260741) (lf 7305676347593705472022) (lf 3260741) (lf 3260741))) (node (node (lf 1335331) (lf 954857684640268332) (lf 1335331) (lf 1335331)) (node (lf 126457193447558) (lf 1103464381204840456) (lf 126457193447558) (lf 126457193447558)) (node (lf 1144045712696983726) (lf 6493974564656153624584) (lf 1144045712696983726) (lf 1144045712696983726)) (node (lf 3408249) (lf 6494019616045590200356) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597603) (lf 1116992772475125814) (lf 8191327243009885143088) (lf 1597603)) (node (lf 11068532857727317475340) (lf 12214599734) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53332287348809) (lf 1130494776270176282) (lf 53332287348809) (lf 53332287348809)) (node (lf 893021) (lf 7305577262904345001996) (lf 893021) (lf 893021))) (node (node (lf 647179) (lf 136348770959456) (lf 647179) (lf 647179)) (node (lf 65425170161703) (lf 139652607492186) (lf 65425170161703) (lf 65425170161703)) (node (lf 1585320401457315872) (lf 1103512761730449446) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195163) (lf 8559964871516177481748) (lf 3195163) (lf 3195163))) (node (node (lf 981871590588432522) (lf 136347495612440) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115288670369) (lf 1026937269984690260) (lf 106115288670369) (lf 106115288670369)) (node (lf 7047274569) (lf 1130534361910591562) (lf 7047274569) (lf 7047274569)) (node (lf 3342667) (lf 8560181045397803286550) (lf 3342667) (lf 3342667))) (node (node (lf 6778363941) (lf 1116987273641639980) (lf 6778363941) (lf 6778363941)) (node (lf 1663051) (lf 1103490769484300296) (lf 1663051) (lf 1663051)) (node (lf 111830139851395718072385586) (lf 8560027915313891016712) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3383707) (lf 1044936279626416164) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10000375941) (lf 15436144742) (lf 1044943977549987910) (lf 10000375941)) (node (lf 846773498580074636) (lf 954863183003811894) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 103971162662587912732344344) (lf 1130496975696117792) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1148555360443547838) (lf 7969687071156861091852) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1812111379) (lf 864785690750451736) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 954868679756546112) (lf 105015642742935) (lf 105015642742935)) (node (lf 1876069) (lf 1130507971886301232) (lf 1876069) (lf 1876069)) (node (lf 3522857) (lf 7231916391796985692180) (lf 3522857) (lf 3522857))) (node (node (lf 1302559) (lf 11543150636) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 136347495694422) (lf 13624729795) (lf 13624729795)) (node (lf 109412288176133265261609034) (lf 8559919828922833928200) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3318163) (lf 8781650062872800903194) (lf 3318163) (lf 3318163))) (node (node (lf 6912663591) (lf 9371999926323713490988) (lf 6912663591) (lf 6912663591)) (node (lf 5302214727) (lf 1130493675819008012) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056518695862450) (lf 828759097586614280) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 9060286488) (lf 828759099599880230) (lf 9060286488) (lf 9060286488)))) (node (node (node (lf 1122313) (lf 9060401224) (lf 8191327254005001420868) (lf 1122313)) (node (lf 11745452199) (lf 126456722931776) (lf 11745452199) (lf 11745452199)) (node (lf 122610245066955) (lf 1103478676735262756) (lf 122610245066955) (lf 122610245066955)) (node (lf 3383707) (lf 8191102043237306908684) (lf 3383707) (lf 3383707))) (node (node (lf 116558232961156) (lf 12885426200) (lf 116558232961156) (lf 116558232961156)) (node (lf 1548461) (lf 9372062987713613070400) (lf 1548461) (lf 1548461)) (node (lf 57731273482311) (lf 134704671424600) (lf 57731273482311) (lf 57731273482311)) (node (lf 3408183) (lf 828750302432985110) (lf 3408183) (lf 3408183))) (node (node (lf 12819095707) (lf 11543314476) (lf 12819095707) (lf 12819095707)) (node (lf 15369674949) (lf 9372063002007264231514) (lf 15369674949) (lf 15369674949)) (node (lf 69826438324327) (lf 6272568599774962565128) (lf 69826438324327) (lf 69826438324327)) (node (lf 3424615) (lf 999900283084193824) (lf 3424615) (lf 3424615))) (node (node (lf 7046832167) (lf 981890277923356724) (lf 7046832167) (lf 7046832167)) (node (lf 1744981) (lf 1130491477332590612) (lf 1744981) (lf 1744981)) (node (lf 7986798679) (lf 7305766411889671651336) (lf 7986798679) (lf 7986798679)) (node (lf 1026915282369413164) (lf 7453376409769309945894) (lf 1026915282369413164) (lf 1026915282369413164))))) (node (node (node (node (lf 1204357) (lf 9328918580) (lf 891813893100847152) (lf 1204357)) (node (lf 8633859947400709554314) (lf 1117012562409111604) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48934106488855) (lf 1103489670912180246) (lf 48934106488855) (lf 48934106488855)) (node (lf 1121531563521802424) (lf 8781650052977196253192) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1155085) (lf 136348770959446) (lf 1155085) (lf 1155085)) (node (lf 3557187603) (lf 14630469718) (lf 3557187603) (lf 3557187603)) (node (lf 105785658228184424664121374) (lf 101166210834470) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277077) (lf 8191246158425383026700) (lf 3277077) (lf 3277077))) (node (node (lf 48930482233365) (lf 136347495497752) (lf 48930482233365) (lf 48930482233365)) (node (lf 35738356162593) (lf 1117018059967332424) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870068535266394310) (lf 1130531062973005892) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227975) (lf 8560081966206000955414) (lf 3227975) (lf 3227975))) (node (node (lf 11208532131) (lf 1035922479140896812) (lf 11208532131) (lf 11208532131)) (node (lf 57729259987013) (lf 1103472077786349576) (lf 57729259987013) (lf 57729259987013)) (node (lf 1908913) (lf 7969714090555602108424) (lf 1908913) (lf 1908913)) (node (lf 3506553) (lf 8560054952304818077732) (lf 3506553) (lf 3506553)))) (node (node (node (lf 2483101701) (lf 1138760) (lf 882809992917844030) (lf 2483101701)) (node (lf 97318390292621) (lf 136351656640566) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106505241) (lf 138001058578458) (lf 48934106505241) (lf 48934106505241)) (node (lf 16779215036) (lf 8559955859918876213260) (lf 16779215036) (lf 16779215036))) (node (node (lf 1302663) (lf 1144039658134208523) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578646) (lf 16643981408) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7181475939) (lf 138001058709546) (lf 7181475939) (lf 7181475939)) (node (lf 3326235) (lf 7305649324896429572116) (lf 3326235) (lf 3326235))) (node (node (lf 10403094669) (lf 1144034160575987736) (lf 10403094669) (lf 10403094669)) (node (lf 869299194036617376) (lf 9371972926716181774420) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 8121032777) (lf 1130531064717836382) (lf 8121032777) (lf 8121032777)) (node (lf 3473749) (lf 6493992588950267789338) (lf 3473749) (lf 3473749))) (node (node (lf 125905692565637) (lf 8486484153190006341676) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175328513094792527882) (lf 1103500665089097736) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2007251) (lf 7010510420318724866056) (lf 2007251) (lf 2007251)) (node (lf 3506559) (lf 7969876235535350530084) (lf 3506559) (lf 3506559)))) (node (node (node (lf 13221666949) (lf 15704342539) (lf 1044946176573243466) (lf 13221666949)) (node (lf 4228259887) (lf 1144014369366655030) (lf 4228259887) (lf 4228259887)) (node (lf 16644776148) (lf 1130507970812559392) (lf 16644776148) (lf 16644776148)) (node (lf 3219847) (lf 6272613637970259607564) (lf 3219847) (lf 3219847))) (node (node (lf 10403111059) (lf 1035922479140667416) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 9150539929242110165056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 107598678076773038304280612) (lf 1130512369932877872) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326251) (lf 8781442893991406600212) (lf 3326251) (lf 3326251))) (node (node (lf 6375612447) (lf 94563771777068) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 1117021358502264918) (lf 15235375299) (lf 15235375299)) (node (lf 131407411962027) (lf 6493920521460625080328) (lf 131407411962027) (lf 131407411962027)) (node (lf 3440993) (lf 8560027928508030550048) (lf 3440993) (lf 3440993))) (node (node (lf 127005338427555) (lf 1116992771199516724) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449731143) (lf 138001058463756) (lf 7449731143) (lf 7449731143)) (node (lf 958517) (lf 7969786148149640167432) (lf 958517) (lf 958517)) (node (lf 9060483096) (lf 855785095410728998) (lf 9060483096) (lf 9060483096)))) (node (node (node (lf 4899151881) (lf 126452897726536) (lf 8781560015069509140550) (lf 4899151881)) (node (lf 16040452263) (lf 14227767368) (lf 16040452263) (lf 16040452263)) (node (lf 1126021967331868874) (lf 1130507971080994852) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3260681) (lf 7305676342096147333132) (lf 3260681) (lf 3260681))) (node (node (lf 84023517438318590189256710) (lf 14630469656) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11732417495893667069982) (lf 1035944469373550664) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 61029808136231) (lf 134705745166440) (lf 61029808136231) (lf 61029808136231)) (node (lf 3277119) (lf 6125057705276382412822) (lf 3277119) (lf 3277119))) (node (node (lf 14966841503) (lf 11543511084) (lf 14966841503) (lf 14966841503)) (node (lf 1026937276495052932) (lf 1144040757645852768) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 69826438291535) (lf 7305586267904576503816) (lf 69826438291535) (lf 69826438291535)) (node (lf 3441003) (lf 7969885240535582031904) (lf 3441003) (lf 3441003))) (node (node (lf 7046733833) (lf 1144019866924613684) (lf 7046733833) (lf 7046733833)) (node (lf 102762974726248130400632900) (lf 1130500273425743892) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130791) (lf 8560145008904202862600) (lf 16712130791) (lf 16712130791)) (node (lf 1116987274648551468) (lf 8781559997477323096102) (lf 1116987274648551468) (lf 1116987274648551468)))))) (node (node (node (node (node (lf 548869) (lf 425995) (lf 828759099868315690) (lf 548869)) (node (lf 1400875) (lf 139646433034292) (lf 1400875) (lf 1400875)) (node (lf 119311307530437) (lf 1130525562193559572) (lf 119311307530437) (lf 119311307530437)) (node (lf 2039929) (lf 8781532959386884407304) (lf 2039929) (lf 2039929))) (node (node (lf 9195012228) (lf 139646433034251) (lf 8560262138778398425162) (lf 9195012228)) (node (lf 4362477613) (lf 15435874376) (lf 4362477613) (lf 4362477613)) (node (lf 6241869909) (lf 1103492970386636836) (lf 6241869909) (lf 6241869909)) (node (lf 3260685) (lf 828759097855049740) (lf 3260685) (lf 3260685))) (node (node (lf 86871553228934) (lf 16643981336) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200686117047) (lf 126450683002952) (lf 140200686117047) (lf 140200686117047)) (node (lf 108203214782563297027211302) (lf 1130514569895690302) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440961) (lf 6494001593950499291158) (lf 3440961) (lf 3440961))) (node (node (lf 53330676293657) (lf 139649520484396) (lf 53330676293657) (lf 53330676293657)) (node (lf 56630687948871) (lf 9372063010803357253738) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040943847) (lf 8781325793804024987656) (lf 16040943847) (lf 16040943847)) (node (lf 3309935) (lf 8560289137286418513952) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335431) (lf 12214255627) (lf 1071957878195994672) (lf 1335431)) (node (lf 26941055131685) (lf 1144039658134208564) (lf 26941055131685) (lf 26941055131685)) (node (lf 103367511432038939215151126) (lf 1130522263792844822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1007723) (lf 6051198665889813790732) (lf 1007723) (lf 1007723))) (node (node (lf 11610988677) (lf 1144034160575987719) (lf 11610988677) (lf 11610988677)) (node (lf 11363716796102272647188) (lf 16643981398) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 139652943790238) (lf 1130512369261789222) (lf 139652943790238) (lf 139652943790238)) (node (lf 3277079) (lf 8560262104693537964044) (lf 3277079) (lf 3277079))) (node (node (lf 1270031589404983306) (lf 1053958868151468056) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 106115691421881) (lf 1144050653250650184) (lf 106115691421881) (lf 106115691421881)) (node (lf 9076870067985174806694) (lf 1103509465343000646) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457353) (lf 1044936278686892054) (lf 3457353) (lf 3457353))) (node (node (lf 12013854883) (lf 954857685445673004) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745221) (lf 1103478674856214536) (lf 57730333745221) (lf 57730333745221)) (node (lf 974899) (lf 6493992579054663139336) (lf 974899) (lf 974899)) (node (lf 3391869) (lf 7453277329477995986980) (lf 3391869) (lf 3391869)))) (node (node (node (lf 2483200005) (lf 14630871130) (lf 909834889216999492) (lf 2483200005)) (node (lf 97318390243469) (lf 100061330079798) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426865737) (lf 1130522264061280282) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902398014) (lf 5903651734897633214476) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2214731789) (lf 1144040758250029158) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091751) (lf 139653278580836) (lf 105015777091751) (lf 105015777091751)) (node (lf 15369789635) (lf 1130512369530224682) (lf 15369789635) (lf 15369789635)) (node (lf 3293473) (lf 7231871355800711905300) (lf 3293473) (lf 3293473))) (node (node (lf 12684894349) (lf 139646433230872) (lf 12684894349) (lf 12684894349)) (node (lf 5033746499) (lf 1026940568519524438) (lf 5033746499) (lf 5033746499)) (node (lf 136355080093924) (lf 5534653800828964536328) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424599) (lf 7453250302382673575962) (lf 3424599) (lf 3424599))) (node (node (lf 1026915284114751620) (lf 8486529189186280128556) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15772377291) (lf 1130531058946473992) (lf 15772377291) (lf 15772377291)) (node (lf 2023603) (lf 8191102041038283653128) (lf 2023603) (lf 2023603)) (node (lf 94567060045848) (lf 8560181053094384680996) (lf 94567060045848) (lf 94567060045848)))) (node (node (node (lf 188423) (lf 17046683659) (lf 7305793463174249873470) (lf 188423)) (node (lf 4228243495) (lf 9371981917422762115126) (lf 4228243495) (lf 4228243495)) (node (lf 52233044189211) (lf 1130525562998865952) (lf 52233044189211) (lf 52233044189211)) (node (lf 3293443) (lf 7305649320498383061004) (lf 3293443) (lf 3293443))) (node (node (lf 7748434236364146507923) (lf 5771788312) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886417590) (lf 8486484164185122619456) (lf 12886417590) (lf 12886417590)) (node (lf 125909316706469) (lf 1130531061630828592) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375413) (lf 8560199058696801173524) (lf 3375413) (lf 3375413))) (node (node (lf 6375596055) (lf 100067101294636) (lf 6375596055) (lf 6375596055)) (node (lf 46734143692805) (lf 1144034160576036954) (lf 46734143692805) (lf 46734143692805)) (node (lf 1126030764498567338) (lf 8191020976244990836744) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3391845) (lf 8191102054232423186464) (lf 3391845) (lf 3391845))) (node (node (lf 1035927981061849222) (lf 14630469684) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6107619411) (lf 1103500665357533196) (lf 6107619411) (lf 6107619411)) (node (lf 8523817079) (lf 891813890416492552) (lf 8523817079) (lf 8523817079)) (node (lf 139647037456408) (lf 999900283486847014) (lf 139647037456408) (lf 139647037456408))))) (node (node (node (node (lf 548875) (lf 9060286516) (lf 972878685991010346) (lf 548875)) (node (lf 90068884478223274941366282) (lf 1035944469373550644) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1098997070630109380) (lf 1130493676490096662) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1693419988130267224) (lf 8560181037701221892104) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 221195) (lf 119852807929867) (lf 221195) (lf 221195)) (node (lf 11879702701) (lf 119860995244116) (lf 11879702701) (lf 11879702701)) (node (lf 53332690034767) (lf 1103509463061299236) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211535) (lf 1044936278015803404) (lf 3211535) (lf 3211535))) (node (node (lf 18143619768341) (lf 1026926274868150296) (lf 18143619768341) (lf 18143619768341)) (node (lf 140200551833759) (lf 1053962166686400584) (lf 140200551833759) (lf 140200551833759)) (node (lf 131407277777063) (lf 1130534361105285182) (lf 131407277777063) (lf 131407277777063)) (node (lf 3178821) (lf 7969741119849947774998) (lf 3178821) (lf 3178821))) (node (node (lf 87046201075363972919787536) (lf 8412580083304722071596) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 98531217821735768159698950) (lf 1130480481410842632) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911023) (lf 8559982879317617229832) (lf 16040911023) (lf 16040911023)) (node (lf 3391859) (lf 7969741127546529169444) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597579) (lf 1026920777309929483) (lf 7969885249331675054128) (lf 1597579)) (node (lf 26941055082509) (lf 116560447045686) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106603593) (lf 1130534358420930582) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056411) (lf 828743704692031500) (lf 2056411) (lf 2056411))) (node (node (lf 385041) (lf 126452897726560) (lf 385041) (lf 385041)) (node (lf 34638307680279) (lf 126458467762266) (lf 34638307680279) (lf 34638307680279)) (node (lf 53332690018337) (lf 1130525563401519142) (lf 53332690018337) (lf 53332690018337)) (node (lf 3424537) (lf 6493929535256949604372) (lf 3424537) (lf 3424537))) (node (node (lf 10671579283) (lf 6443155480) (lf 10671579283) (lf 10671579283)) (node (lf 106115691323553) (lf 8412697198885266473044) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047274597) (lf 1103500669518282826) (lf 7047274597) (lf 7047274597)) (node (lf 3244363) (lf 7453376400973216923670) (lf 3244363) (lf 3244363))) (node (node (lf 8338730055520019054755) (lf 94564443144236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101532535098123534404) (lf 1130507969201946632) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 811091) (lf 7305649318299359805448) (lf 811091) (lf 811091)) (node (lf 3506557) (lf 891813892295540772) (lf 3506557) (lf 3506557)))) (node (node (node (lf 10000343173) (lf 15301640199) (lf 909835988728627270) (lf 10000343173)) (node (lf 792728653582860428) (lf 1116992771199664182) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53332287234073) (lf 1130534358689366042) (lf 53332287234073) (lf 53332287234073)) (node (lf 140203773386943) (lf 7010456379322219577356) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3288604689) (lf 1144050654123114616) (lf 3288604689) (lf 3288604689)) (node (lf 135802102669463) (lf 136355146301546) (lf 135802102669463) (lf 135802102669463)) (node (lf 15504007331) (lf 1130531061228175402) (lf 15504007331) (lf 15504007331)) (node (lf 3309863) (lf 8781397857995132813332) (lf 3309863) (lf 3309863))) (node (node (lf 103364831690892) (lf 1144042956669141016) (lf 103364831690892) (lf 103364831690892)) (node (lf 13624713411) (lf 1144034160575987798) (lf 13624713411) (lf 13624713411)) (node (lf 61030076801099) (lf 828739306377019400) (lf 61030076801099) (lf 61030076801099)) (node (lf 3391835) (lf 7305766421785276301338) (lf 3391835) (lf 3391835))) (node (node (lf 3691307043) (lf 9150620983040286703660) (lf 3691307043) (lf 3691307043)) (node (lf 13624713357) (lf 1130485979237498892) (lf 13624713357) (lf 13624713357)) (node (lf 1859795) (lf 828755799051681800) (lf 1859795) (lf 1859795)) (node (lf 196619) (lf 8560289139485441769508) (lf 196619) (lf 196619)))) (node (node (node (lf 1237127) (lf 1026926277217255488) (lf 8560262132181328658494) (lf 1237127)) (node (lf 11879702695) (lf 119859653066816) (lf 11879702695) (lf 11879702695)) (node (lf 104576584825608357357961242) (lf 1130494776941264932) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3482023) (lf 828753600296828940) (lf 3482023) (lf 3482023))) (node (node (lf 10182981044251920580612) (lf 12214255640) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16644571321) (lf 9371972915721065496640) (lf 16644571321) (lf 16644571321)) (node (lf 1099004218327990436) (lf 138001998348358) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3506485) (lf 8781695095570539806740) (lf 3506485) (lf 3506485))) (node (node (lf 12819112095) (lf 8412535047308448284716) (lf 12819112095) (lf 12819112095)) (node (lf 14295802051) (lf 9150621008329054142554) (lf 14295802051) (lf 14295802051)) (node (lf 7315742765) (lf 5903633718300100444168) (lf 7315742765) (lf 7315742765)) (node (lf 3539301) (lf 882806692772347936) (lf 3539301) (lf 3539301))) (node (node (lf 2617548809) (lf 15704342580) (lf 2617548809) (lf 2617548809)) (node (lf 14698569923) (lf 1130534357749841932) (lf 14698569923) (lf 14698569923)) (node (lf 8523800679) (lf 1044936277747367944) (lf 8523800679) (lf 8523800679)) (node (lf 864785695515344940) (lf 7305793449980110340134) (lf 864785695515344940) (lf 864785695515344940))))) (node (node (node (node (lf 77978150488493595035746308) (lf 119855827861556) (lf 8560262121186212380714) (lf 77978150488493595035746308)) (node (lf 129204361732267) (lf 136347495612468) (lf 129204361732267) (lf 129204361732267)) (node (lf 1098997070629994644) (lf 134702523662358) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 136904835801273) (lf 8560262102494514708488) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1269899) (lf 126452897726550) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 128657088397396) (lf 1466419) (lf 1466419)) (node (lf 69825364451415) (lf 1130496976098770982) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326223) (lf 8191210129628363997196) (lf 3326223) (lf 3326223))) (node (node (lf 48930482233367) (lf 6443040792) (lf 48930482233367) (lf 48930482233367)) (node (lf 1144019871287591070) (lf 136347495694408) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 127008828350631) (lf 1103500669115629636) (lf 127008828350631) (lf 127008828350631)) (node (lf 3342661) (lf 7231916392896497319958) (lf 3342661) (lf 3342661))) (node (node (lf 2617548835) (lf 94563771940908) (lf 2617548835) (lf 2617548835)) (node (lf 15436669062) (lf 1130485978969063432) (lf 15436669062) (lf 15436669062)) (node (lf 1958121) (lf 828750301493461000) (lf 1958121) (lf 1958121)) (node (lf 3424633) (lf 828755800930730020) (lf 3424633) (lf 3424633)))) (node (node (node (lf 7158066364012550996100) (lf 12885426187) (lf 8560262124484747264048) (lf 7158066364012550996100)) (node (lf 11068532859376786243596) (lf 125356540198966) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 66526963769431) (lf 1130496975293464602) (lf 66526963769431) (lf 66526963769431)) (node (lf 1711434936395595868) (lf 7453151215494289850380) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 81605370723245044590002182) (lf 139646433230859) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 65425170161687) (lf 15301640288) (lf 65425170161687) (lf 65425170161687)) (node (lf 1585320401323098144) (lf 1130534359494672422) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3244315) (lf 828750302298767380) (lf 3244315) (lf 3244315))) (node (node (lf 10805797013) (lf 139646433148952) (lf 10805797013) (lf 10805797013)) (node (lf 869299194305118384) (lf 1117009263874277460) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 66527500738633) (lf 1103503968992739416) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375445) (lf 8781541974282720559126) (lf 3375445) (lf 3375445))) (node (node (lf 6778429477) (lf 1144008871808516140) (lf 6778429477) (lf 6778429477)) (node (lf 58829979639883) (lf 1130512367248523272) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023669) (lf 6272640657369000624136) (lf 2023669) (lf 2023669)) (node (lf 3408255) (lf 7969849213937586257956) (lf 3408255) (lf 3408255)))) (node (node (node (lf 11074117765) (lf 15435874315) (lf 1071965575314260038) (lf 11074117765)) (node (lf 1433647) (lf 8412670160794827784246) (lf 1433647) (lf 1433647)) (node (lf 16644776148) (lf 1130500274231050272) (lf 16644776148) (lf 16644776148)) (node (lf 1148555359906676926) (lf 8191048000041778364428) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1812127763) (lf 94563771711512) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322663) (lf 1035933474257174592) (lf 135802505322663) (lf 135802505322663)) (node (lf 59930430971973) (lf 1103489672657010736) (lf 59930430971973) (lf 59930430971973)) (node (lf 3195179) (lf 7305703368091958116372) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 864785690750517292) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 139646433230934) (lf 14161600707) (lf 14161600707)) (node (lf 109412288167125515646877738) (lf 5534689829625983565832) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3342687) (lf 7231862355198526914592) (lf 3342687) (lf 3342687))) (node (node (lf 30239724199971) (lf 9372062976718496792620) (lf 30239724199971) (lf 30239724199971)) (node (lf 6375989323) (lf 1130494775330652172) (lf 6375989323) (lf 6375989323)) (node (lf 991349) (lf 7010555456314998652936) (lf 991349) (lf 991349)) (node (lf 9328721944) (lf 7305703377987562766374) (lf 9328721944) (lf 9328721944)))) (node (node (node (lf 4899020805) (lf 119856096297032) (lf 8560262135479863541828) (lf 4899020805)) (node (lf 12819226795) (lf 128655746220096) (lf 12819226795) (lf 12819226795)) (node (lf 122610245066907) (lf 1130500274499485732) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 8560036924712169029644) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 589848) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 116554004594760) (lf 1564735) (lf 1564735)) (node (lf 61029942616135) (lf 138003206307928) (lf 61029942616135) (lf 61029942616135)) (node (lf 3522871) (lf 7969714098252183502870) (lf 3522871) (lf 3522871))) (node (node (lf 14966579355) (lf 116559775957036) (lf 14966579355) (lf 14966579355)) (node (lf 14295801989) (lf 1117018059967332448) (lf 14295801989) (lf 14295801989)) (node (lf 61030076833871) (lf 6493929528659879837704) (lf 61030076833871) (lf 61030076833871)) (node (lf 3457383) (lf 1044936279357980704) (lf 3457383) (lf 3457383))) (node (node (lf 7046750217) (lf 1026926274868150324) (lf 7046750217) (lf 7046750217)) (node (lf 51132995625029) (lf 1130493676355878932) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798647) (lf 7453340364479616499720) (lf 7986798647) (lf 7986798647)) (node (lf 1035922481624170540) (lf 7969885243834116915238) (lf 1035922481624170540) (lf 1035922481624170540))))) (node (node (node (node (lf 1335429) (lf 125353654517812) (lf 909828291610361904) (lf 1335429)) (node (lf 1053937981860438154) (lf 125351037239348) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 47834326425623) (lf 1130511268676403222) (lf 47834326425623) (lf 47834326425623)) (node (lf 9187586568371679461560) (lf 8781695088973470040072) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 9887652990688889487364) (lf 139646433148939) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282388643) (lf 786518) (lf 12282388643) (lf 12282388643)) (node (lf 105785658223678075989245982) (lf 138001058676774) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326229) (lf 8560181039900245147660) (lf 3326229) (lf 3326229))) (node (node (lf 48929945329673) (lf 139646433034264) (lf 48929945329673) (lf 48929945329673)) (node (lf 175926223028272) (lf 1144039658134208584) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870068535266394278) (lf 1130534361507938372) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260743) (lf 882806692101259286) (lf 3260743) (lf 3260743))) (node (node (lf 11476967587) (lf 1116987273641525292) (lf 11476967587) (lf 11476967587)) (node (lf 40136939708425) (lf 1130493675550572552) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973810352) (lf 8191075019440519381000) (lf 15973810352) (lf 15973810352)) (node (lf 3539321) (lf 828759099465662500) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630585349) (lf 14227767307) (lf 891817192172601406) (lf 4630585349)) (node (lf 103915460059301) (lf 139650191573046) (lf 103915460059301) (lf 103915460059301)) (node (lf 66526426882073) (lf 1130507970409906202) (lf 66526426882073) (lf 66526426882073)) (node (lf 2089087) (lf 8781316788803793485836) (lf 2089087) (lf 2089087))) (node (node (lf 1433735) (lf 1053968765702455398) (lf 1433735) (lf 1433735)) (node (lf 11437512780695877238806) (lf 17046683744) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7181492323) (lf 1130507971483648042) (lf 7181492323) (lf 7181492323)) (node (lf 3178785) (lf 7969732111551181389844) (lf 3178785) (lf 3178785))) (node (node (lf 12684845205) (lf 125351037239320) (lf 12684845205) (lf 12684845205)) (node (lf 869298094524989600) (lf 9150621005030519259220) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15638257893) (lf 1130534363252768862) (lf 15638257893) (lf 15638257893)) (node (lf 3490133) (lf 8781388854094412939290) (lf 3490133) (lf 3490133))) (node (node (lf 94569074278532) (lf 8634058105779951190060) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175328519692063694858) (lf 972852294557827080) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2007219) (lf 7231871349203642138632) (lf 2007219) (lf 2007219)) (node (lf 3539327) (lf 8191237164420267802660) (lf 3539327) (lf 3539327)))) (node (node (node (lf 13221798021) (lf 15704612970) (lf 999917876880851032) (lf 13221798021)) (node (lf 7449485359) (lf 9371927874227233570870) (lf 7449485359) (lf 7449485359)) (node (lf 2031833) (lf 1130511269347491872) (lf 2031833) (lf 2031833)) (node (lf 3227907) (lf 8781370831999322030092) (lf 3227907) (lf 3227907))) (node (node (lf 12013723795) (lf 1116987273641295896) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 981890277923536960) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 107598678058756990325784612) (lf 1130514568956166192) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3391789) (lf 972878684514615316) (lf 3391789) (lf 3391789))) (node (node (lf 2080595991) (lf 981879282806980652) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 1144050653250650198) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407411765419) (lf 828743704423596040) (lf 131407411765419) (lf 131407411765419)) (node (lf 3490145) (lf 6494001599448057430048) (lf 3490145) (lf 3490145))) (node (node (lf 127005875298467) (lf 12885426228) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449862223) (lf 1130507969470382092) (lf 7449862223) (lf 7449862223)) (node (lf 2040053) (lf 8191147077034557440008) (lf 2040053) (lf 2040053)) (node (lf 9328918552) (lf 882806693175001126) (lf 9328918552) (lf 9328918552)))) (node (node (node (lf 79791760533807327459983364) (lf 128651921014856) (lf 8191327255104513048646) (lf 79791760533807327459983364)) (node (lf 16040583343) (lf 704584) (lf 16040583343) (lf 16040583343)) (node (lf 1126021967331868826) (lf 1103489671851704356) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326217) (lf 7453250294686092181516) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546408279848181766) (lf 786456) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11732696719620923834398) (lf 1117009263874179144) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 108203214782563847118798918) (lf 138004280049768) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3309887) (lf 6493992586751244533782) (lf 3309887) (lf 3309887))) (node (node (lf 8191210140627843104918) (lf 125355869110316) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1630279) (lf 1144050653250650208) (lf 1630279) (lf 1630279)) (node (lf 13503516619794991923246) (lf 7453160220494521352200) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3457387) (lf 8560181050895361425440) (lf 3457387) (lf 3457387))) (node (node (lf 7046832137) (lf 116553870278708) (lf 7046832137) (lf 7046832137)) (node (lf 102762974726248130400632852) (lf 138001058529300) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130743) (lf 7305793433487435923464) (lf 16712130743) (lf 16712130743)) (node (lf 1116987274916986924) (lf 8191327237512327004198) (lf 1116987274916986924) (lf 1116987274916986924)))))) (node (node (node (node (node (lf 155655) (lf 1138740) (lf 7305703380186586021930) (lf 155655)) (node (lf 58827026571307) (lf 116554004594740) (lf 58827026571307) (lf 58827026571307)) (node (lf 119311307530389) (lf 1130534358286712852) (lf 119311307530389) (lf 119311307530389)) (node (lf 13872496543863466164312) (lf 7453376393276635529224) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1122438) (lf 116557293027412) (lf 8560289168072744091736) (lf 1122438)) (node (lf 3288702993) (lf 15704342600) (lf 3288702993) (lf 3288702993)) (node (lf 6510321749) (lf 1130514568150859812) (lf 6510321749) (lf 6510321749)) (node (lf 3293453) (lf 7305703363693911605260) (lf 3293453) (lf 3293453))) (node (node (lf 100065692762246) (lf 17046683672) (lf 100065692762246) (lf 100065692762246)) (node (lf 140200686117039) (lf 136347495612488) (lf 140200686117039) (lf 140200686117039)) (node (lf 128108608643271) (lf 1130525565012131902) (lf 128108608643271) (lf 128108608643271)) (node (lf 3506497) (lf 828753600967917590) (lf 3506497) (lf 3506497))) (node (node (lf 10625612834976808763408) (lf 864785691287486508) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 98530627489893313900199942) (lf 137999850315814) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17114718443) (lf 828747002958528520) (lf 17114718443) (lf 17114718443)) (node (lf 3342703) (lf 6494001601647080685604) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597575) (lf 12214951990) (lf 7305793455477668479024) (lf 1597575)) (node (lf 26941055131661) (lf 1144050653250650164) (lf 26941055131661) (lf 26941055131661)) (node (lf 103367511405016791359471638) (lf 1130525562327777302) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1007707) (lf 6124985642184786214924) (lf 1007707) (lf 1007707))) (node (node (lf 1155205) (lf 1144034160575987723) (lf 1155205) (lf 1155205)) (node (lf 1387172460461588500) (lf 17046683734) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 17047478430) (lf 1130514568285077542) (lf 17047478430) (lf 17047478430)) (node (lf 3293463) (lf 8781623033578455236620) (lf 3293463) (lf 3293463))) (node (node (lf 10404368998033136959498) (lf 1117009263874179096) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691421873) (lf 116554675699796) (lf 106115691421873) (lf 106115691421873)) (node (lf 1908841) (lf 1130531063107223622) (lf 1908841) (lf 1908841)) (node (lf 3490121) (lf 7305766419586253045782) (lf 3490121) (lf 3490121))) (node (node (lf 15235080355) (lf 8412670155297269645356) (lf 15235080355) (lf 15235080355)) (node (lf 48933166948361) (lf 1130500272620437512) (lf 48933166948361) (lf 48933166948361)) (node (lf 1007715) (lf 828752500516749320) (lf 1007715) (lf 1007715)) (node (lf 3416479) (lf 7969786163542802956324) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630683653) (lf 786439) (lf 999906881764573252) (lf 4630683653)) (node (lf 103915728511117) (lf 100062001168438) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972287513) (lf 1130525562596212762) (lf 48933972287513) (lf 48933972287513)) (node (lf 14093884496544365527102) (lf 6125012663782550487052) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3288473613) (lf 1144040757645852683) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091735) (lf 128658296356966) (lf 105015777091735) (lf 105015777091735)) (node (lf 15369789603) (lf 1130514568553513002) (lf 15369789603) (lf 15369789603)) (node (lf 3211559) (lf 7305658332095684329492) (lf 3211559) (lf 3211559))) (node (node (lf 12684796045) (lf 1053967664244621336) (lf 12684796045) (lf 12684796045)) (node (lf 5570617411) (lf 1035947767908483158) (lf 5570617411) (lf 5570617411)) (node (lf 1925227) (lf 6051162634893771505672) (lf 1925227) (lf 1925227)) (node (lf 3490135) (lf 8781442897289941483546) (lf 3490135) (lf 3490135))) (node (node (lf 125355869642884) (lf 8634103141776224976940) (lf 125355869642884) (lf 125355869642884)) (node (lf 1053962173196812426) (lf 1130534357481406472) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2056419) (lf 8560036922513145774088) (lf 2056419) (lf 2056419)) (node (lf 9060122648) (lf 8191327236412815376420) (lf 9060122648) (lf 9060122648)))) (node (node (node (lf 319495) (lf 17046790270) (lf 8560172060188781084734) (lf 319495)) (node (lf 7449468967) (lf 12885491776) (lf 7449468967) (lf 7449468967)) (node (lf 52232909905947) (lf 1130531060557086752) (lf 52232909905947) (lf 52232909905947)) (node (lf 3318163) (lf 7969732107153134878732) (lf 3318163) (lf 3318163))) (node (node (lf 1220629) (lf 6442876952) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 9371927879724791709760) (lf 136352328261814) (lf 136352328261814)) (node (lf 128108474179749) (lf 1130534360165761072) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391797) (lf 8560262109091584475156) (lf 3391797) (lf 3391797))) (node (node (lf 6375858207) (lf 819749695013699628) (lf 6375858207) (lf 6375858207)) (node (lf 11953868501719538221060) (lf 8486529214475047567450) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1126029114627145898) (lf 8559955857719852957704) (lf 1126029114627145898) (lf 1126029114627145898)) (node (lf 3424613) (lf 8560036935707285307424) (lf 3424613) (lf 3424613))) (node (node (lf 1035927981531652230) (lf 786484) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14698586323) (lf 1130525561656688652) (lf 14698586323) (lf 14698586323)) (node (lf 8121147495) (lf 909828288926007304) (lf 8121147495) (lf 8121147495)) (node (lf 11543085063) (lf 1044936279760633894) (lf 11543085063) (lf 11543085063))))) (node (node (node (node (lf 286739) (lf 9328721972) (lf 999900283755282474) (lf 286739)) (node (lf 10994736874783114616842) (lf 1117009263874179124) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1098997070630109332) (lf 1130494776001740822) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 136905775456473) (lf 8781541966586139164680) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 352267) (lf 9060483158) (lf 352267) (lf 352267)) (node (lf 12953460911) (lf 14227865684) (lf 12953460911) (lf 12953460911)) (node (lf 69825498701915) (lf 1130531060825522212) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244303) (lf 1071957875780075532) (lf 3244303) (lf 3244303))) (node (node (lf 13745439023113) (lf 1116998268757737496) (lf 13745439023113) (lf 13745439023113)) (node (lf 864796144030826654) (lf 1144034160575987784) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 135805324288199) (lf 1103490773510832196) (lf 135805324288199) (lf 135805324288199)) (node (lf 3195205) (lf 8191102048734865047574) (lf 3195205) (lf 3195205))) (node (node (lf 12953329823) (lf 8633941012189639344172) (lf 12953329823) (lf 12953329823)) (node (lf 13356253318) (lf 1103463281693196296) (lf 13356253318) (lf 13356253318)) (node (lf 17114718383) (lf 6051252706886319079432) (lf 17114718383) (lf 17114718383)) (node (lf 3252619) (lf 8191102056431446442020) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335443) (lf 1035927978913873974) (lf 8191246178216592326704) (lf 1335443)) (node (lf 11068262641749675245580) (lf 12214517814) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 66526426882133) (lf 1130491477735243802) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007725) (lf 7010429357724455305228) (lf 1007725) (lf 1007725))) (node (node (lf 647185) (lf 128651921014880) (lf 647185) (lf 647185)) (node (lf 30239992635415) (lf 128657491050586) (lf 30239992635415) (lf 30239992635415)) (node (lf 1585320401457348696) (lf 1103509463195516966) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3490073) (lf 828744804740546580) (lf 3490073) (lf 3490073))) (node (node (lf 14698143899) (lf 125351037157400) (lf 14698143899) (lf 14698143899)) (node (lf 106115557171377) (lf 9150566961834990714964) (lf 106115557171377) (lf 106115557171377)) (node (lf 66527500755017) (lf 1130525565817438282) (lf 66527500755017) (lf 66527500755017)) (node (lf 3260747) (lf 7969885235038023893014) (lf 3260747) (lf 3260747))) (node (node (lf 1351717) (lf 1026915279752052780) (lf 1351717) (lf 1351717)) (node (lf 12101532535098123534344) (lf 1103489669972656136) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 811059) (lf 7969732104954111623176) (lf 811059) (lf 811059)) (node (lf 3539325) (lf 972878685588357156) (lf 3539325) (lf 3539325)))) (node (node (node (lf 11074084997) (lf 15301640203) (lf 972886383511928902) (lf 11074084997)) (node (lf 846773498580123788) (lf 1144014369366540342) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 66526963769369) (lf 1130493677161185312) (lf 66526963769369) (lf 66526963769369)) (node (lf 1148555360443678942) (lf 7305604284502109274124) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1204243) (lf 94561490010136) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 139653681234026) (lf 105015642841255) (lf 105015642841255)) (node (lf 15772442819) (lf 1130534359763107882) (lf 15772442819) (lf 15772442819)) (node (lf 3408169) (lf 6494019607249497178132) (lf 3408169) (lf 3408169))) (node (node (lf 103364428988556) (lf 1144050653250650136) (lf 103364428988556) (lf 103364428988556)) (node (lf 14161584323) (lf 125351037239382) (lf 14161584323) (lf 14161584323)) (node (lf 61030076801067) (lf 7305541231908302716936) (lf 61030076801067) (lf 61030076801067)) (node (lf 3440987) (lf 7453340374375221149722) (lf 3440987) (lf 3440987))) (node (node (lf 3691372583) (lf 9371981911925203976236) (lf 3691372583) (lf 3691372583)) (node (lf 1613965) (lf 1130488178260787212) (lf 1613965) (lf 1613965)) (node (lf 1859763) (lf 7305676339897124077576) (lf 1859763) (lf 1859763)) (node (lf 1138712) (lf 8781695104366632828964) (lf 1138712) (lf 1138712)))) (node (node (node (lf 1368199) (lf 1035933476472012864) (lf 7969885260326791331908) (lf 1368199)) (node (lf 12819243183) (lf 12885688384) (lf 12819243183) (lf 12819243183)) (node (lf 104576584825608357357895706) (lf 1103475378200330276) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3514795) (lf 7010510422517748121612) (lf 3514795) (lf 3514795))) (node (node (lf 14295408787) (lf 100062001020952) (lf 14295408787) (lf 14295408787)) (node (lf 12953559213) (lf 9371981922920320254016) (lf 12953559213) (lf 12953559213)) (node (lf 1099005867796758692) (lf 134703731900490) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3522869) (lf 7305604289999667413014) (lf 3522869) (lf 3522869))) (node (node (lf 14966595743) (lf 9150404810258172526636) (lf 14966595743) (lf 14966595743)) (node (lf 15369543875) (lf 9371981937213971415130) (lf 15369543875) (lf 15369543875)) (node (lf 7315693613) (lf 6051207670890045292552) (lf 7315693613) (lf 7315693613)) (node (lf 3359079) (lf 891813892027105312) (lf 3359079) (lf 3359079))) (node (node (lf 7046750245) (lf 16643981364) (lf 7046750245) (lf 7046750245)) (node (lf 14698569875) (lf 1130485979774369812) (lf 14698569875) (lf 14698569875)) (node (lf 8523800663) (lf 1071957875511640072) (lf 8523800663) (lf 8523800663)) (node (lf 94567328710700) (lf 7969876236634862157862) (lf 94567328710700) (lf 94567328710700))))) (node (node (node (node (lf 1106053) (lf 119856096297012) (lf 8781623050071129653290) (lf 1106053)) (node (lf 129204227498147) (lf 1026940568519524404) (lf 129204227498147) (lf 129204227498147)) (node (lf 52232775721031) (lf 138001058545686) (lf 52232775721031) (lf 52232775721031)) (node (lf 1121531563521933528) (lf 8781623031379431981064) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1400971) (lf 126450683002891) (lf 1400971) (lf 1400971)) (node (lf 3691421747) (lf 136353669906516) (lf 3691421747) (lf 3691421747)) (node (lf 69825364451407) (lf 1130500274633703462) (lf 69825364451407) (lf 69825364451407)) (node (lf 3195157) (lf 8781505939988143390732) (lf 3195157) (lf 3195157))) (node (node (lf 48929945346057) (lf 125351037042712) (lf 48929945346057) (lf 48929945346057)) (node (lf 1144019320927797406) (lf 139646433230920) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 135805726941351) (lf 1130525565414785092) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162439) (lf 7305703369191469744150) (lf 3162439) (lf 3162439))) (node (node (lf 2885984291) (lf 981879282807144492) (lf 2885984291) (lf 2885984291)) (node (lf 126457193447558) (lf 1130488177992351752) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040927409) (lf 7231844327605877866504) (lf 16040927409) (lf 16040927409)) (node (lf 3449251) (lf 7305676355290286866468) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 12886040640) (lf 8781623053369664536624) (lf 872488965)) (node (lf 97318390292645) (lf 126456051843126) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287348761) (lf 1130500273828397082) (lf 53332287348761) (lf 53332287348761)) (node (lf 2056381) (lf 7969660049559096819724) (lf 2056381) (lf 2056381))) (node (node (lf 1302667) (lf 1035953267681312868) (lf 1302667) (lf 1302667)) (node (lf 65424633159703) (lf 15435874400) (lf 65424633159703) (lf 65424633159703)) (node (lf 1859683) (lf 1130500274902138922) (lf 1859683) (lf 1859683)) (node (lf 3277083) (lf 7969714097152671875092) (lf 3277083) (lf 3277083))) (node (node (lf 10805797005) (lf 119853210615832) (lf 10805797005) (lf 10805797005)) (node (lf 869299194305118368) (lf 1144030862041153620) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8121032805) (lf 1103509466550960216) (lf 8121032805) (lf 8121032805)) (node (lf 3391829) (lf 8560262110191096102934) (lf 3391829) (lf 3391829))) (node (node (lf 55528894341157) (lf 981879283209945132) (lf 55528894341157) (lf 55528894341157)) (node (lf 58829979607107) (lf 1130514566271811592) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056437) (lf 6494001586253917896712) (lf 2056437) (lf 2056437)) (node (lf 3441023) (lf 8560145024297365651492) (lf 3441023) (lf 3441023)))) (node (node (node (lf 13221601413) (lf 15436177510) (lf 972888582535184458) (lf 13221601413)) (node (lf 3288719403) (lf 9150539923744552026166) (lf 3288719403) (lf 3288719403)) (node (lf 1777876) (lf 134702523744288) (lf 1777876) (lf 1777876)) (node (lf 3187075) (lf 8781343810401557757964) (lf 3187075) (lf 3187075))) (node (node (lf 10134659219) (lf 981879282806915096) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 954868680561950784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 57731139018789) (lf 1130511270421233712) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260715) (lf 7453277320681902964756) (lf 3260715) (lf 3260715))) (node (node (lf 2214846487) (lf 94562832252972) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 1144039658134208598) (lf 15235342531) (lf 15235342531)) (node (lf 109412288176132714901618730) (lf 5682263782215928414216) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3375457) (lf 7305649331493499338784) (lf 3375457) (lf 3375457))) (node (node (lf 88859811120685952352403462) (lf 100062001020980) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 1130496974353940492) (lf 7449731147) (lf 7449731147)) (node (lf 958565) (lf 7231916385199915925512) (lf 958565) (lf 958565)) (node (lf 9060401176) (lf 7969786164642314584102) (lf 9060401176) (lf 9060401176)))) (node (node (node (lf 1677860873) (lf 9060483144) (lf 8781623064364780814404) (lf 1677860873)) (node (lf 16040452267) (lf 136352327729216) (lf 16040452267) (lf 16040452267)) (node (lf 122610245001371) (lf 134702523777060) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 8781397853597086302220) (lf 3211529) (lf 3211529))) (node (node (lf 47832447000599) (lf 14227767320) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356211759) (lf 116554675683400) (lf 35738356211759) (lf 35738356211759)) (node (lf 61029942616103) (lf 134705074077790) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211583) (lf 8191075027137100775446) (lf 3211583) (lf 3211583))) (node (node (lf 12819095703) (lf 11543429164) (lf 12819095703) (lf 12819095703)) (node (lf 15369543813) (lf 1144039658134208608) (lf 15369543813) (lf 15369543813)) (node (lf 69826438324303) (lf 828744803935240200) (lf 69826438324303) (lf 69826438324303)) (node (lf 3359083) (lf 7305793446681575456800) (lf 3359083) (lf 3359083))) (node (node (lf 3288637449) (lf 1035933474257109044) (lf 3288637449) (lf 3288637449)) (node (lf 48933972254741) (lf 1130494775867523092) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986667575) (lf 7969849198544423469064) (lf 7986667575) (lf 7986667575)) (node (lf 1053936879865249836) (lf 8191246172719034187814) (lf 1053936879865249836) (lf 1053936879865249836))))) (node (node (node (node (lf 1597573) (lf 126452897726516) (lf 972878686393663536) (lf 1597573)) (node (lf 1053936882281627786) (lf 136347495694388) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 52232641372183) (lf 1103490770423824406) (lf 52232641372183) (lf 52232641372183)) (node (lf 1121530463204868280) (lf 5534689831825006821388) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1206973497100812292) (lf 1026940571136852058) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12282388627) (lf 15301640278) (lf 12282388627) (lf 12282388627)) (node (lf 140202699612319) (lf 1130507971215212582) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162391) (lf 8781541968785162420236) (lf 3162391) (lf 3162391))) (node (node (lf 48930482233353) (lf 116554004594712) (lf 48930482233353) (lf 48930482233353)) (node (lf 175926223028256) (lf 1117019159478976584) (lf 175926223028256) (lf 175926223028256)) (node (lf 8781695141208057757862) (lf 1130514570432561222) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3293511) (lf 891813891356016662) (lf 3293511) (lf 3293511))) (node (node (lf 12013838499) (lf 1144008871808401452) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745223) (lf 1130494775062216712) (lf 57730333745223) (lf 57730333745223)) (node (lf 1007735) (lf 8560009900915381501960) (lf 1007735) (lf 1007735)) (node (lf 3187075) (lf 7010555471708161441828) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409392645) (lf 704523) (lf 972881985465417790) (lf 1409392645)) (node (lf 95119232770189) (lf 8043645207327418089526) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287332425) (lf 1130511268944838682) (lf 53332287332425) (lf 53332287332425)) (node (lf 69826438225983) (lf 6272568601973985820684) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1433759) (lf 1053968765970890854) (lf 1433759) (lf 1433759)) (node (lf 105015777091763) (lf 126459138850916) (lf 105015777091763) (lf 105015777091763)) (node (lf 6913024035) (lf 1103489672254357546) (lf 6913024035) (lf 6913024035)) (node (lf 3211553) (lf 6272640663966070390804) (lf 3211553) (lf 3211553))) (node (node (lf 12684845197) (lf 126450683084824) (lf 12684845197) (lf 12684845197)) (node (lf 1597507) (lf 9150639019429028773972) (lf 1597507) (lf 1597507)) (node (lf 136904835916005) (lf 1103512766159634536) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539285) (lf 828753601236353050) (lf 3539285) (lf 3539285))) (node (node (lf 125355869642914) (lf 9150566939844758159404) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291233317385788735498) (lf 1130522262853320712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056439) (lf 7305658325498614562824) (lf 2056439) (lf 2056439)) (node (lf 9059893259) (lf 7453376408669798318116) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 7231862348606289805445) (lf 16643981323) (lf 1044953873154637912) (lf 7231862348606289805445)) (node (lf 3154468903) (lf 1026920777310273590) (lf 3154468903) (lf 3154468903)) (node (lf 16644776148) (lf 1130512368859136032) (lf 16644776148) (lf 16644776148)) (node (lf 3252619) (lf 6125057699778824273932) (lf 3252619) (lf 3252619))) (node (node (lf 14161207443) (lf 1144008871808172056) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1026926274868330560) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 107598678076771388835266596) (lf 1103500667773452336) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457325) (lf 8560172037099036901396) (lf 3457325) (lf 3457325))) (node (node (lf 4228112411) (lf 94564442865708) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 1026940568519573594) (lf 1613893) (lf 1613893)) (node (lf 129207851638955) (lf 7305577260705321746440) (lf 129207851638955) (lf 129207851638955)) (node (lf 3514795) (lf 828753601639006240) (lf 3514795) (lf 3514795))) (node (node (lf 127005875364007) (lf 589876) (lf 127005875364007) (lf 127005875364007)) (node (lf 1728595) (lf 1130511268005314572) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 8560081958509419560968) (lf 2007269) (lf 2007269)) (node (lf 125353386082328) (lf 891813892429758502) (lf 125353386082328) (lf 125353386082328)))) (node (node (node (lf 9195012228) (lf 136348502523976) (lf 8560262136579375169606) (lf 9195012228)) (node (lf 8781505959783715651750) (lf 14630469704) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1126021967331803290) (lf 1130511269615927332) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3178765) (lf 7969759128750899150860) (lf 3178765) (lf 3178765))) (node (node (lf 84023517546408279781031942) (lf 15301640216) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 96114251527134608588390430) (lf 1144030862041055304) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 108203214782563847118798886) (lf 138004682702958) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326271) (lf 7231862349700968775702) (lf 3326271) (lf 3326271))) (node (node (lf 1318945) (lf 126455380754476) (lf 1318945) (lf 1318945)) (node (lf 47833655337027) (lf 9150621013826612281444) (lf 47833655337027) (lf 47833655337027)) (node (lf 13503584176538449985582) (lf 7969669054559328321544) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3211631) (lf 8191327234213792120864) (lf 3211631) (lf 3211631))) (node (node (lf 1333122667527847972) (lf 6443040820) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 102762974708232082422267924) (lf 1130507970007253012) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 17114783975) (lf 7969876220142187741192) (lf 17114783975) (lf 17114783975)) (node (lf 1144008872412823596) (lf 8560262118987189125158) (lf 1144008872412823596) (lf 1144008872412823596)))))))
set_option maxRecDepth 524288 in
private def p35420 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2148ae91530c6e44fc8b1c173029944fe042915d04de18a489f8314a2c31e84359515f81aa11a4093515d8c6e18ac8adc24f04a6025c13a9156a2b3094c8abc19d044145563cf87168e5f1acc331c7a10d19002609386b30d6e196c331868d0e5e02d400483b8a2a705b4314826f065a0c52042c08519fd454635b87830e5d453e35e8188a2970354032914aa27b172c2df806d00de0b744e94085a276333c314808500d602ec05e8bc7062a45241948c69225e339a042d13d22920214673832905254526314816d06560c52042d13b199e02141128c93044e2fb489e8c69228a2f1c897c063019a44bc12b808f229205ec0bb81731a7a30b462691250226453606a80b522971a2c346868f0cae196c32f86bd0d661a8c0c48127091603ea8a4c629062e0b148a3c1f11969451602a807ea28705cc88b513da276333c042826f19ce0894649822717da09e465a8055227307c403f8bc6a24f1a943c186ca8d2f1a7c3cf867481631e8434b4085a27233fc1948ce70162021431481bf192607ac65a9127058a0c5a89cc0b10c52449c18a40b1816244e489e5127810a09e41378cb519ce07ac0df8c92816318b4058862b02f605dc0b9816d1a7a30b462680d5224e34cc86f8d2b083e26aa8a0cc69065633fa89ec62d0c5618a40bd817702e634f46168c4d08d234cc86f913d1a5544fe1948cfea27b107c4da513b8c5644c604b9130a27305ec69e8495091e26b289bc04b00fd1de63d38778a26b0b1c08151338d9a02d43338692a25718b4895513184ea0872058d12f18d202c4626815d185a26e467f41bf837e00740e349b98c520b1c1958310816344bc6348153016202ac04289b90c5a02540998135026e006c01780cf01b6301c5f68c2d007e0274341865f0d32070464981b501d6043c891512f82a618b40aa8157189a30b4896c095225519ae2548d3c810b19ac4e98084a257036c09951298f3e1a2a893cc4d224a023431b8469024e053435b86630e5e0ee41a183cf1a394496316862b07b20f5469ccd2b21be34ca4e9c629017602f418b408593a609e41378cb519ce07c40428bc693a719ac3148311010a2f1c67f832919ce07c40fb8cb51363324c3ffc19b03c119b60f88ce68cd719ac5e3806b010919ae33585bf0b6e19b46a08619058a07d465a4673881603ca336c66b1362185467f466b9a7219b431489d50c56274431082f50ce62f1c29e89cd097a17b43ff87730cd61edc32147ff8a4e449c27f46738ff6021633980848cdb149c4d884290c52188417a91250cda17a44da46738b8e16dc027805109d919b617a8621136210a429391250c52267c31589d30ffe181c3c887990ce619b43b787250a7a273c25e84ff224e2f1c2e385b707620d7c041804f09d9449e0f8859b19cd44962f28643223b42743034d39936210a431686290c42171c2db82f509d613a488e8d39132e267c2f286430f620dcc339899313321d5c242848f095d34e602e91231a82171c2df83a31a5634e485e511d8b8e35042df899d0a66273469cd11b0a3926c62e385bf0b6e34e44d8911d09d613a430b8d4100ba26741d59123a1722f1a88ec9b10c56150c88e89d0a243007c01981bca23b149c4d88d390c5226744ea853d139a17b425e911d0f6e19ac3b984fd07420e645e38d1d223f014485c511d8c52275431082f50c8544663d886730f471e8c31a49b1a23226c288bc62d1717025409949b1a23634e42e385bf05ea30b45c58d410a3a18b431489b10832445a4d8c53113612e2e5c586290c42149c84f899f0c5234e421c89b4a13f179484f511b858a33fa88cc2c719fd26e631689b90c52272c4e0848f222f34f4189c17b09490c4618980bf06211bd62c586508ce319c437a41a7834a069c2e9511585e2444e2f0863aa223179c2978606a207179488146e78f4e1b9a887c5f30706108a886c17b094d442e2fe85dd05c6186a87dc5dd21f544260d08034a20f17c43225105830a0c7a378c7b30de1440e3118644a1a31ec43d986e48dd30a8c31a90d10dd1182e2ea860aa203177431d50ff81ee0aea87ec29703a60ae239cc7970e711abe31485f90ca119be33786ae8e971d2c3d98790a1f7150430b47418f661d0287cc7970dd143de14780c0a1eb06ac13b821aa1e717dc21b80f7084943c62e385b9215d43be13a8218a1db09cc10d50eb8c0e43a625790e78f2a1e5c3ad50e58bbe13a2871c5d9085a0f841fd50e1833a08f410c50df81320d4c1e350dd82f2128a86dc62921b30bbc31d50d78e3a143e3c186a48a0f141c28785d2a1ab175c27090d38c6a1d9c868c7970f5106860cf81a10ba5433e038838ea19b026431583c6a19717e425050c98c2a117a863c16f094518762fd861ca18b118431490bb217d187e2ee861ea18717742fc861aa18318a43158acea17f2edc2348bc0a17b01c41a58390a17705bc25250b980d6020285bc635063a1e943d38702a16b17242dd90b385e618ea858c5c90b7642be178863aa15b1ecc3d150ab84ee0872854c1a30431429e2ea860909b642963c987658f4e1d92851c5bb0c7542862e885c302e205cc16d509f8c12190c84ec79121371ecc3d850998baa17a421e860aa12f175429d844b0c1942562ea85eb0c15424e1f483eb006942460d1827303d1423e241862709160f94235508d83a607fa303c5d50c0d) (ReplayFast.packedGroup 6 0xc44154914904ea02e4033825d0c5a18ac8b683b3078e473c018914322f602d4347865f0d9207c45d191d7236f066427d81d6a2db45b40f88bb6a2db18a419583110552452413a816d23c6019c12e809123e604dc8b68551236e07c45ca8b9701aa47228dbc62d0c56032c5cb91b7050e26f28e4c0670c5a18a405a868d03e2196c5cb84a90d6642fc093516d98222ff48e4916ca3e702440b6806704ba47bc05a868d0d1e196c32f86d50d4647d46088bfd22da04d48f951f5812209740cc855103e208341138b8ca3e730445fc8ba323e3043c07c51ef8196031c5c651ed83d607c45ce51eb845a089c63851e980d647940b691e780fe46ac00d9116a3cb01ac03f86370036012c8a1814ca3c705dc16391e08cf31e3c33c51e180da04228efc06704ba1a2c05a83d707b607c48ebc62d0c562edc86f8bb4a33346640368177058e26e4081912b0c6e035c0a5519997b646648e9862d0c52303c8ef815702ca475c62851998c560224046808f186632540b99198a3a7032c5cf806b23a5477e5ed8c0f00ca02148ed825d016a1a2c34786570cbe1af435191df192a4784628816d065606428f0d1e1022604345cf91c317ed47868e680650c5a18ac31480f901f60aa41888319031a1284656841f091612446528b7121be154465351df8c56025c13a8221003a00940ce8c6d03ee01fc5cf51dd8226061a8edc62d0c560f5c1ed91d9994e437c65251d7a17632b28eac065016a462407f51d38196031c5cf913717a9473606780d5239947463168629083e12a465651cf8196031c1e58b8ca39b450c6194be18c5a18ac86f83cb17c1472e06680cb173145b6048862d0c5245b461a80b50d1a196c359812708d212a466451c9a276032c0638ba322462f5a8e3c15702ba30ba8e2c22517a5470e02690b8a38318a42e585bf02da452416e8316a37f329c27d8d1ea37b1e8434051bb87962f528dcc62d0c5630cc62184fb21be3102856c5b30c6a42b43c55119a23219128dbd0c5173146d63d086d4a36705548d8c0b5013e46be345879f0cfd46b60368081810246ae31b804b009a053a8d4c3d707b6347a334c721016a19a434a51a78cbe469634780b4a3471e3c38d471f8d9a1d4c38f51a180ce01a4652519f8c6e18a42e585bf05ba0cf4188519d868a107c1c6519b8c5a18a42545199a22e09d48cbc02f0441465613a8220a32704dc62a518f8c5a18ac1eb83db230f337486f8cdaa2a315441a28469077d44ae04a912aa273437c6914bdba272457489d915117b632ea8c2c6a301f145c6316862907ba42ec6644bfd819e03548a18c3497b7021489c915104f201bc31b8629011e461c5ed833d06220c5415482d302a605ec0b98c1718b245c48c2810d00fe01345fe4bdba30e021489c915122ba09e40b6918f17b5464602790b8a31f01bc11380c10c5602643fc855119e1461e89c915119a14606026807ea2c70264060515184f218dc31482c52292458c18b513984f201bc89c819b22a244e413c80850c6e18a48c0815302f605dc0b9816d067a0c441549186a31b462405a5183a30602d28c5c78f0d45461e049911b19a2461c02a9176a2e3097460b8c591876019406a80cd01f245c48c4c6a30f1e1a3a8c3d17b182e46165d5806504ba032c62c8c3b22e2044c06a91838d22143c07c4cfd99fa2eaa8c0c279012601bc0604cfd83fa33f28bfc0b50d260a2c371c6670dc545f68be8c4702ca30228bec15d02c2309a8bdc08d011e30d28b7c19b227f01540de5139a27244fa8b6cc3502ba30428b5c79f0d3d44fe3148279062e0b148b7804b22d944e689c82790126446c037808502a605ec0bb817302da44fc047826322f60784162913722d545ee0378c75181a30c46278c8b019a0f748a6810d02262fd45ce805300fd45e60259176a29b01948a6517780de01fa894c0b5225219d28bac41f01fd45c660b8cf900ca0f7405a516984f201bc8a8c2c503c144fe13c806f03c20b1465d513984f2024c88d80850c5a18ac00e802f0066450c8b7815302f605b41e3913902ee44fa89cc02f2286064c00e863704f2446c125806f011e098c8b48065227245c461b8ce119ba03541ee84690aa20ef48a88126a2e71e0c35b517183ee08948b8807f176d45c6131808f0c5a18ac1eb8551137a083436a865b0d1a02d40668c2f08d2319289ccc751862313c6458c8701aa033489c516f84f201bc3148317058a01fc8b6cc7922d733440fb8baaa2d318dc13c911b049618a48b48317058a0b4c60b5169805e450c019862d0c5605ec0bb83c7182630346048c23184e08942a88469137944fe89f8c1098ff31fc5ce839d190544fe6298cb7186a332466380cd04ba023406a913987ba11a4004511b8c5645aa042c6370c56021489f8093223644e413c9169049645ae0d18220a2d344e48a28cfea2cf13c41c651658632061a8a2c62906520b141885139a236324c89f8cb503da2f1c891c04b2171446e89f8085048a015467391230176446c89c8cb4a2830c641548310a23701bc13c819b22360782897c15d01f1448e89f8085048a339c8978bc70c52448c18a8279228d448e8919140a25f44fc02a90b8a247448c05e9145225e2f1a8a2d13f010a448c13c8cb5048a19b2897d145227d448e0bf913f010a0914673823f199e015431b8629062a0cf48979122a27f)) (q (ReplayFast.packedGroup 6 0x30945f892110232044c5f79203182604ec06c82e104da446c14982510336016449281c301e6149c8fc5211a25601cc90d8c25012a18dc2db85cb0b8e16fc62a8c0b021e2fcc8ef813b01b20b84037826d22360a4c128819b00b2078c0e180f30a7a47e620584e897e301cc90d8c2503fa24949258c66924b044c9258c2a8d3f48445f892170d3e30dc0fe8c4b18762494622c61508b9249634f8c3703ee30c40fe8c4b24222fc402c81f11866066c61d81c309ce21641648c090b6e18ac2e48c45081a045c49289310856250234fd21117e2470c5cb869f23ee1a7c42c85cb0b7e18ac8fc8c0905b60ccc6178113120547e69228c3303ea491a34fc859247e1a7c8fc92450b9616fc16c8c3303ea312c925c61505d9491642c82c9187547e634f923900ee30f40318c0923f2044c1368c2f0526088c0c88c0902c618ac05b816f2236311c61a917b04c24914620841f154549160378859055218b431590df18860f5405a868d0d1e1a4c3d0878f0ea61b5439586a30f0a08340c98013001e078c1df80ff09e2146424a858318991a7e925806310b20aa431686290c56454c1378c2f062a4914064815302ee05ec6048c47022601f433a879f0d3e1ca407e80f9083e002c0088c4121be310c1ea83bf092a2532925c07b24714926038834b071d48fe91f92478b36312a922c03700762f3c921cc3124830914149523f8b6e16fc293861705da30ea91ed153186d48ee3ca8704a46b18ac4f652119876484491a885905da48e4087811d181231141648615186607d462552398c56240a91ad235242148de0d18273044148d642c8c3b0c56240c0878119181230bc1648333246730cc0f88c36a46301540a7522f873a30fa916c62d0c521282332c6d9002a1d4c332522b84da0782914c609244f18d43c987a70f49489637586d18f121b42911c04b02a148863c18690a437486c605811f1729486e08b8115173130966128c6302262efa90bd1c3172d460605d9180a3eb01b406b810690b3486c8fa8c09242e311c0bc862b10b2042290bc62d0c562abc90b90c0a3eb486c895862d0c562abc8608629154612848fa521f84da1ffa90ed0e70961486e3158a39120603dc551520f8c6e02fc0b4920f0525486631483290621485e24a8aa2a42b17943045213986e07c4908c9b9172d483e1228150a41b466464b474d8f4e1d32905c5eb0c120ae40f9831c8f2b1e5c3ca52098d2602d2903cc3d22563062902d15322b9480e60491df17dd48068958c3aa3ff1d1c3af87ba8e6f1e9c39b51fd844232f28f4c62b23d243028fdc62b14e947e66198c3d0b9616fc3158c0905c20ac451c51f7865230ea8f4c2f9147119162f784910c89479668283d71a1945d604a862b22e9474e0b98316a2eb087c10e802f017e445a895c1712255440e01b803917ba04ec5ff50bf8226043c5f9813717951ec63d987b12205262e61a85511885071e140898b17b6071c85f498b838e262c85fcc9d03d607c463c919117552ff685f8b96931709f4314898b038e44f431585930a1a33f40608b87803242e24e9c62d0c5242ea4c5c27d038e44ec14086370c5218ac0a9817302ee05ec0b6859322f60cf48cf851906220aa44c58ced19f20f641418289182e30ec20f80d523a9262e31686291322262c4c4849519f1237e12b82591929197e0328cc9198a2ff40b29174838f0a040e3919904fa47ac8a4857105ea47a48f2865f058a2e1c6078c5123862e7c0fb81fd022631b46588059037a00bc46f465f838e0a048cc91e904fa45248f591c5227645ec31686290c56274c1888317063205ec2c9865f181e32548e98cad00ca095c8bf91d987b20f548ec465f83c2143400e819b2172197c5e281f7191d479613e91e4a3eb125461351eb8c5205dc1638316a3d30a048cc827d0c5205cc8a18317005e006c16290b9173e06f48f3c1f718d947968a486370295477e06c91428cbf07e40fe8b9f173a066c0de41c7838e197c13e914923c9071e32f827d229218dc0e3801b228647b402a814ca26b01b40bb9134838f197c13e81f103e647b45e281c70a7a471e314862b0b25237e31b85b70c4218a42e488df213e237430a814b01e6071c273840c8cbf02bc0a9865f00d6479a8d5cc6102ae308a4dcd1ab2171197e3158981015e054c32f89b9238a445c017801b037a47b28e2d1c71812055460549b9815e197c0a9862d0c5244ac4dc816102aa12a463249b983e22e5a333c15318a605540ab8c352256304232fc0af010a44ec4dc91490172197c0f88ba28cbf15440f881530c5a18ac5ca8bb702ba0f1c5cb8031222d02be14080ae8af7019c34886cb016a15ec0eb465ba3d647145eb40af815e0e460358086815f02148cc81f1015e0f5c1ed91d6815f02148cc80af03e20334033825d23be2e8c04780b50d1a1a4c32d86670e561e1432f822707222e3232fc067010a097404780b50d1e197c364868d0cb61b540cc8629041a15448eb84fb03ae0aa48bf831906210e46047825d07962edc2a8857d09e213ec5da807107220cfc1dd51df8c56025c13a821d22ba08fc8f6516d82f6030232bc62d0c56331c86f8cc4815f466404291e9015e07c45cc40afa3d202bc8b680a922b902be3168629015e02cc1eb83dd07b6475c8ef86570cfe478c8f9d0bb1a5d478e5f091c9806e027a8b6c6290656) (q (ReplayFast.packedGroup 6 0x61c68f82f9255f107c5534c8fa4be0aa45f78123031602fc05d8063191e15449478c7103f6079c66684f10a224674662528f817e02ec3ff4c8f8552323c5f749b1855202fc05d89b0991f02fc05d806303c2079c0cd84f1233a323c6958c930a2207ec6a04c8f8a32459464181fb1a4d30360fb81fd191d2fbe2ba8123031605a40ba81732256054c0318c0f18163064613925f01924a3c608808f04c202d4347878f0e363034154929118461544616916518562fbc0fe8c12a52302fc05d80b700c618b431590df078e3084019833f069a07a460e84f1243f0e741c4521789e2078a606d12b02ea309c9478173183215d4607925f182209840b48c0b0192054c031808f016a1a443c186fb181a304c18d81fd05fe30ac31f9165185930368958175184e4a3c0b98c190aea303c92f8c1104c205a460580c902a6018c04780b50d261d4c3c280bf0176487c606819b03c613c490b863f0b01487e8958175184e4a3c0b98c190aea303c92f8c1104c205a460580c902a6018c04780b50d221e0c37d80bf0c6e06bc0fd8c2b22ca30b431f82ff06322fd41495165817e18a4315850d0b252fbe8958575181e497c6088123031602fc05d80b70c5a18ac90f922b03ce303401981fb078e30ac611850d0aa230b22bac16902ea05cc8958153017e018c2e585bf0c5218ac0e482e117de15d46058c19184e0324132928f22ca4a4405a868f0f1e1b240f68c0d24ba30440cc81d709e2164c616863f14794596895857503e2304a2bac16900e645942ba92a98192472c62a4575a2ca2fbc89581730b9616fc0e482e10246062c0b4817502a602fc03181f103da338462a92810aea1e0c95292aca5470f74892516582e607d48b280bf02d207b40fa929b17de44ac0b985cb0b7e07241708123031605d40a98063254615d43c192ad255205a40ba9299254a34f42cb8d3aa5334a6463352ad8c5a28c2954c06302d207b40fa929b0246062c05f815302ea2fbc95185750f060664047855125524aae2cd8d3aa55309945f7912b02e6172c2df81c905c205a40a980630c5a18a431583dd0c7e02d452e868f0f1e1b240eb84fb254a4a9e63090df18bd4a9636186a502a6018c08980fd09160622951d2a30b36323a951d25d0b363332950c691253f1e0c37d529d98a64974627529b8192166c63352998b2e31a294bc15323b94a562ba87830d86061a5f7c17317de0ac4949c1f103ea472666991658b36342a5f7c17322562fbc0f8920e97df44ac0ba8c27251e05cc60c826502d2302c0648153017e018c94880b50d161e7c33f8bef23922f325f7d12b02ea309c9478173183209940b48c0b0192054c03180bf252202d4345879f0d7a04ec5f7811903da4592948c08f011630449368bcca51f18b431583d507b2308c86f8c20a51b05cc0b48c5b022603240ba8d0702a6018c316862b251a2ffc06880fb083e340c86f8d0501220f5405a528d82e605a462d80c902ea341c0a9806302762f7404580b507aa0f648f18d04a41f334c1588c12a2cb05a48958153181a302c8b2920e8d97054c05f863704a2313c8b282928aeb097c0cc808f0c5218ac34886cb016a075c27885750b26449469e528b8c5209bc8e95289824a493c943d18b0d694a168f48a748cc7005405a86630cb14a0e349820b0db31d4c36c52818c5631d465b9157812e455a163c2c7243149fe62d832905d949f606b927aa4bb067492e410780da041a93dc06d02f2041293cc3c719b949ae0af808d24d549c603680d724e11c463c78710a4ef06fc0e19275833a093a939c0d7226949c60b58104a4df1a541c587218e021c82936c0930c5608ec10e526b85f6049437e87530d7146be8d780b4a4d3015411f9267833a06f2932c68d01691cbe05a872f0249498e06480c318a204dc5ea526181a60344619912b181d497e04b848ca4bb18ac04b8237043d2fc60878bf0a4b709ec2ce521b8522093a8b4c19b22d1309690d8c24a4b3035492bc1132405495630282e8a4a701b40bb8102a4a3018c061809d00fa19e4341524f81aa03e2236c48307ca122c236524d89162dda925c62902e648d6137831497eb02a4128418b90b21a7c5fa818b2256025431b85cb0b7e05a488b81370046481491a52158baa485291cc26d0525446e88b80d902a12fd634f912b2236492c606818b026a2fd40879238a4971a7c42c9237037a44ac2e585bf005e066c8a182e0a47f0a141915237812a18dc316801b00b20154099816902a148d6170848d049e484613680c0a23706bc34f80950c56062c0b49117026e00bc91a81b11302249631b862b04a60944362c26b0441123631592368317018c34f912b012a2164154862d0b9616fc314862b124a0c6490880bf02a605cc0ba82e1223648e403b923f16e2232c9258113240e309c608826105fe1bf43a986930d8a02d4246818aa497018c62d8c6518a6098417f86fd0ea61a4c34380b507aa0f648f18c60a47f18dc0b9833902ea48fc62d8c650c7e49162cc8c68a47f44ac31b8173067205d40899207184e18fc90bc5991859484634f862b217e240a901c0630192055c0c380f923f3462c36050bf8c6e445c06c8151013644ac85f8bef17e3046460549258d3e44ac42c85cb0b7e18a449282db05ba05cc13c8314924b1a7c42c923900e644ac04a86370b6e172c2e385bf2436) (ReplayFast.packedGroup 6 0x47f65f880f50b9616fc17a82e123fa48b4921c1f103ea4aac6705203988e05bc61751fd856247369568629147a12545174bf1840e03d405980bf0c5a172c2df86290c5630cc62891c102de0b8464f8cad17e2467c2348ca721be329420f8a2f05f22a9a8cfc62d0c524ab417c8ab2a33318b45364bf1840e31440b78cad0c5a18a45f88a7914da452e24a8a6a97e3081c0c78c50840f081c5f8914b2332467c15492191939467e1038bf12296473492b519997e2081c8a5817f01ea325c8cf919923bb16548c2c1fd1961452e0bd80c90166054c05b80630c5a18ac8c2914b23ba1b04361878f0f061974351869123fa07c40e781cd186e338404680d5016a00541ea833f24f147f608980c902a6018c0008003006e03ec0f881cf19c202d420f83d517c233728eec153019247728a5d185055205ec90c8cf9229607b463c514b816630ec04681130192054c031925d1976061c8a5825f0d8602d43c183d507b21a148f18cf0a30b05ec08980c90166054c05f806303e249640c581ed186e30c492e92951869440e9238c3698ff0a4419c4c0584462fba5f8c17f01ea02cc916817c840f0c645f8820697e702fc05b862b032606648fe4bf182fe02cc31482a9062203d40be862d09412fbe01b809c8fff13c42c945758b26339a103c31902fe02cc31b814d0aea1ffc046863702fe02cc0a680630226054c10387fe930f035409247ff816602fc0f881ed248630da2bac0b30226054c0318c33011a081e06a92888167054c05f80b70c5a172c2df862b225605cc0ba81690aea2fbc059820705c2498c64f8cad18a2320c3ff8c9522ea08841118033078e329c048898706364ab464b92a524da1e0c5ea86850139261e0898c8324c6061c90186c324c21e0c5fb8685027602745ea420782d205cc05f86370c5218ac92f8c0517e2081c1ea83dd07b2449432b859322ca14646938c5f1a06347c2cc8be107960f2419c824f19b6344418d82270752261a5f8c08f011602445eb86cb8796331a103d25f01662fbc0b4817302a6018c1038cbd18a603240898bf1016a1a3c365878f000646125f8d25f04d2096c6678599196d1b2e5f7816924be314c08980c902e632f460280bf0d161e7c33f86bd252e0c6418d8cb7052631fc111809c840f2fbc0b481732256054c03186cb040e2fc40898c5b17e6098401b80b50d161e7c33f809d044608a49468c4e840f1b2c0598bef02e6054c03182070006440c07c826123191b2e0b480730192472c06186cb18a9081e0b48073040e4aa40b98207256230140598bef02d2054c03180b50d161a3c3488c7f0f3e1e3c3c192510d7a1a8c37d822701fa3154669818909220c02958c26104ae334a103cc0502e6054c03182070d9631fc05a826104c616646864c7f81662fbc0b4815300c618b4314868b0d1e1a443cf878f0f061af435180f901fa03445f992a50312124449d4bf397a204ec5f946cb8246062c0b480c917a20f2c63f8c60840f497c091818b02d2054c031809b018649441118207045202d4345879f0d7a1b2c946c19b246e06f2928c0c3180a02cc5f7817302a602ec031809d0d061a043c787a10d461a3407e80b5083e09841318d031a1a14641ca4c05a4be02cc5f7816902ea05cc0a980bf00c6341c6328cc90192044c047826124a202d4345868f0f3e1e3c33f86bd0d464a5c07c83190636000c0688ce1180a0a4c09d8223013a2f9a928d25f02ea33240478bef02d2319408980b70c5a18ac9228d2f21be0f1c691834d07b6345c69e803d073a0f2c5f3859924a2089c6705245817e18a431583d307ae348c69e91d98a32164a059c0b302ea0aa42ba8cad251e322c92f8cc90246062c05f80bb016e18b431581fb03c234ec0199165078e34f4636c5511a5d02ce5f7857502d205cc0a980bf016e018c316862b0166498c64f8c5102261c5c64187ff192a45d41108223006606741e38c6d194e02448ec87a10d0202745ea926d03ee325a8ecc68d0d7e02d417bc2f7030d1ffe2ba871717de05cc64f92630246062c0a980bf00c618a4315808f04c202d4347878f0e361ffc6538551196a164c278919d194a142c65881fd0b32325a641c03700722f5409d8bf698e3018c01e83a900f91ffe2ba871717de02dc031862d0c56437c1e38ca5067e0d3420f8387073a328238bc62d0c564762059cbef02d202fc314862b24be1c5c05983d507ba0f6489286570b2614648b28d1f1a4e317c5f081130792166401b8d1119b60ea411392508e2f497c5f781730ffe1c5c38d871d0f3e1e3c3c1867f0d1e1a946388c83197a4a341318d0d03f645946854c8398e21ffc38d878f0d1e497c0b4815300c6320c62980c903f64ac4666809122ca02d4647c269199d320e63887ff0e361e3c3478123031605a40a9806300e6023c13080b50192472c62a92b118ff15449224c718ffe1c6c3c7868f055205a40b9815300c64a3c6388c7b189e023c13080c901691ffe1548bef017e02ec64792b30ffe02dc03180730c5a18ac64390df078e320c19f834d083e31fc1c34c71a4be4a3c63852b3991e4ac28b3c0bf017602dc316862b1a0a437c1e38d0300660cfc20f916703d14ac692f82a917de05a40b98153017e02ec05b80630c5a18a431581e103ce00cc1e38c611a0a331c0648113011e098405a868b03f61e7c69886bd0a22)))) (q (q (ReplayFast.packedGroup 6 0x34cc86f83c71a560cfc1a6841f070e0e7468e420f80c602cc0018beb17b6497c94a916722f6054c05b862d0c56083c86085510ffe02d4347878f0e3645c415a8c2f2406310c0b590df078e3024620833f069a107c9178386a2e31ffc05b80630c5a18ac31f857322de05bc63090df078e317c19f834d07120e7462e516f816e018c316862b1a5e437c1e38d23067e0d3490f47ff8c5a18ac3ff83dd252d0ad65f580b30006497c8bd815300c602d4346868f0d221e843c787830d661c6c37d8301055245bc0b58987056945be92f86370c524a3c627915f849608944c242b580064a4461142ad856a0ab485650c1a2f6054c3148c53186a45c40b5816f016a3044664868d0c7e1e84359915f255e195a107d17b02a618b4314862b0d3e47a4154820f18a645c40b5816f1822332406a91d50c7e107c5b884690cad083e0a9862d0c56430431f916f041e1b543d0868d016a1ffc94bc3db02de44e28e6d0df1a5d083e142820ea2df0f5c05a868d0f421b54395821100260eea8b3d25f22f6054c2bdd25118b630f46868cbd1a0e05ac2bd8c19016a035434687a10e5647340a9857b016a1a3c3c7871b0c5a18ac682916721be0aa4681841f23a92fae059800324be45ec0a980bf0176018c31b929717d62f6c2ce929522de088c125824f03360f2c0f181e10a220aa48d480b522fe1a3c18d878f187a49fc351929b8226493a8d4d1a91a560f4c699527f9a0e05e460c516f83ee000c91680bf01764a6c6454c0d8d1602d25f5d27f2542089c111800322ca07f4606916f17d54a961e58d04a543000c8b2925f254149fe001916524be49fc950c1fd199949fe0bf927f02f6095c00191650c6e497c952824f079618ac0bf80b322f6054c031862d06724a8418d917f14da29d41da92a783fa34c2952c17f0c6e071c19c929d2543000c8b281fd1a154a7618d8970a52f05fc00180b3017e18dc314862b252e0f741ea83d9224a164c28c8d1f25330f2c0a65297891205fc059800324be45ec0a980bf0176018c94c8bdb0b3a05f494a80b50d221e0c37d81f7252e0c6c8bf82232536324c31f82fca537066c0f1853d037d4a5e94b8c7aa53312240bf927f8006459493f529799d20b249475295a562096c65e527f800602cc0398c0d19fa4a3c16482c502f9000e001927f252a477464b52958b32000a949c0cb0b323152940cce50a16336a93fc00303e207d42cc859519c9440e61b8597189515ee316862b07aa0f646828207a1be340a001c20702ee000c159c2b304ce09a464f42b3996a09946864003a206081c0b5857b056631a469e80b3189a02340a98063224a02d434687a10d660494094800308d234cc8d9924787962fb2159d1030af618b431582b3195a491c1eb83db227344e46975247a48e33240cc80b3188e02340a980b700c618b431580b50d1a1a3c3d0878f0daa1c6c10885511a5e437c1e38d23067e0d3427d921fa43e345a923c0bf016e18ac1108bd3833a07b464542b3a206081c0b5817702a6018c31b862d0c520f745e98339056649fc04680b50d1e1e3c38d92472502314464f8ca7192e18fc9495281817e07c40f69280a5270c6c2348ae6a51b11a466e527f816648ca159cbd301660acc9194bd387ba440c0598153016e018c316862b17a6062c619927f22f630d44c580b50aa2437c1e3868f2372310419f834d0f1e30fc38d921ea4ff02cc92e81ed18612f4e1598bd3040e05ac05d85c70b7e49fc66283952513166c28e527f816602fc31b926d02992f4e1ee910302a6018c04680b50d1e1e3c38d82b3248e081c0bb862d0b8e16fc314837d0a4a2f4c64f8ca724c718fc2348ab297a70f740a98063011a02d4345879f0cfe02fc05b862b09f6498410e926d24ba088c0f68bef17a549863168629197a331c31f846916dd491e05f80b700c618b431583b3078e00cc19f834d0442330464a92430cad0ace1ee910302a6018c04680b50d221e0c37d868f0f1e1c6c34687a10e561a2c3cf867f040e05ac0bb80b70c5a18ac15990df078e0cfc1a683cb248e498c93091e2a4c702346508bd5007a027a930c08d00c613ec1c48075073a46cc5ef524780c6314462f8c5d248713ec90f42b3811a0f740a982b31a0a473623483bd8aa20ef2159c62d0c4218a4315863f15660c04567846908ce11942a7854b194e2e24155c2b3055642b2631c62d0c56318a8e4c551155d440e103816b0af602cc05f862d0c56032406580c3185e31946348c5517a249b41e58c5318c731842a88469155d2fc60658599182515ee0bc8207840e303c0f88c1303ea166c61542078b9616fc07a820717e2472463182f505c215ea3ffc62d0c560f5c1ed92a68df34a8405a457b816607c40fa910303ea07b40f882b104ca054c05f80630c5218ac04691cd18aa4a6c94e8199147a0bec37c86fb0f1e1e0c364857b03ae1ffc63451cd856205bc8e6924298c72fc46319292a3fb154465e4c63817e03d41039251248e2fc48e080b3185e0354046815303e207b40fa8c5918aa4a746338c632431472610380f5016602fc8fe9251239230f48e08c2ea4a305bc0bd8c5aa393035404691fd06322fc410380f502a602fc314924703e207b40fa91c923820c4462c8c55253a319c631c2a92536097c94c83dd23aa1064631861524fd1e363d3878d0b65491e68391c118c9) (ReplayFast.packedGroup 6 0x497c0c98575016631640be8c6d010a098c1078c2b22f6054c316862b08d2317c86f8c611a72308a62fc1930166000c92f917b02a6317c6108d3982264532636c20f000602cc0be9145032602fc1db8cec98b3000c10781931856497c2ba80b322f6054c031862d0c5605dc32b8261016a1a343d086b30daa305c092800f041608441118c591a4634f486f8c6c98b302cc001925f22f6054c03180b50d221e0c37d8193041e02fc2348c1d0c7e476417e4c2b8c5a18ac2cc92a31a4649148e64c1d8c5a18ac69c46578c5a18ac6818d0721be11a468245758cae11a466441938166000c92f917b02a6018c60b8c2b0326313461a921f04c602d20c9c193182e000c92f862d0c563074557857502f632f4686922f0af315446824575a4a230748a88c2b182e02cc001925f22f6054c03185790aea02d260ed22d24a245446158c170166000c92f917b02a6018c0be8085183a02d41318c5901aa304260ecc1d24a345440c98c170006497c316862b02fe05b45f58cbd1a1a48bc60c841f1a0a15442348b488af318b4314862b02fa15e40424575a2a2064c10780b30006497c8bd81530d1a1e84359812701aa15d460c524f997a098c6864c598006497c0598153016e018c316862b02fa02141318c531822332420f846923d2331c35283c70f060cfc1a6871d070e0e746604c1d8d1e1e3c351868b0f3e1af48a8820f000602cc0a980630c5205f48a28c59183a450608981872282493a60ed1511856000c05f80bb016e18b43158c2708d2308c1e39125069a30728a8c1931856305c059800324be45ec0a9806301ea05dc93f8cbd1a1a098c05a868d0f421cac91791511a0948be059800324be45ec615815300c6064c60b8d0d197a098c05a80bf017602dc316862b078e44941a68d008af3098c6088cc9083e2d242bc8b4ca43f30ac60b8003016602fc05d80b70c5a18ac8b783c7224a0d3461f52178816117a901c10f01f547a6031811301f52f7e29e81c28327000c92f8c170c5a18a45ef916f0326333c663922d24c633220c9cc170166000c92f917b1856054c0318c8f016a1a343d086d50326082c11191e88327305c001837d041e02fc05d81930b8e16fc90181e2a3d3305c059800324be45ec615815300c6323c05a86910f061bec1be820f017e02ec2e385bf23d2480e2cd851aa3d3079c14982a906320bea8ecc319052545c6316862915662a9c234841f184545be001925f0166459e0c5916593163132860c551077d323e1308c8e97bf30ac60b80b30006497c8bd8153017e02ec05b80630c5a18ac1d983c707920f2c5ef8ccf198209a489280b497bf00cc6158c170166000c92f917b02a602fc05d806304c202d486091251a3a30fc5ef863f006e45948d9816b18b9459631492af18394496347878f0e360cfc0198063073a485c1c450c18166000c92f917b1856054c0318261016a1a3c3c7871b017e02ec860816f242e45ba860c0b31a1718dc0a64c6785520782615cc1707b60f649168d3c982f16641074beba4a2341c0b68c649363451467c4575a28a305a107c0030166054c05f80630c5218ac1078c370aea334c0b6817702f62f6c62a8c1319c2164c8b283b7022603542788ce519b60e8c1ec841f01f6435c1c545758006083c05980bf0c6e15d48c78ce7076e336c1ec83d319c233740b792988aeb000c92f820f196e09840598c3722f6054c05f80630c5a18ac05a868d0f421acc36a872b0aea336c86f8cdd00260edc67387ff8aa20eea1dbc6290c564762009c2610022004c09583b7042115d6059800324be45ec1078cb704c2054c03180b50d1e1e3c38d80b70c5a18ac3ff8ce5074615d41c4833f068a49e22bac0bf0c5218ac27884f50ae91ffe34887830df602cc1078c370006054c05f80bb016e459467387ff245a33823ffd25f196e098431686290c5618fc559830108d20aa466e83c70af700cc0f042b5883e18fc553420f8166000c92f917b02a602fc05b80630c5a18a4315820f0b2645942788519056a096c3ff816b02de15ec05a868f0f1e1c6c4d881fd1a7630ac8ce841f1a620e3419f83c6936307f4693457b8006497c31b857b1a46331469383d51a3e2f841e583c9044e093c68883a912e515ee001925f0c6e0f641e98cc91a7634bc1d183cb17ce093c2bd47ff841e000c8b28beb03fa319a2bdc22712e50ad61078003017e18a431585930a3213c48b28beb0166497c8bd815300c6494415a8c5318b6319c62f8c6504ae05dc1d183d9181602d420f926e856b2fac928820f000602fc314862b0b26146427891650166497c8bd815300c605ac0b68c19252a342c6818d070746107c1ec86690715083e5f580b30006497c8bd815300c62f6c94a857b041e000c92f8bdb252a2fac059917b02a6018c31b86290c560ad43ff80b513621a3c62983390f1e29e453a871b0aa245c23ffc3d70ffd26c60b78beb00062f6c92f9295041e0ad4059917b02a6018c05a86910f061bec4d8863f05f60aa494781f7191526c6059800324be45ec5ed929502a6018c05a86910f061bec10782fc856b02cc001925f22f6054c0318c6902de34f489280b50d221e0c37d82fb03ee26c2107c00324be2f6c94a8beb016645ec0a980b700c618b4315820f189a31a40b5816f185a34f406a9125016a1a3434787a10f1e1acc38d812b08d2)) (q (ReplayFast.packedGroup 6 0x18c6678c95197a099c0518465234e0282051c03b197a09bc8a640a18d46000c31483170552197c60891eb197500ee0598099130e4a8c0b0808d00c618dc316862b007609541e38033003e0cfc1a680a324be09b42ba8cc1196e00f41ce80cb0d9602d404d868b049e1e7c33f870d01420da432d84d30381028e05980990c5a18ac01d83c700660954155826b043e028c233c3cb19ad028e111898701664a8c0b084670c7e0f2c0468063016a1a2c3cf867f0146478c5ea84fb1915119e3368cb48557261c66782ab01861b2a01dc0b30132261c9518161011a018c316862b08ca00ec037925f0aea323c05a83c9198244941e344658132000c31580c318c61b2a01dc98705ea0acc315862d016602649518161011a018c05a868b0f3e19fc01d82ab055b088401983c6855718fc4c392a3011a058417a82b300c602d434987530f0a15d464a84fb0b0100ee04c808d0c56333c10e82210446067464983cb007602845f640b388d202cc8a084691a36331c0598255017a261c6998b8908ca119c9518161011a000c03186210c5218ac31f8acf0a96153c155826d19ba032c05a86910f061bec18082a9055a4542155c98708d234cc31f8d1b198e02cc12a92a302c2023403182ab1a4e02d28a8c1091a71349e3148077120d0aae2348ca70c5218ac31f8acf0a9e152c5c4846508ce058431086910f061bec15583009a37261c951808d02c202cc12a806308d209ac66e80cb0172123469982751a0a18fc05e8c8b09e20e548df4c8b816a1a4c431c7530f0a1602059c98708d234cc232846725460584046800300c618a40598cc704c6218c68283170552322c05a868d0d1e1a443d0878f0f061b5435186fb1a4e346a645c0c90196322c63048638c5218fc43388630181349e6938bda9a7734cc2e385bf0c5234ea059c46901654506682827904de44fa69dc525237e2b2a693c2d322a634e494d8c609a37000c3148ca71a4e341468d83149a4f329c0cc82631712058404686210c7e082c10883010ada153c15540b38c5602ca68dc1f119e20ca466e4987930e16642ca8ce103fa34ea68bc1f1195934461948cf88af318ac2468578930f261c234862d0c56450486f83c90b2a345c68d8d110752349a68dc3a3073a346a650c06307b2469c6504cd78196030c5ec4ca180c61c6c1c4839d194207c466b514d996e45160f88c94a28309ec138913f999a33724c3c469000616642ca89871a6318b43158bcc9a2f18a45458d13891e2a02666c1f1194d322e8a98cdc98db18ac04b8c63844200946274c5d97c6093c62cc2272539313e04b80c0982f32940f88cda8167025c24680b297a746bc04e4bcd81322d361e380270181261e9538cdc8ccb08940e3457984422f4c65642b584fa0302107c0970c5609dc11080330c5a0f1a0c9c5c70b7e18a43158097091a09dc2c985950a4102ce1108ca7033a07b464340038166064c06580c3000630dc5e783cb0b3245ba001c1930186032c00180bf0c5a18ac107816f056a2f842bc857b0cca261c69791c91a79261e31485790c5a2acc54d84911551199605f80030326032c15a857b0af2083c0b7816d24be02ec3168629197a33146648ccf0c7e2c3c1c783950696144466083a9199915ee1db859919b515e615a820f02de064c06580c30cca30740b6865717c215e4697863f17c633743148a8b079e166c68983a91a6115e615a820f02de000c0c980cb0186199460e925f0aea11a42a8819302de030c5f380cb19c218ac54383cf0b36345c1d48d3a856b083c0b7816d02d6064c061800324be18b4314862b130e15ec5a68579155e2a6c5598b490aa218fc60b82b5184d2d2669e841f185915e6316862b1a0e30646868bdd083e0f2c2bc8b48969b18b43148cbd18223324667841f0c7e2d322bdc987041e05bc0b5816d0326030c0658bcd17e20ad460b84690af6338215ad247056a30ae1e58be6856b18a415a4c179a6634bc31f91708af7000c92f81930186083c0b786cb02d62f3406a8987015a02cc8bd80bf068a11a469e8be70aa215ec645818f24812fc66838bdd08d24a925e6cd3907962f32365ccc917ae11a43654987841e05bc0b58193019618b45f889870b3233845e8c41f1535261e0c980cb041e05bc06186658b322f6467083cb2519083e0c980c901862f441e58c61041e0d0c1e78c5c841f064c06480c317a20f2c630800324be314c1078c690aa2032c62a80ad016645ec6318c6502f2302c06a857b189e066c122913e8af7018c01d81970cca0842107c19301924a4a0c9c003016602fc316862b0326083c62090df076e45ba107d22d0006497c2bd8c17017e064c636808504c6083c8a28cba8af7000c1078193185615ec059925f22f6054c03180b50d1a1e84359917b02a604a234ac695016915ee0c9820f0166000c92f917b02a602fc05d80b700c618b43158c5902d605b40b7865718da30ac05a868d0d221e843c186b30df6305c2bd90df130e34e661384691845307669e8469183915ee316862b1a56348c234863f1a3e0c041e382a90af531b6636826104c6340c1db8d0c98db497c65e8cc5076e323a62cd22d18b1317e647924e8fff004c3ff4c598326083c059800324be45ec0a980630c5215d46158c5902fa31b40428263016a1a2c347879f0f1e1af43518c5f184e45046324c5f8006) (q (ReplayFast.packedGroup 6 0x1d4c3c2857b196a32940508071108232b249cc0b3185600ec0c985bf0b8e0df429283bd011a018c15980b50d221e0c3a8862d0c5215ec65a80a117e232b22bdc1f10165064e1de82070af64ac40c94129816a1a343d086b3007604a22bdcd1101650ef60af8155169a0ef20c9c03b011a018c05a868d0f421acc09440b3840e00ec001862d0c5602cc0c98ce70af634746368cb70aa22c3403d893898db09d4636457b97b6325c6608ce6832702cc103859504fa33940c9857b03ea325a0c9c00304fa18a43158593062e16542e385bf06fa14841628cd08167081c046806319a6057c0598ce704d202d434987530f0a064c66d807119a6339c13480a119c2210631f858109e20e520c9c20719a6057c059803b0326028468640b3840e334c0af80b30327497c42040b3840e334c0af803b011a000c03182ad016a1a343d086b30daa1cac0c98d1d0166004c65b4193840e334c0af837d032621064208cb69a470ac45184d1d8c5a18ac8c3454f83e2153a68dd19b19c134468a28003016534361be85bf0b8e1494316862919a6325c6738ce11a0318fc27d8b6e985707c464f4841811a018c10392b1016a1a343d086b30076000c31688410256033c06a8c2a9977338420f8c1291bf237c12f8c96985704146094c178c5a18a460b4207840e09b403788458076000c31688450181228e316862b1a46332469e90df239234ba450c34521810ef60af81611a0d081e103826f000618a418a8329227a00ec316862b077a34c42cc80c1194e021404b88a30aa232521dec20700761664042826f000618a418a8329227a18b431583bd19da437c67880c1012e228c2a88cba877b081c13780030c520c54194913d007618b42e385bf06fa152c042852509f622840604207807618b43158c2b077a16648f28d01040d0ef661580030c5a18a41de84a91a0d0ef6615803b011a000c031862d0c5605842cc82b3014602d434687a10e563404681807121be341468680c104d60ef2686c62d0c56025c8fe88a29a03028c64f8cc18c5a171c2df837d09f614945564c2b8076000c3168629198212a461544678c5a18a4091863708ce46a2615c62d0c5616649518d3d07b60f5c8e68c2a9983057c04680630b320acc05a868d0f421acc0af803b194302340944bf18c7e2fc45b78383161d004e00983b898b71c64627c7a10e5530ae31686291a4634ac60bc63f156530161358c4e877b0ef465e4bf18c7e12725eecbdd0c4232f25f0c0b5231203ea5c4c0b50d161a3c3cf878f0cea1c6c03e8005070d2d363168629158f42ec62d49b18c5a43324c3c099078d214e15887ff8aa228e2365c06f2421152e2e385bf0c5218ac2a545798d661b543958578876f09ec1db46c9863629d232bc1f103ea4a022bcc15f011a1ffa2a5c2710b26165c2904467879642ec0a6403b814200ea156c25b04ca325a059c27718d902863168629000612a201dc9870076028405984671a0e0ab432b44678a9602340af84668a97030c61544679a7a098c315862d21be348c1ed8063016a1a2c3cf867f08ce33841e5854b17cd119e315862d21be34f469183db04c6018c05a868f0f1e1b242338d3d04c6348c00180630b8e16fc6568525033213ec0eb885305520ac40848c26816700ec0508cc90132123465680b3013209ac2bc40a1930e00ec69e8d2f0142032c0618ce117ce188466485510d951c3627a8ac68d9718ac03c8a868cdb32b469e85c70b7e18ac69185250cbf13ec563462184d649b2050c987007634bc0508d070c42195e65689b117b5188601d82ad8166000c314826f1a220c52050c987007634f41eb808d00c6057c13480b50d1a1e8435986d50e56028492f87ff199102864c3803b1a7a0f5c046815f00c609a405a868d0f421b5465680a1199215440cc8210814300ec65689871a7a0f5c046815f00c609a405a80a1016707c467040a1812e1a2c3cf867f00760234315826b24da08746028be68077261c00180b300760284156862101862fc413c8d308c4300ec4c380b301420ab40518263254605840468063016a1a2c3cf867f0c422f6c669854b17e1188605980a108cf000c1368d30855b058404682ad04da119c04c862d0c560ab41e3803304da09849518063016a188434886930c7e1e0c3a986fb0f0a0c042c082a900de13c40f24621a546098403180b50d161e7c33f8ce7248e152e1138bee814300ec05989870a96028431080c317e209bc2334621930e02cc01d854b0142028c04c862d0c560f1c1a6833f04aa437c9518161011a018c05a868f0f1e1c6c310826f182e328427d854e8c43261c05180630cae327c9218d0081430264316862b078e0d3419f82550b7e437c2e38525040a4a8c0b0808d00c618a417a827f014202d40618be1248e18fc56584fb2375028612a85bf0b8e14940b086290d221e0c37d80a10c7e0c0456581d3194a13d42cd8cb081431a443c186fb0d1e1e3c38d85bf0b8e14949518063196a34ac68e80a1073a12541c3454fa41a32722a5c0b3055b18ac316809900062d32050c6291596074c180403b930e000c314803b0142497c65e8279062e0c545ed82a905a60c648a98c1124b2314a050c03b01420ab413a826b193e11960f88cd2855b0284059862d0c560aae04c82ac8147021468640a1807618ac31680b321be261c9518161011a) (ReplayFast.packedGroup 6 0xc5418b91c104420c6415490bf19fa023c05a868b0d1e1e7c3c786bd0d46061c07c8c0a88cb262c1c7c0a10076000c2e585bf0c5209bc18a83170652480416e40a18076000c316862b014230f404a81330062231401d80a1240e30f43168095000604cc06c8bff021e033c011802f08ce2fdc0c5862901220e3c64f925f197a12342a880a304f611941e3816502ae2b1c68343c780c60f1c05a446587a60edc68143c780c61a3c3c786a318ce03e21c7c46708ca0286233803b000618b431480a1071e01bc92f848d078e3014315862d21be026401d8003118e18ac31680990006195c1c9803b0006018c3168629186e30248bd8c4d01960f6c05a868f0f1e1c6c4d8833f069a30fc1ce8387083e12a46234657800626c40188104878f01bc13d9162871f119c1c780a0872704cc01883c6871f00ec00189b10062445c91940a18cae028492f8d0d0c5a025400181330062225c1c9838f1a3d0ef62548d2e871f01bc1c743938cae028492f8d0d0c5a025400181330062119c01d818b1272225c01d818b24be01bc1c98551071e33121c9c06f1a5607f46a085110725028601d80030c5a18a46028467112e02846668d1c8143195c15984671316028410286a502520f5c1de46a5a2ea088c048862d012a000c09980d9019e2fdc8958063016a1a2c347879f0f1e19fc35186a503e2320c04e8bd5047e479a352c06318262fec6158c9681431a940508a64912f195c233803b0316225c92f8d0d22562fdc660862d0006323c31484a516912d3618d8186969334343168095000604cc06c80cf22560df48d4803b0316018c5f68091016a1a3c3c786a318062d342a88b492406301a5a6c06317f22d346644c0398da30b25f6c063198e308c6018d2f011e043c20f8be09273337465b855119cd225e607862d000618a425486570566119c4c5809522562fdc31680030266033c06c837d2352018c44b80b50d1e1e3c3518bed0cae119c159898b225618b404a80030266033c5fb837d235207c449c48978b7e0df42e38525012234cc6118d2f237e107c44b493999ba483c6098cbb0122475232bc03b000624e432b806f04f60edc6208cd1812a030232bc4671272262c04a80030c5a04cc01180310cae325c65283970a16461232bc4671272262c04a80030c5a04cc011803103e2119c66d8657072d262e01d92329273000c316898b012a04cc0118939179f09ec06049399316303c2338bf7127209dc5e7913e981f00ec001862d0c523016254820697ef0324065919319ad2f3e1a283d301220ab43168095000604cc06c80cf2256018c05a868d0d1e1e843c786590d4645345e78bed981e2fdc8e89202979f18b404a80030266036406780630332005401c81f117f524e63168095000624e24c5c467007630dc01d81fd0b2a312a246d2b1252a32da233c03b0316000c316862b0b32123461e80a3012a04cc01884670aa223161e38d0488cf1234233826b197912362cc8003091a497c1368b0d1315123601d80030c5a18ac462848d0132437c463c3c7188200c4099448d918a166415980030c5a172c2df8629118e44ac58682e1095209ac895803b0c52081c53286a5091a329c611863f056228f2352c62d012a000c09980d9019e44ac01d818b00c602441eb8551192a2fe4608810f056203e435287830d2202d406480c318a604dc5eb4a658076081c3168095000604cc06c80cf2256018c6678d3d19a2023c95186a50f061a445f680b4918f00ec0018c411a1a01c460248c5800618b431484a90b7e16642e3837d0a4a0acc01d800300c618b4314862b040e23141d98099078e00c419f834d222e30fc6268c4723720e741ed863f0712231c38d878f0d1e02d406183cb179d23162df85990b8e0df429282b30076062c00185cb0c5246a4462912b161a0b841358a65011e34442a891bf1a5e308c31f8ce49a2318b404a80030266033c895803b040e30b45a48cb5056247545f6c0c901862fb2462c5bf0b8e0df4292803b000618a46268c33188e343431f84fb012e09ac46280c0961b18b45864d0d8076459a67ecc1124ae314a4c5c03b0316000c6268d311315339620f8b5894cb16fc2e3837d0a4a33245f88a6499a3018c6168c07185632d2660c163185a308c636c551182130ae15891f097db31a409b8bec97e3333c27d8c9494cb18a46678c95182218fc1588a64969b107c9014b0d812a24e60998845804603022a7d1550ce9119e01d80030c5a18ac61e8cbd012a465c099420782c6059c613912b188d02ce64f80a30c5a171c2df862b0a4a340c27d8b6a807702cc01d862d00ee23ea059c2070166119c2a7808517b604a42bbc1f123b5119e0598207007618dc31686290c56153c951812908ce2abc55985771a7a42ec19c8c690e2f0c6c53644678166153c951862d0c56479468390df08cd153e2a7806f04f621122a7c00323361c5c68b854e8e2f02cc2a781f10e2d210611389788a9f081c05980030a9e34741ea8d1a8af7467c8cc454f8166081c1ec80a119c11236316862b22710ef66678097091a451a094d18f19cd02ce10380b302520ef45ed854e877b04a4059800300e618a413e83170b2a0ef41628cfc877b02cc2bd91dc832701bc288839482530ef404680630166081c0c9925f252a04a20c9c0b3185624e41de808d00c6064c15980b50d26))))) (q (q (q (ReplayFast.packedGroup 6 0xac40c5896a871f004c05d80850c6e172c2df8339071e05e41708d0b226e000c5cf8ba717322e5418d8289856228a2143c637049e000c5d18577174d004e04282ad02be02340018013176e329c663806703320a1c8918cc719ba18dc3168629049e2f8c11380c712f2082c4c286d50f421a3405a849723e50a1e66e86370c5a18a419c8c61063612a43168a6d0c5229e48a58d2e8207331c66e863718b9004e042862d0c52196c85d865f0cd60acc891862d0c5242ec04282ad02be02340018b9f08ca2ff45e0806703320f5400987a10d1a1bdc05a8103051229b2081c06d02be023418c82fb0552040c067812b0d6e1e0c36b828704150ace04282ad02be023431b862d0c56093c33682b3044e031c4bc87e7130211a41da8cad016a0664941466d800618b45fe8841171919ae31686292176000c31b8ba719c201ac2349191049631d44bc8229226e2f6232fc00313722e8a32dc62d0c5212a41c7457780062e6462c8b8c8a971a4405a438f8c6e021419c838f2246342a1c7c0030c5a2e9c5cc8bfd0e2d0ace31b824f0c5a2f645f3846912f2062e8c8865a81eb034c0924085800618ac0c580b7017e02145cb80f511460e4a07ac281220630cc0018b9703de4644618408581ea19ac04240f58b9616fc2cc82b3194e03d41708c23056234cc2e385bf0c5218ac51e8a390ae64a2451b42b38b320acc0c580bf016e18ac1c7816f0a96497431082210cda02340018b9f178e2e645ce8b8d00ce0f5c0208575818a46ca2a5c18b071e05bc2e585bf01ea0b842cc80bb0d3644dc685438f8b9616fc07a82e10b3202141be818b017e02dc315817d071e08843368467800618b43148b9f172a2f1c5fe8bc1056215da1c7c4670e360e3a233cccf192a3044158857481eb16640c58179235a03d21c7c62d0c5628e45188551183903d60018bc701672ff460b8bc081470ac406a826500ce18b43148199146228f40eb84950d661b32042c08d0316054c8d0854b23520acc0428d05193e028c6818bf3068a13ec07a8c1901aa02cc2a88cbd17ba497463d8041002a19643d0868d0e3202d48ce80c517d502ce2a58003175a18dc05984691a0e05bc8c0814a81eb152c051863701ea05ac93f8469016615441c78cbc810b16fc0c5854b0b8e14942e58085194e34cc8df86a50a9634cc0bc8d2f0c7e34ea042c18b0a9616fc31b85cb118e0b84042816f0d3e0e3c2df85c70a4a18ac233859b0cbe329464a8cb10aa21c3234fc5bf0b8e149465a8c2d1a56166c1588d4109f228da1c7c621029902160c5854b017e02ec05b862b071e1a7c04283bd04411a9617086a51845119e31587ff08cd1a6e001869b1745231e0c5854b017e02dc31581790d3e0e3c4518085810a3322462c62b04d6228e33682208317062c315809704d6318a44bc3e121591a7e2df85c70a4a000c3168629173e2f1c5da8bfd1a022f02336c025077b007403f418b8006062c2cc83930cda1a7c03883bd0e5702045d6466b80062eb40388080877b172c2df82e10c5a18a43358ca7184634cc1588a3d0c7e0ef2359c7530d4e03fa335c5cb0b7e0b84316862b0cd61acc5578c030aa20ac465a46b38cd618b431484a90d651c6e35988a30af6305c1998cfe8d6711a469c82b1195919ae31686290c5628c451c84690aa219aa34fc0030d3e26e45d6469f8b7e16642e385250b96062c170869f194e308c69991bf0d4b0ac451b469f8cda16641c9919b071d197e31582b1184230b4601865e8d37000c3158b9f172a214c5e3466d8b320e4c2e585bf03160b843168629197a32546088ccf0562119c1be84a90aeb18b43148cc90aea15de31f8a5c88cf171c2df8cc50a4a2fc451b44658b9616fc17080030c5a2e7c5ca8bad17fa348a0c5c0a10b3246b40c5438f8c5218ac1c78551159e18fc336438f8b7e171c2928d2b1a7a11a42cd838e8727459434f438f8c5a305c5568cb509f235020c5c0030c5a18ac5db8bc70aa22abc8cd8bfc80271cac36a86b308d2000c0098bac8143000c8d68ba2810b333c2e385bf198a14945f8926080770304014810480070214050803b0006225a042c0a10d4a00ee001862d0c5600ec04c839280770284001862d0c56119404a8133005e46543168465012a000c099801b005e44ac1c780a10076062c2bb80851272119c09b915d038e06f432d46678f061a6a233c4670076062c3338551235515de0508003225618b4314827d062a0c5c8e08319055212a43168095000604cc067912b08ce15dc92b816518c915de605815b184d119e23388c5000602842bb846788ce0264001862d0c560e4e1c9846488cf0284233800304f201bc668871a918b000c050889784f22c3238dc0a108ce1a9600185778c5209e418b82c5007630ea233c0a10b9616fc233857722562fdc32bd24b25160ca416e457781960324050803b247a30ba233c0a1000618b42e585bf0c5218ac2338255062a0c5c18c82a90aee0254895813323820b7401780cf0652088446f8cfc8aef0284001862904aa0c5401d8c3304b247dc61b44678142000c316862b08ca0254099802f232a119c1c780a10076062c32b80850aee24e232bc62d08ca0254001813300460ad405044678076062c1c780a108ca119c13a827d127202148a685511999119e3168095000604cc067802f2256028403186290c56) (ReplayFast.packedGroup 6 0x4e2cc8c02801f0134678800f009a33a2007c013001e01fc0288137223e0f4203fc04d010202ca026c00f00260254001862d009a05a40998023003601fc5db8bad00a3024409a81372256000c3168629174e2e548f78b8d1722096c0328163007e014404e86810f421a3405a83d521762f02028c0030446089c8ba8ba2809b000c043800300a2003c026925f091a18dc19c8013010202448958003174e472c5ca8b9900ca058c18d80a11722034408680a302ea2f041ea80b50d161a3c3cf878f0d7a1a8c0c680f901f60aa4245857a8147000c8958b9500ca02443168629030e1b0c3c18691016a0f542548bc08143000c5d18ba70c6e04ec5c6824f044e25c2028c081176d0136009912b0b9616fc1708637001e0ce4172404b81a2043407c400f809609b4009800f02d22c32007c04b001e000c5d6804d22ed003e009804b00de003c915812310b20ef4025925f0141003e025806f00a20aa4025826d24be01bc009912b000618a43158bb717322e545d1809102b201941308599178e0f5c2a88109178218fc051923915e2088c2bf87810f0a1e1c3c787530e021a8c34986db016a08340c0800f01f1028e2a883d704c2000c8958b9500ca2e640ac80910c5218ac051894d016a04340628b9102762e32084c09502ea0302051c6910f061bec130800317320564154831905fe18fc5e081752335012e00980950c5a012c0b48133005e028c081c62b0d89028e009804b2256172c2df82e10c5a02540b481330036008c09180a310b102ce0018baa814701fc050c003176e2e8c2a88599178d012e0258003010f02045d6404d809a18dc911404b802644ac2e585bf05c202040254085836a429a040c06b00a318dc03f9137009a0542025c12310b2000c5cf8bb71732019c132809102b216645e383d70aa22e8c8ba925d0c42088c5ce8b8d018a01045e940138026497c025839300a2000c5cb9191186e09ec61891c703f2143462540518096004c92f85990725012e0258013000602145d6404b8096004c03780808097012c05080510026497c00186370c5a2e9c04380a3020629b414289791756092c0cd80b28207000c86240a38026497c051809300de09ec0c780c08167000c1db8bb504f601bc31681e10592274c5ca8bfd17a22f02051c003174e18dc3168629049e42ec336404b8026497c03780031746012c03f408780062f1c4e980b280a3004c03780030e5618dc04383390026497c037800300a2040c5db4085809645da028c013010e18dc19c80850145012e025805107a1028e92f8003174e2e6414380a306360edc5da8595178a0f3c533839b1761021e009806f000602840438bac8143004c03780030142021c5db40a180261664050806f010d028692f8c5f04da01bc00185b70b8e18ac5e38ba307ae15442bc87a10efe02845da859b0afa2f1427881e3217a066c5d884e9173a135c56040a187ae000c2cd857d09ea2f12042c63722f20532041c0972155004e0428013242630ca009c0850026327c6698003175a01ac0f58083009e31ea009c62d0c5204a485d8013010a000c0508bb71a6634bc31f82ad00062edc8c8818a81430424094800301420a245e082ad80d6025c3159191092e01fa144c5cb0b7e11a42bd82e104ff05ac0c840a1810a004c0948289055a02cc050827f1991028609481090b9616fc234857b014205ac17040b3800602ca144c2b305110ab60018bc7076a339a084c085000604245db8ca719ba46441c7418b990e337431b862922be331a084c0850632004c001862d0c52062c2bb82ad173e32b403584690c7e229489b8108855b15dc159831900ce0424891926923d904261eb82b3012e0ab40af808d0c6e18ac24d80bd017e04248c88253077a087a084c003178247bc31f80b50d221e0c37d82ff0552042423345778566000c5e383b5a3220ed2159c097000618ac5d391910566125e00e804b124a087a159c00321722e9a0c5c18b014109fe89182b28317063c09440a18026172c2df80a103160b848918466831702840498013010a09fc03680c081430214094828903160acc05042898cd632da094c65f0aee02fc05b8085002618ac094817905120874054849a876b32d40f58c928513172c2df82e10c6e0ce4156862b092e0a246288c5318d2214c60542898af6057c046831b019a47ec1da8c0300ca02d434887830df6196c2a882891929196e0af8cb505620bea24bc62b12724a12094c637010a0ce4009865b192e31540948ce719c2019c24b45778aee197e00189b9176d15de04280130aee466c32dc637010a0ce40098d0b2246000c3168629178e2e645fe8bc1063618fc57345778c6e0ce464b8c550252339c03384971a35126e04b86370c56456410e4497855a057c046862d0c5211a431f8ae7127606140c0849b016a48843a8446581260302051c0030c562f1c5d18b990aa21b22009c0850c56004c04b82770442009400e846500fe09dc3158097044206740514465800601fc5d3438f83d6321a051c00323da2e7a009c15f010a172c2df86290c56004c05f859309e20e3c6538cc708ca05ac0b782e11846028c697446580062edc05d86370672040e630913702050e3e00980bb071e05ac0b7818b226e11920c5c08503160acc335418b8c6e093c2e585bf05c2000c3168ba3196e32546648c1108d2)) (q (ReplayFast.packedGroup 6 0xf142404bf386e613b25f8c4c309d12fbe1e2847a97db1d642574beb898e00d2237c48f08dd2f9e3cd860a8e731ce41fe4bdd8bca182a5ecc27506292f563c9860a97a703c42094bd1898e131401a4bc788820ff4073815102fe12d25e2c3e708f52f0614680c0972312145c84bbf8b1e03025dbd23b063d2ed613a8618976318d42cf860a975b130c2754baba44e181a5d3c2f51747161c2bd4b9f8122023c5ca4b9da44e182a5ccc46d0e9e2e5e3ca860a972b12ec2aa4b9187c611c25c6c27523a52d2600d81bc961b055406a846900112b9e02c81c2958f05bc0604aad807e0194062809d009645ac33f4a659e360e8c78b4a5d8bbe070a51ec4c909d1274e01e839d0712153e2a7807c9373262c81683a7204d262e1ce83a1205107162e981a1006a13140e2496b82c60ac407c494d82ee041205ac4d1016924e623084a2924b18f425447af806e1eba46fc0bf0321231e4208292918b448c0a448a58c0215e2166c2c3059a228e1ab83550ba52286179829290b3166c750485380da05dc0604841865e18ea3ffc5870ac91f9e241865a8f6709c414947af8cfe027a3d6c17b061d1eae137916c8f5305ec15a47a78992159a3d2c341070d1e8617982508f3f05dc03682b48f2f04143c7c031219d1e2e0c4809f237a1afa3c4c4c30acd1e1e34c86828f0b02c4076478382da06423c0c01b21711dfe15086e70e060c72124c2490c751df615482e68eef12b420c818923f203ea3bac41f01fd1dce36b914e8edf0fdc076476982f6128a3b3c02503791d7e154830e8ebb06840e247558b661b923a9c03f01391d46178814a8e8f19342534745a1a6137a39ec4e706f51cce1a5837a8e570bcc127435186a20d3c2e947258e4a1b1a394c0d702091c9e33b8725a37a027a38fc1470c751c6e089865485bf051431d42d785ae171416f47178e3e0e221e3c06f078d002604880088e2b188c88c420b811e082a387c09111411c3603491b68e170f548ce47098c46427a025c15700951c060ab91e88dfb022c5f746fb80062ff237cc05903791bd6311910680fb018c03e45578c4a155a2aac6250aa9154e312855288df189c237446b8c4e11aa26ec5d709b9137e2eb84de824b0234092420d811e0832095c08d02550e260348388813b022c04e43bb81220eea1c3c069070d0e36034838c871701a41c541d780ce075a07fc06501fd03ee03280fa81fb019407e40f980ca03e21dcc0910771027e045809e854b176c15242a38bb60a8a153c5db054d0ffe2ec83fe8807176420144018bb210021fec5d907f90a862ed82a08423023c10843bf81220efa304c5d50c111906311864088e3189c238460d8baa18321fdc5d907f5190e31186428c8f188c32344e18bae138226cc5d709b1136e2eb84da80ff18a403f46ef8f2e1dca370c7970e891ab63cb86ac8dbf1e5c3b3465f8f4e197a36ec7a70db919663c786588d331e3c34c46d78f3e303236ac79f0e511b4e38587088d9b1c2c37746c98e161b82362c70b0da51b0e3af875c8d6f1d7c3a346b38ebe1cf2358c75f0e4d1a963c4877c8d471e243ba469f8f121c9234dc7890ed116ce3d985b28d271ecc3bb46918f661dba347c7010f0d1a3638087548d171c0438a46818ea61e12336c7830d85195e3d086568cd71e8438746358f5e18d2330c7ad0c69197e3d286348cbb1eac31a465b8f5218d22d9c78b0b65005633080148cb3197400a46578cb2005217dc15f04c20bea32ac0d500ca44ba07ac15501e9194e037922a88db189c23646458c461912328c6290de9193e04b90f48c43025c876461d812e43ba30dc5dd0c39186604b90e089d7177c27541e180de07822b1c62b0ac507a603781e883cb01bc0f241e380de078a0f3c06f03cd088604b82208433025c10c421b812e086a10ec0970439185e04b90a8843f025c10f45b78c5219522bdc6290ca115e6314864e8aef18a432945698bba185a207c5e1081d11f6316847c8acf18ac2b3447f8c5a11fa240c62d090111ee316847a821701b4085410580da0412277c5df09dd13b62ef84ec882b178420a44118bc21042206c5e10819104e2f084128acb18ac2b245618c5615a2274c62b0ac1126e2ee8618892f177430d439580e20e52009c3b30025081e0af8206891b000c8eb44678bf643ea1dec353219d0ede0379090876b000c5e3439780062f021c9c003177d0e3e0018bb685ff000c5da42c780062ec2159c003174d0ab60018ba28513000c5cf428780062e720c6c0031731062e0018b948303000c5c8413380062e32094c003172d049e0018bac8207000c5e240f5811a03d205ac4cf0069028e3c486de8143125424986f90601021e0388396810305bc253407f8b0e1952020c7530df9004e00785cb0b7e004c895865680270104007801322a618dc0a6800f227a44da026c7010e6501060598013801e454c13780910c520ca41638315238a02dc0bd80130082003c137862906520c5405d807f226e003c1378329009a0a4a03fc00f04de0ca48a98003173e342c0019241173a07bc2cd8bc480834974310913b0206088c00e90b900062e5c5cc8bfd173a2e3406a8041018a0274093867f00a31e7c358404d8c6e46441284013801e09bc3148329062a05ec163862d0c56302469c804d00262aba026c003001e0b1c5ca826f0c520ca418a80b71189) (q (ReplayFast.packedGroup 6 0x375479181131ee537e605d8ddd85e206426eac06b1bd535960898f64986f01b40358d81186e367243ec06d10f930de0868d64985f01b40358d81056237e243ec1f51e7121ee05d90af032121be43790011fee13d4801486f90de420427b908290df13e427d908a8eaf30bc3ab486d8bfa126a434c2f90dea0c74414c6d30f7920360f58dde90130bcc05482528fdb0bcc61b47d18dce0a8a3e4c8770fa606144344771911e06144354321a2b210a430a832105c61774037806d0f92451c2ce85710b0e162c3e8807b1052203443d887d052e074c2fa84bd0fda3c447ec84ff021e07dc85487708fdb01bc00b802503fa07ec3f68f868fa3451c2ce858b0bba01bc036806b10da202441487d11ae203dc439486d80de01ac00b80251bbe371c0f587ed1b652026037806b002e0094299882f0fa236dc0fc8da10fdb436c0de47d180da01ac0f98ddd1aea19341588dd48f931f243e991470b3a162c3f081d322de1f5a190c6290bba0c843e887ed0f951fc68b287de8fdb061443b807b017a01ac00b80250c7620641798293037a1fc414281b11b491f4643487d100f602f4037806b002e009431d880905e60a4c0de87ed036236846d981f31b490c8605d81910bf201c4037806b1eba0c8443487d100f636646c88d9f09f214e4437916510d93d767ae87da864312cc3b086d306413d76038806f00d621dc03d8d991b22367c27c8539115a4594454432180de01ac7ae8d9f1ece3dac0f883209ebb01bc0358f5d1b2207cc1908d929ebb07f47ae83218642166417a86ae9ed701bc0358f6b1b3d3d760fa81fd1eb93d96037806b1eca36740fa8f84a2b317e424d86290bba15042a185950b3618ec8a682f122b202ec035819122f646248c3888f230a21aa8c4c06b10f645dc27d91711bdd461e8bd806b070621bc4569185830a01ec6ca517b80e201b40358f1f1bca044c7b751598fc21f4c3eb9177070645628bcc7e10fa60e0c3eb517780de01ac6dc8fd303ee3e228b8c1f103da3e728b7c07100de14cc1c18ff8a2cf01c4037858b0a454596038806f22bf1304290515980e201ac6f2915183da3eb28a7c07100d6379480dc1f12035453600b80250385452e2a181c2a28f16642cd9146985703a461551478d5e17e4194849a99c318e46705145a17200740f051418b9a17440d6513f82e2041289ec34107320e1a208c01f004e00b40199093082115862648560a273144465d4f6b9ed607c47b3513781a604aa897c6010af544ae12e80c7234911d623a8b8a8afb0eec2be86810e614496234812a81ff057406a80fea2330d6c2e9510784be075a01dc06d0075440e03781e30056030287fc58b0bfe15e287dc5e70c0d303e1b18c0f07fe16b42d884df1a460a8a607c73b0e7e1a6c3668c0ea1eb12ec26c45a38b46169468050ef8c020c142bb50ed8bca181a870c3c507a14336241848f08d5431617980a9049d43062b781b3050a08d218fc2f9063d1e9e04c80970f4d412e8258def073a415285fcdb91fba0e747ef50ad8eda1b140ff50ab9fa23f842a88fe8a1531b9c1524d3b8132025c69d509f85ea19462ff8650a12308b473c502983661382813c099012a11fa78dc5fb09353a8601581e09a1b343488a82f11a83024c0148019012a03cc0a74d3d894601fa69dc5c10acd34e62c2859c9a670a8c366879d0c1534c62b8857a9a5f024c00c80970056070c1284d2b8126025c1274d2789b6348e34d86ea99af0bbc66b4d1f852e0a8a68ec3d71915346e198863a9a2f177c31d4d118976136a686c0b9016e02643148317001d342e2218d0787c60ff2674c099012a33a2682c5f721fd340e1f0843107f934061fe8cff854633f6366873e99e3024c04a814c99d30f9c2404ce7803200ac0de4ce5816e00a40854ce194ba094266ec65d0d36136266dc0190056070a338c6710c11335e04980972435334e04c80970ffd333e2f58cce999b1b346664ccf8576182c338c6710f391ce639c865a8cc319841fd4ccd8f3a1822334c669070d331e13981a303c51a5e638869701f133161368cba998306a40d585d2997b023c12b92089977066c0f14cb786660a4a65ac3d7068a13ec1c64cb181aa2f82656c09107aa1b5a653c1fd1fcd32962f68642993f05b40604c978816115a64ac26b046e324e0ce82188f631ec43c84c8f8a5e42247ff84fb20fd321e8528608990712ec26f454f8a9e0e1a63dce37022e387a63ac2e5092d31b67998f3509ee3c2a634c4690771319e02c80f298cb15441dd4c6384de0a4a3b7c0470edd318604b82750181317e1e48e3498bb09e40f04c5981a203547104c5581c22e2a5f0c06517c104960ae8125250e03ea629c05d09ce070a628c05d0069312e26586030ba5065e12b8197044a0832623c17101b6042a61fc157231a03f261ec487095e1d643ad87370f2a100c1fe839b0b46181a61dd0f90e0930de0548150986309bc18b4c2fa1361902616c4b909b530ae1f0842b07f9309e348876298471b0c3dd4c2187ce103260ec353010d306620685c90c75305e316863a9827150c2b44c118dbe1dea607c2a50b5e137a606c5dd2165302e14b86cd0541198635986609813123c603c483096130161f3840e973f15ac5cf4c0387ce104a5ffc62b0c752ff61b9841297f7124421a84b097f30a5c17c82ba8d4b1974352855497ef) (ReplayFast.packedGroup 6 0x13aa406c06f00d6370c90b8dbc865f01bc035859d065e36e40f78dec865f22e4190832f08be178440a432f80d60cbc31d8bc3073e2eea197c32f017a22823fdc80d1b8d01262a488b9064216543fd921708be178431d813d028e0bc4176806f00d601846dc8f231bde378c6c38d4d07b6012440847fb8a92149c45c83210f96178431d887706be0dcc17987fb089630f630683b10d621e6a43bc0bb00d610341f384a31c260e6470048158c760cbc1764811811a15d22a6c63b05e20bb22a4cf630a9a149c2a480251d820e8443b8c3d0c1a1e4c3cd86e70d8612bc2418ed3035e3b64153881518422042769c06f1d9d230662786c690ef3b041d0839d0a9a1524190806f004a3b4c46088771dae3b6e7678ed989ce2b9a76bc59520ed3b4e03780250a7a2b9c767cecf03da07dc2cd8fd69d9f3e340f8859b1f4d21de19083a1117201bc27d8ca90c761f8c6fc88769d830c84841854d00e201bc7fa88b78b3607c4816454d8a920c842a688b71d823b1484187469d8b0e8476390869d8322dc03780710a3e0c8490b8ec1073a3fc42cc81f120553b0603780710a3e3fe42cc81f1206122de19083ab074611743a3c0bb00e2148c83e454d8a9222e4038854d0e8e0eac1d488b71d82348443d8f7a9d8322e41908071242e343c43d8f76916f0ea4190807100da3b0490b8f29022622da760c3ab00e201bc0fa8ff4916f1f8c29787e08e8f0c8484180710642117483f454d86420e741d183a10a9a117483a454d87420e8c2a488b90642485c69b854d10f63e022a6c3a10642152490b83a3079e3a9406183c9210a0f4c048806f1ffe421c036839d0a9a02ec03081130fc20e0c27d908b21121d1c836454d9e6e485c7954549864201bc7608ec5073a0e8c1d08ecb1dd63b7c1e48ee507a60d147638ecf1dda099c27d857d118215242a68c3d0c1a22243c983730eca136445b4ecf80de3b2c766c59903e23b62764c6e7054d3b1e05d85229d8b3b04038806f1d8e07d47714523a052129a28fc5230b82147a760cec100e2166c76a806f03e23b1a760c8b9073a30043fb4ebf81760642600c027002e17842ef837b18011fde2ca87f700de3b142cd81f11da51fde2cd83c9079e18ec3fb82f31d9d1fde0378ec11c4e0bcc0378ecd1d9202f401282190aca3afc11385510fed3b3e76781f11db53b3e76781f11dad3b3e27d826707b602f401283450afa151c2a8821b03e23b3a8bdc3212105414e0f8901ea09341241d4839d20a5412682183a3209145de0f890188e7b009c00b873ca2df45c48bb514f80e201bc7ef81f5229e166c829516789ce45328acc08b006e027c341867f23161b5c0e780f8a29716c42d28422a28f179432050db878a13a2854c2470525422e1588265187d420e2258433113142061f384a2a05f0c8422a50298bfe459a7fbcc5b07713e2e20284549ee70d141dc4cb182ba32c27b5c0bb00462e2a417c06f00d6370c0308e170f8e099c645464b80de01ac6e1806d1afe180432485ff0c961f1c4178df6917302ec03586290c5a208625283968ff71fec41081b711713d9e3c98f658dce0a827b1c32108b91e1e04f878701d93d76035806d1aee05740ab8d8702723652791c26704b237bc2cb8dd28e871d943a14f1980f614cc1c18e0c9e1f17e424d4f0d8ade40a277bc3e1221d30de036806b186d1c5624187149de71774857482f856220ba75ac5fd05c6126a6eac0e90805304e1f083fa8eff0a5c3bf49d38682274a439c07100de01ac6df882b9f1607dc7ea481383d607b46ed47c99a460a823e3c07100d6385c27d8e08864320ac19088130fa61f243e3856900de01ac6e18017004a166c75a47c78f8e07b40f88569002e00942cd854303863e9a3e3cc130f8d204e41587c90642304c6ea80bb03220c840358017004a070c40987d310e607b40f781eb1c2a166c6ed487380da01ac7808daf02263d62409c017004a070c43b8873102610dc40c81b5115121de037806d00d6370c78681131ec51f1e3e3806f002e00940e187df036a3e32439c06f00da01ac4394813802e00940e1806f00da01ac3eb8813112606d4439cda1022e3bea3e9c7d310ee223c226887290ef10dc21d88768fa71f6c3e984330fad1f2605d87c89d6b376c0f5914b1b5d375641585dd0176128c6cec2f1182d20ae1908d9d105630bc0378ffd03ea07c4843859b20653676190882b1b3a3752705c66b06cd3756617806d00de3c3c0fa81f11e72166c78c4d9d9056106c1908c2f00de01c47fb81f503e242042cd902e985f01c4036806b1c26360420d8e0a90570c846ea806b111e3ad47798e13105621ac3eb80bb00d606140c88d9c905701b40358d8105c61f5c4158115185e0cac6ce4ef38642375475a8ef305c620ac0e9846711293bce447886b1de61f5c05d806d030a064477b4ef3864221ac44780bb03221f5c0c281171efd3ad6036806f00d63ff46e28f0f022e1f5a6eac32100d6375405d84970f9317e4253432181760c8425387c8986f21f461b8d5d00da01ac6b2c10d1aed30de036887d00d6365243ec87d02260464757487d9d6a043c77947cb8046005c07947c98f96115c79187c900d60e5c88047c98c2a01c40358df910fa382c70c8d9d186e102c700839b05e21f2243ec06f00da359443e8f0e9e4701ac6eac3970f961774036863b1bf2)))) (q (q (ReplayFast.packedGroup 6 0x36fc6af816510f636643ad863b028e0bcc6a7813d01160314021809f0432362433f8dcf01aa014412f812b092615d23adc06b00e20bfc43d8d99215e1dc43eb418380e201bc036806b188a060c6de8d791c06107c27c81f31bae166428f88948307311440683d90f9601bc036806b00c20d041cd8d671b06107c43d81651b3e371c0c185991bbe096431d81471aa604f404580430aea36320c1c07100de01ac28f875b00c2099c27d88ad0fc21f0c1c691a30306469238fc52303020124038806f00da01ac03080b3175235746f28db91aee378c1ec834702ca107c1a085950b36412c6e984fb071a1c8438f808b04b2031c34a471f8e3e35322a6c2590a99203624480bb00da01ac01380230c5a062c4d89117083e1bec44547cb80d6008c00b85e101e62e3a2a6c25f1b95148e157807100de153440c83a90a463f7c6228ff88a4720641d4854d00060abc03885230f963114692887b1ef91f2e2a6800300e233ac43d8f6e8a4720641d4854d055e01248a780710a462034771452380061224038806d188a148c79981130fb61f2c203863b0fae122c3ec813d08f92266116809c903301c40c0854d20860abc0378fed188a07d48384815898243923fbc7990c19153603d8049055e06041ce83a30a9a1f1e20f87d68a9b000c0368f1d1e5618540368c1b0a9919ce29e807b22f106061578023002e19cc0c047c180da01ac0ad81651ad91c6639b83fe86931b4c18e42b79c4e07c4715418180d606041a4866506be012403682b7083e35541d187f71d650ade035818100920d24332835f056e0e8c3fb82b707b201bc0368ecb1d660f241e781651dca38ec1a28719196a205238cc0c3012201bc76580bd00c2009438c91a3189e46f48d283bb0dfa097c2a3822304363b4215bc06b07b201bc03680611aaa356415b83c9079e05946b08d43068a1f046b384f90e161c6462783b908c211a47b58d568f8301ac0378d5900c216542cd8d691ab632d48d1912a8f5f0bcc68b4349855e012424483490792115c332840508f60f3c038806b05fe18ec7b58df90291138e1d083991bc50e7e2f4860a855f01241cf82af00e201bc3e984e3205a07c47fa44e389c61f4c001839d115e1fdc3d781f100de009476d8fee8f5f01c403780251db626e2271c7d300de138c1d1903503e23ffa271c7d300e201bc0368061205a3cbc7fa88190196059412c83c9079e41e474c8cad0f5d0abe271839f00921f4c038806f00da01ac6ed8e091afe370c1ec8165083e0abc0f98e14855f1f040358bb900de370c5de806d1afe01c47048bbb07260184293863b0b2a050c70b87c71b3622540668467055e2262683c071180301ac17f863a915302f401389b12292003a271c06b0fa6358a1cfc07100d6138c4548d5f1ac60e7c2cd8d669153138c45483a30742166c77348a980e23b841d5859b1dc5138e02484e3180201c4037806d004a22a42cd85990a3e341c1d183a11ffe3cdc844841f09f62252683c07100de341c1d58fc103da3fd2683c07100de3f140f68ff8980301c4036806b0286166c2cc8c011c1235ec6cc8419095a223a600c06f00e2147c036806b180235fc6e187c7083e2252600c06b082e0e7c44784ad1b3d206640c906f075641c240cc3a7075241fa271c07109c6199440c859b116e22e669083a71a1d22de1ce83a3074241d2271c4e30c7522c62b781b7054e348c27048af8cca3452454c2430df1221e14081f110e521de30182e6903301c40358bbb17660e645d747478bf215a2332c027002e17842ef837a8c97199415645238046005c2f080f289c701bc03580271362004e009838e875b1214683434988161f2a024cf6300910d1e6f6839b1bc501261d68049068e0d241d183a10e8e22a445688191d890d260248321116201ac2718523115a14bc1a48e148a4702ec4478523185d138e44383ad00920c8445880bb00da01ac29383491c2635fc43b88a9115a223c25384210c96181c293807100de1e4c3b284e30b161492454c383111d221e3e583468e8f0e8c1ce806f20ea3fbc2cd81f113150eb60248321116201c4037806b075a1d1c4438445205e38247fa906f075222dc83f47479ec60eb405d8071069241f4840840c875b012419088b1068e0eb4443844508aa0c84458807100d6382440c907f0e8e14bc456481980de009476d43ad80920c84458835f06e622a429a8349075a1c8c34f86e70f32181c40c85a505450d260248321116210e44474347868e01c40358d5f00920d22450c3cf029120362cd81f11da90d1e024806f068e0e8c4068ecb1dd63b1c45684fb102b3b34776480d868e0e74600806b03021fda1a4c07b0fb50d1e03583210fa6203215bc08b0122350c1e68d60855f13ec13391a523460e340088349068e475415b82af0c0e16cc3c8454988361f5a271c35f096e138c26488a9115e15ac26c404980d61524190917b0092203622e8d628fe31c748d1850f234a002c07d404991720c842a4807100d601245d9854d1bc91d6e70e839b1c09012602488b906421f2c2f0854c8093152402488b900d6005c0128ba91b4e18ec17981bc8d5b12ec2b584da865f1f8c30591110c1a178c3f085270a6a1fc2024c5490642012484184b30eb61e543568121212e1f8a024c549064201bc0358049065e16643fd839f073607bc40648118982) (ReplayFast.packedGroup 6 0x1994190880d083e0dcc44985390e7b01ac43d8d9e8cb303ac35386588d6b005422e8049021a03ac353c7c70641196600a87e308b6005421480eb00e201bc3eb837322f2107c21087df0a3e14d42b886070f22426c32090290fc91526320909d0c15138e01f878a8483090410c4381a29a363a1a3c1bd09d9073e2f081cb8bba115200ac049002a043c07587c703960054024810f06421f8a0e5c0150092043c3ed80eb002a0e84024810f0746034403780610c1a1e6c36181cf116e3ffc1e483cf210a3a941e983450186072c259816522b1073e00a80eb073a0e84037859b039e262c0f88fee839f03ac00a83a1074618343cd86c30092043c07380bb00de01841e78347180a128c0e7837f083e0e047fe8ea3039612ca1a3c06f0e7a3b3a0e7c049002a043c3eb40c78f0a1a8200ac049002a03ac0888548802b03ac0e7801507021f5a00ac1cf00d6012400a87bf1b3601bc6e180eb00c2031c70a839b1bfe0f241e78e111aa20d140e540c782ae01bc0358dc301a202ec2cd8ddb04b203345f0841f185e1654253863d105d00560358bbb0726060468d806b01d601240e783471aa2022c01f817f177601bc6e1839301a202f40308025018e384c86384610c7604e41798d8b0432057489b8dd10d6a45cc0cc918b002a0dfc07d40c7809200fc06880eb083e0c94447886b0d4246f4058809f01da031c2438323096a1b0c383434780d62eec1c982de83ab170c2e882e0839f01ac024810d1b3601ac5dd839310f5060602480e7030230dc03580b300da073c60a887a839f01ac0c08049021e2ea40738c37016621ea0cac0b30c7506060c08195039e1a9c35486810e4203ac0358de306820d1c0368d7700de36e405d80710b2a3c8c82583db09f616041c6863d083e129c6f541cf81d601ac038819503020d1c0e7859520960f6c2cd8dd300de36e479180491bc6011c5d480b300c20b7c6a6808b018e18ec7ae91b0839f01ac0c080eb032a138c6f4804900da35dc0688d9502ae03ec20f8f62832b0124035806d030235dc068806f1b722ea405980eb00c20f3c6a6803f0792379c1e98345039636540ca86a1039e05746c381390c750656045806f00d636e405e8061004a313c8de86570fa60eec0ca8dcd0a8e369c10d8223046e02740638dd2839f06040358061009201bc6dc806d1aee2ea41e78d4d01d60f246f383d3068a072c6ca80d101f6106c20f8de91bd60c84863845507ce120409c8c16839700fc04580d102ae1f0c06286830cfe462c32c86d703aa03e20c0c0eb00e20e8c0c080c3039641241e78e8c8397060406580c301d60e742cd9019079e3a120c0c0eb073a01c403781cb209206047ee41cb8396166c8b3916e8397199407583a303960f2482d41cb81d60e8c024806f1fce07c481181ed1f6601b479280d1007201ac059806101220f4c1a281cb0d4225ac820877d1eea012c0ab8771039e46923bec0bd0ebf0cb40e6d0b30525072e0368f2500de3f9c05e80610cae1f4c0e681cb2022460c11b815702c60a4c7ba832d20811d6e83190590aa2403a192c165083e03ea0c0c59b22ed03ae038806f03020c947ef80eb2092166c80d4325864a03ae33280eb00e201ac3ad470182ca03e2192c0eb030201c403582ff0e020c9443d4701830203ac03887011d7e0cc468347018bc2432445c46b784861d9a192c0710cca34941d48d0e81d7060403880eb064a3da4038806f1ec207d42cd8f7c864b03ac0c0806f00e207c47b041898bd2108c35b8be681d7060402480bd017601c4037806d004a03ac0ab815502b2056c78f8f0b1dde3c9c79887011ed60c9423b83151e5a1934179813f1e6a08642b28f13031215448148c6d11791c06075815700da01c460f8c0081d7060402480eb0e021d7a3b8d18b01a2012c0e686588ebf039c0a8470180e20f3c68385e10bba343c1d3852388aa3482075c181009204640648039017a02ec038806f00da0184291877101d6166c0c48f0b1ce23f543e181870d060c6418d918b1fd61d7c02541898b3601c4036914f03e207b440a8e871e2e1f648a6822305de150c3be8aac81d70604038806f01d60ea440c8ff881d7148c3b8818100920464064803900e201bc036806110823c2c7388ff901a21f0c3c381890d06121c34c918b01d61c0402581fb052e0a8467e90e29083060440cc071229e07c40f681f50fb240c41218fc48fb318e4038806b05fe1d9c3ec8fa28a47060431c807100d60bfc05e914f0a46205442090a8902b221c03888148ee3060402480c900721afc8de807100d60bfc31c8771013a088c8a787d90ece221c40ac8730fc307b47d14767802e1d9a3ecc0bd118d1dc6038806f1ce207c40fa8e870b363a720c0c06b00e201b46bd804903021dc46cc815701a2043407d86a1237a01ac038806d1af63664068806f1b7e039c05e8061004a1fb43e58d4f079e0f2c6fe8e07008e0d0c3e982191b9d1f4e04781990cad1f2e01f87c3818a027a3b8c07100d62ecc3adc2ff10f51c7e07686990d69148e00b8025049206f2249c03f018a1e1a0c0c18100910abe2e6841283070dcc40a418180e201ac3e98e0908ba0c84244845700da35ec5d982ff01ce21ec6cc810d0fb6122c3ec83e708f60f242094049817a01c4037806d00d601840128049055e0604291871f0f96060c17f8dfd1af6)) (q (ReplayFast.packedGroup 6 0x19026b0c3830a5e10e430587990d4613f26afc2970bea16ca6acc45708cd22a625e857311512fae27784eb06ee2faa6abc6c31aab12442574d538c060b726a8c5431a9f17f46a6c4570ad135162178445160519862ec866087eb12ec31285d9052e17c467e86eb0dca1a6c2d983f50f8534760db8c339866425268dc17f0645320e64189fa9a1717e42bc45298bce14a2683c1b719fb0a5c150435986b244621adc033003e0d6a675c4bd0ae6154a605cc0b0c6932d62dd847c86b70d6c1a683468fc7348c15245a38b461f8a641c57313ed31de17a831c98db130429e84ea989b06d461645298a521822621c6010aed231e2a088c69883176c5ce4c3f8ad6197a61ec3e307c22d1261bc625097615ac61ad0d309b530ce14b8f66985f0f2420683e907ce261a615c7930e9a423a611c8b90c15307e07780349837308c2574917922e2c44228893c922f112c2278916980312c4873860697cf12445a24bd386ea2f4a5cbc5e5172d2f1e1779100977b17542eb8a2291070024441487f801221fa447c2f9111d1f662f487d8977300c44c342ab817e0aaa18ac27502e60c525dbc74d17d92ab62208aad0c192ece07482a2972b15ac5ca4b9385da31da5c7c5f105f2190a5c4c5eb0c112d46018801f01e52ab63c9879b0e6e1b0c5e34a6584ee0aaa443c8870f6d1f8e30587930dce1cdc3f149b99ece1832420c6231081262e3c9860892d714fc26088c691d718546ca486b835e21aa463c5fb0a3522f637282a0901b110c40648b99d921e4a3a5c3e3219a17943a548b7892a2d42042c537010922be00f81c28e971d2c30448ad8b6a18ea454c38309f922962a184ea913312f42b98556912b0d8c8714893a19e149205ec0bd0069223e5db909491170ddc444c1bb09d9221e3ca921490f743e415148738baa1764507486b8502094a420c65f0f264852417c065187d20ae21f84411635100e201882199fa0a9a352c5d70d49207e0d18273044120662fc8576902b10fc220842b160d203621f842b12251f9655b857315791a96312856b0d491f8e1fe85b105451a9625d86a48fc3188c2f28b9c8fbf489c30647db85ce33ca3ecc43517391f5e220844311d515f61eb857c8eef056c3bb44e3818a138a180c261060118862f48620856b024c15a47d3890e30aa3e3c4851a1505860b091248e7b09bc64f412581aa0492237c48308dd082e130820a8e1f0f4c387470d84c61c32385c0690e151c262ea8708834b069439e40eb82ea03aa3e1c56b19051bf606d913e8deb0be437a404b80ca012a327c0c30df901c6046862b0c5a024462190df1882023c61a925f1866083c62685c70b7e1f0a035c0bb00d601c417f862d0c522034410447582ea11d2024c5090091156e2ad864e8c2f09cc30b47c584ee03023e1c4fb0a4a21523e0c1b704651efe07382a68f17066c0f0478781d2340a3c2c305225d1df629681b30ade30b23b8c26d03cd1d9e3b286ce8a9f00bc00d81c280032e24000800d0a9d1cf616081e48d6f066c0f246b58b9e1482353c5d105b919ce0bd864d094919960cc91068c4310bc1f0842688eb038c23a42b580d60ad20e0c19d038115d61f3847c8967174c1a8845b899a00d2210c5e5223a19021c0c50b010d0cbe0d1862084b3038c23c8b8a848320ac0f887e083030c54452830e81d711dc252406d81b644d2030c4cf078613a2024c5c10b72171c2e681a7002f09b40f14015886210dc21e8b3480130024036806b002a062c0758017073a0cbc31d401780d600540368b930702002600a80eb009202ec037806d00d601846fc824106be0e74023839b1ae235b400b8d830b3616546ba8d85019a09641ed84fb030204fc1e58d6b1afa034c0aa800908d2347423089251b010606035806d00de35c42cd8d7504b235b4066801700c235141e88575030235ac3e08f6b08ee3602120cdf900da01ac00a80eb009202f40378061004a09046b88d6d002e35e41e783c91a8a35f401f83d3068a1f0c33f86d507720eec23085471ed635ac2ba825f044235ca120c3a3048201b41d1807100de108478881ed03e23c0c35b8a64884301b4037859b22ce10840f681f71e091086037806d1df607c477e424180da01bc1204381831618ea197c06d0cca306a120cf091e56166c0f88f14830301ac036806f1ae201842cd8d7504b249948de8899013a35bc1118766802f02f4036806b004a023c0458d730482351200ac049002a043c1974015802e0054024818101d60cbc086845d0f0a01ac2ee861510f61cf41cd8d96865f005407586a708b9005e00a8429030201241af80170a4e1854197810d0fc630f41978049002a060400b8615021a1f8c293842901d61f5c21086070f261d9400186150a4e19941af86730fbe3c343e290d905d90cbe00a8181002e1854024845b0702149c1af842909660ec434f8799065d12ce0248039009203ac0c08015002e116c1c08615085212ca22dc1810f0a116a259c4b321ce0cba32cc48507c60fea259c42901a21f6c22f84b307e6031c19243818c2a01bc035810f1b22166c6c9845f06e607ac1c04017802a060407580490d6a005c32c445b8cca21ea00bc10f002e1dc422e402788fa261a00bc7850cca009c00b837b0efa4594309845a8f0b01ac454818c8efb01bc035873d0efa13e443d8d908efb2224074881e8ee3) (q (ReplayFast.packedGroup 6 0x2a92592d06120be40348279057068a13d4590c5510af92bfe57f8b2316422c5c50284870c4a15b46c08b249227244c77650c9850a08ba854c1b103fd42965b68a8f089629ea84ec661166f15b45664b3196622cda80fc2dd1073037c2e94009801220e24ead01f1f5e089480649cd8a7614cc4e649cf939e2752845c5670b120862844c4c30ace499c2755085827e18ea841c9c30a9141d614e9082a0230bb400a8dd39bd2407c0fb8fae938725fc2b989809343374c8084015934200524dfc9c3091e26fa6e9d0751ba541b6844906d0c7e421a841c29f0069420613d81e28c87179432145498bca1522810cfe51bd607c48104c838262120253aca750ae629ca4fccc8313f11f963f28ab8a0f32b342b98ac8a0eb07dc0f58db8a0e3407c0fe8de8a04737b481181f11fcd41be1f28495221d2de6849803501de103a5b6c44508822a02443c489110d10fe21f8929a0de24a2323c647194a2db42478b78945f416481f490985f228ba218c909086110fe5928b41087e2df2837c44508822c5a798d03f203e0c6c7b849379e6224dc24a892c95eb203457a493b9276418e24589349ba73f4c8b88dd2800301a4000505b80b603ca82cc2f91475414e5458aa721c62a62825c0df05c1412614f82d895b72b6c7e981f51ba540c6633814ea05f0a5c519502d83220522815c5df136537e65378a6d14d21d2c53c4ae187de11f256dc1f303fa36e250fd225054126ce1798bfe910f221c8a349279356265c21d88d6886310c456d4909924e10bc49384491211243e0db8df8802b005450f89b288632b84218890e923f1114228891e93432684222842f132926864d08439132540661b18d8c9367246c216893291bb26a44d9843111b93b3e0db8ece840b08141d985548aa712ec2a950119b4e3e240f88f9ca01f03dc7904349850a0d227fecf6b0ca13fc6301851c9fdf0be418e4fed85ca126a765c01901e63b9a6ded0371d4e08b47e544258bde109432046c98d9208d23f1c3e31b791f662ea87d88f8706dc3f187c289973b2c26d445b8996116a7f5c36d082510968ff84249eeb175c2b78f749fab175c7ba4f638ad606cc7b14c0b897615ac6054f378fee136a5cbc645172e1eda3e4c7c90f8535e636f90f9054e0a8407385af1e6e104a688c56b1a212e6621a8b98981714dc6bc43f587ea302a7c0c6dd0e0527462b7856b13a13dd60db8ad69ed7162c87f8f698f5616727b3c6d50cfd1fde34d87f69ec714dc688478d8bd61e32688c607214a34425b2c5fb0a82126a59bcb65166d3d8622b87469ebb0b947874bb3852e2eca598c48709062cc24b1c1b512c53cde1af84de8eaf1d5c2584f35890e3742799c6f521a233f2798c48f092224aa797c4830cbd3cb60da8f2c9b1b18946c646c98d921db2796ccfd1a463442795c1b70f92344227fc1d309fd3ca61ac89869e4f14ac6164f2391b203dc4d74d738bae35ca78bc8a3010d30de2eb8c369e2b052c0a6805301e51f1e14b87c69607439402e81bc95eb3c5457a84371221245678b8b0308622452321c60b213a190a5ccc5e917313c7e06f81069da73b4c8474f1d821a12c23f0c5d50fc1355632f87591aa93c5e216844712593c56219844d123d3c4e22b861e99ff0f9424590f28f8f03a467f87c69e1700bc01983f090d30a144344b858c4618945c24d458892168a5d8c4890aed2dc60c28322966b43a430549cf933e14bc4e74afb8c4a2dc256bcbb10d9a0a842d585a517392b4e298853b15f5287e2218447162924a659b844f1251282614b85eb057127fe243848516c5249e4938ad693fb0a1418e47d78fae280c50f843f141d1f5e4ff87d7089627f24ffc9ff088a2822493c44b15a5205659a881512260056493801516552cd659a8d451e152cd65938b3508722bda788d0cf0a3d2ede2418bb69e172c542168b529e133f8c8298de89e0b03a476e43478066007c2628346976f11b42458bb69423117420648e79e0a239c21e8a109e0b113c21a88e49df705b40a547df8baa1f7a489c44f086a112c4894eef816e06446784eed9dda10f42288b029ddb245421c892c9dcf0254049814e8dd3176c3744bb18f3a2ec2772c98707a131062f4843918813b8e2e184050ad13b860d882a088c7118c5ea4edfa19e1482210c491086a108276dc1a103793b66091847096e3188c3138b709daf06c467e4ed5836e4352769c6e10e9d21ee43d859f0b5634ca768c5e717553b3e90a8ecda14e1e4c2d78f649d9716943e44ec79172183274cc56f1d313b1622e8c2e97cf123c5f34ec18a82163428f8ebf84da167274cc1b718153a3630184cd0ba5385624a848f16a538162e685c31c0921ee2ea887a9c2317545ce4e0583ba14925d5c5d51755380e90e860a9c034294303487b9882196c2d2887a9bff130429e90e49bfb0ef428f4d61897a35826fccd27054d377e0738c048967180c2594ddb87ce375e02e80590825302e2ed8c0a9ba3268c24189a48eff0be43bf4c878ad6321c87a4d1b8502346a6dec3e51655364e2b7865e9b230f845a54c2b9856181a6c6d0d321e9362e07483fc9b131b7c3824d8580ba0dea6c0c5e718812f562b985ed0c811e3614b878d17a935ee24a8b4e9af306cc8534b65890a121c5b245a381d2168a52fc44114bd35ce0db8c369adb16d42dc851a9ad70d6c4c34d698922) (ReplayFast.packedGroup 6 0x1c2488f8f110ae2190c17a800f0fb2115476f887720e11f668688eb08e130f246ff434987f21c241a48ad3173a121c55b852f15011c2610381d908aa0bb482f447f88aa40d4752822d044e3f245819014869327344cd41d987f2149c30687930dce07644f880af0e6e26140e2834908fe06bc1508acf15322af455385ab0fb111fe2768455098e087c57f90091d1208a47d3434986be2a6455e848720a50766293860d0f361b0c1fc853d03b212242a487e5095e121c54985731529076638482070a4e18343ce86d307f214f400481c5015e177c1a4862d204e2b8453a83d108f611fc1b7837709ce165431d8455025e04e401a8b2501823e0c0ec914122623dfc4e1863f13f929d638485270c1a1e7436983f90a7a071405783c90b2a2bcc5778b0308aa27f453a90610c7e40dc1138ea6964b0c446c84aef8c1a1e7436984ed098e115410f8aef1b7a18fc18e8aff95fe08941168e7e95ff399c1138f9895e72bcc8414aef9f8e3a8c1169032934b0be44b243498e12149c306879d0da614f41fc81c5015e2bbc1e8835f0b2a269422a834902fe48fa1a4cf8306920bd431f8f7e869318341a4879c934b18343c98737210625e432c848f13492bbe1fc8d6a8e9718fc7e34709840e0fe429e90d50912165429e820707f2149c59787088c970acc007864b050d0fe626183f9179a0f2487243f987f212d62ca8bf087f3149c306879b0d861e4c39b84c3015e0f141fc874b16622bbc57f835f09da16542b1926700b205240bf84b515792bfe559865915311d2e1038527015e2bfc2ca83c5076618343ce86d30986158c1e484ed24ce01640a4817f1bf248fc3a54aff87f22bbe2ca87b3878a130c2b183c909da15fc30c80bf17150fe63158d16864702e414941c59d6e081c05781c50526095469c83d1217a166c3d98e1b1649071610381c50b3630743d98ed1198a2b2c5458455191d07162cd820706b626c469c809900121ecc5778281015e177c5ee879d0da60c8c0bf8ed10afe067c57f8ad3079243942e685c1063a071402c814901d6115477a9003173a121c1fc87e51dd12e765ee879b0bca188c2ea8b9d0ada2ae46ab8aa2a00741cc31f90769deb27344b94aff8b36081c3d98c630dfe2bfa768c3c909dd1f66243856d0fb12cbe22a82ed165d2bbe5778eb79bfe31b429e836f06ee06f40cd85991e213ac625982e708aa417a577c20714f2081c3d98c630dfe166c5778aff894e115483649cf939e14ec57f4ae182622b8270dc26b04392c9622a82ed1649358e31d911b029934e610384c30526309613582710ac530662618c6d0b0a32542b14bfd84d608625e6c4c309d6422402e90e496c714f469c4b49850a080a37fc0bf0525081e1788319015e177c31d862b0c5a1bfc11182910296457412781bb0372003c92f8221041e2ee485c83b321be0aac8d08255076a2e2c1598127091a12941ed807123de081c8bf46ff8bbe0bc431d862d0c561bfc0c7839102662d2415981c71ad6003a0e3d13b038e089c1564b498c5a18ac1479153179a003a37fc5df05e218ec2e3806b0dfe13b2581c19d043d1bfe178814d02a22d2c37c419f8b9e067c581467382e62e2a2bfc02f169101ae035814d02a202545a580d923be016c0078313869a00d2094c1291d6e358c0898eb085fb0bf42bf868f0dfd002e00586d6831b034407d414b8522094a094c1291afe046477a4129821a043c6cd40af8626177c1788b630c7618b489180b318320ca419582b3031a472c5fe8129029611740aa9273072602bc0c58c250ce603543bb839697fb172409d8bfc9833177c178863b0796003a5fcc2750441192e31591310c9508362a8820c96c70c4c17891230bbe18ec22f881507252d2e019802f228626fe4d8800e929b0b744a682d88627177c1e78313137e117460c49bf86260f3c0a3887388ba1052323ce15169612445b143478bb621ca189c81501520f3c1898055037a131c4df90e486270f3c6ff80a900120c4c1a39123012613b42e684c7014e00d4098847d17f21734098847d08aa129c05f81e30c8d2fe61498afb817e129a579c97b092225da577ca730a5e299a53ad0170c7e404a218c12d029605ac0724313a022015457980a9079e37fc2ef81bd098e43941898431137d1c2653a8708937f166c0cd912308aa191e1768f0886272bbc29385950b360f2c57d8055037a066c891831305ea2fe470d89bf1da241e43234ed186921ef270dd0792072400c0f88e1a97f348543ce86d30e1227f44e14afb8b36003c31d814508aa0bb440a8f308be317c45fc4aef8a4e2bec21f8b3115de3b4417a859b0796003c31d814508aa0bb47985011879e13bc2cd83cf15e613b405484c7043e448c40a845505da27548084af381520f3c26184ed15e643923a5c97b12f21d2c4ba4af380aa448c0de92690ac6165c5794ed1887e3b443068ad09da31e74369831d050a2612579c19b08aa0bb440a8f0895e3130c5f88567033a422a1a3c0a9079e0d1a577caf113222bcc577856d1da14186819828521053dfe7bf906b063640ca6c8c2e7207e2cbe82e863f20c11f8e3f18d91165d28be18882e7145d3e0e7c1903706361c2286cc12f08f9435653a8548a1a7290c52384411499266e298899aa1a3170c76f50598c0641d42e95057a0b229da806ca2708062d026c0cabb0922)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x217442bc099012e159a418cce5017200ac0f480970a8e164c4188d7d09f2215a6becdb50aa23722418c0b9005607a404c8df51afa37047bf82b110611c2e1a283d308d23fdc3854dcb90a214e441d4da385f237826a4cd491b4608b46e548c99c1e13dc6df48bf8f12025c6e780991c0e383c2a888c912d622fa45cc537036a22e490a507785e22cba157c373055d3cb62b58f2c9c03380459250738c66404629b9010a0e30db41e083d0911318b45574789812e02643c4437986f22222836c4c703722fca024ccc70092158a829c5df20a541ae3b28f659eca16bc26e4c738b3631ca830c5dd0bc22052705ce0b0ced33362f58ccd19f9287650e81b312bd27060da81b11381414e12281be9b1b13745bac5af05411d268aa8748899715bc2654b39a37a1f2a46ec56b1b1920ae2ee85e10fae177c46e81b7167220ac5ba4b33888a2cca588cb1110562be2599c44b166540e62ef85e10e6540de224892ea06b16342ce493b926e24ec4a244ff8bea13fa819c5871fe61672818cead0ee21672792cfe71e4a0ac4820502da44a42a280fc5e12165405e0d986aca02b0c34082501385b20b740bb901f0209132e0db84ca9ffb15047fe5011836a132a7ecc37308191fee7ec87fb1b653f667ec81f103da3ea27eccf9103ee3f62806c6370496192a804cf9103e236ca767c5e50ade3b3a801c3e717ed3fee2f08c169fe7342c3d586ae9f97123c8a34fc992fa06d44a9434d937e0d340074fb580b61032097c4c9025d3e662c28a3c9f2b09dc1104f83929e15da7bfcf7f1fe613d47fd4f7f89f213dc83d4f69a19e007c85c4f21836206cc511496d9e4227640d8896c9e4306d40d989509d43013c76d4d6f9d42030269ccd6f023e34e26b7cdaf022a35ba788c3a11f4503ee06a80fa9e030bc40a64ef59982086230eccc10c393ba601b807c9c230ecc23d4d758bd238426adc17923c11f766ba87dd1ab50b4e16982c906753b46047808d1c913b363c28d0c8d131a2c3444ec5898214fc2754eb7834609cc0f047818f02041a758c3dd095d3ab613d81e68fa303a43e844cb9d5a16842654ead9d9a1822603c48b180d1e362ed878c9d4b07740de4b97886a2e5a751c5e70ae61902744c62d220139fe31591009ccf132428e4cd18932152a3dcc6a30f7131fe1778c7e996b01740e2423982d23342107c20f14ca32d413b855d043a08e431d47b38072034c064812b0f6601f2701c1a5010e3c5c01982cb03c937e61ec913c9b7b0f4c1a283869b27034c0aa812a9b23087410c81ab09d11dd60b287749aeb04640898eac8a0b130c2b1441d8a0a107415e4d6b8b0e16726b2c5870ac5140e0e985029a73044c7804bb185ea2ec220ec41d0b6532c61d984e8991f0ba419b4c7787c2108a617c4870882380a087c10f021a367a5e6cdb909f637925decc77225d2e76148859c970b180c3d185cf05c10abe15784ec968333041104b378a324202180c15f06012b3e0868ace966302a41e845538ad6154a597c6291a2d29962ae8a64964b15ac87a42b582f60ad23a9c0c50ea50d263118348961b176c5de4b058baa482a579c06523052bbe1ea8b0c8fe301943f84acf82ae063253ac08d196128be2eb8d92944f17e42bc827d103127fe87f858b0ca214f47b449cf99e618ea4e6c6292165270e314863a933709c4563494f86120c1c06048839dba37a40878f208f631ec4876487f812602641e8487d8b8617140724877898a0dc487247e58202039205ec0b901791f7608c810d1ae91f563ee844b089e1f523eec7dd08a221e23ecd153001d1ece8b086768a2f145c2e947a38c0614823a5cfb50e963f2a103c3e707d62e2a0cac81f0a3a16142c68220804b0094179820705da177c1c881948e1305a45c5461982a2053406c8c66896b0944129828d044102be2988b04804b009421480af122621fc25a837307a210542068099185e03c42e6909317e643940ce85950ac512d640a802488ff21f46ca8d651ab90fe61f38481027a104a0e3c2b3038e04ca1a4c625159d0c4e1b98dfe825f16142b14025804a02bc09783731d8a0f42097c4c3004a0dcc5f990e50b2a158c93380f110e500960128ad1004a0c4c5c282070bbe0fe40978dff18da13041af837706de067c0de819b13060d2453b862d21a23a3422a8a2e825f00941898b85015e260c09783d1076611fa097c35f170a2a5c1a4847f07662aec243909d07be120423d812f094d0fe60128313170a02bc29e83f907a20ecc4c1847f868e2a5c55d8487159a15b43d1869319d62b221fcc02506262e141af898307f206c44f743f9868e2a5c55d8487213a16c41fc82a113dd0fe63668b370c690d2654b89ff213a0f8c5584313804a130c1898bcd09d643941e281af06be017493385630b0a0d245138b4116624034074894e86932b245448abb156211542508533091e421a189c4c30c56081c05785df096a0c4c2ca863b0ac61ecc933861900b202fc816431389860f2427641d9a00a42447ca41c581320c4a012c1c5040e02bc2ef81d9004a0d246ff8c6d09820dbc1bb857f033e06f4015819b0e12447c1fc847f21a206f4746845505ce41c223fc637001e450c81843f99106040c3ec4349804a07641fc81c5015e273c23f8984804b07640e282070bbe0d246ff8c6d09820dbc1bb857f033e06f4012802b0336) (ReplayFast.packedGroup 6 0x471d8d43017e0014154878b078f38940fb80bb8b3638aa002c0011c76350c0648e2f17962f240028e2503ee38ac71685971c7a02ec71985111c0502ee0a9826907b602ec20f8e3902ea388462c808d15e502ee3f8882f011e002e0068e29071a13c46634005800238ec6a180c9017e066c89c8cbb1c6613c42868e3d07b6274c6298e308003350c0648e2f02a602fc0058e3d017607ec712878b198a146415484f11c660e8c0008e3902ea388462c871b0d2e1aa42878e310e4219ec03e800507120f4c62f40bb8176350a005cd43001602ee0fe8e2a8017350c06483c71c4205d471c83dd19c238bc0a980bf017602dc0318bcb179207ec7128e2d03361e2c0008cc505520b2c1608e330a2a174c07183511c6231c434b800b0ce9146605f85191975000606481530746107c1ec800104d2096c71e85991c550f1e6708d4319ca38cc1ed8cb3078d33966a18ce51967066c6594ce599c2350c1e383d7077a38d21e3c0d5011a054c05f83c699c3350c131825d1c5238ac64a8cb299af0aa40f04cbda172350a659c1fb1c492ebe5d78e28995f0784017810698d731ac7154ca389e209cc714826d1c5609ec71e806504aa32f4340858103af02fc31e863f094e38e207fc1d7224e03fa41cc0dd1071324671a8c1d1c6532160fe8e3a98df166c71d4c6b8b2e38ea628c08f04c246921a8c35118a130ee71682c91c3d30961648e2c975f3adc5c9c2c51c592c860f581f11c4a46446a14aaf8b2a38ea51bc9fd18763b8244fc625113d269653882f91469233653982f9146d23264b889a51309230e82b8ad0917f4254531489f8c4e2aba128c39104a20a4445f489b81a22bca440c59b1995094612885dd05220bb4464471787ba1b5a128c89b0b3616642dc85b50e2e13c428d85df219e0ef4019801f038631f4128823b07a10946648863904a231bc13183cb190a0d0c59047178b3622042cc85df0bba0a3438b8cc503c632346488033010e320427a8b928e2f226c2cd88810b320a3414888cd248208dc44f8087118634644558d3f195e332c69282a906820f6c38684fb0e2d230e2ef85dd11862e4e58f85371631233664681f518d5226e2cd8291079e233411b889b19192b6e054814c9193166c0fd8cfa8fb717743ed48c3918613dc27c8d28918732cc27a8ca2913717740fd8b929103230c440889b1a32343c1d18391175d226e440911f0bba178422a88c9113523362ef86390bc2094444f8d84919317742f088151a420e8c5dd489b978634941d08d3691030e44461888124922eba440c88107560a4444d4881918616e431c828d1a3240e444085990792007402e84e904420942461c5dd05220bb446183a919f5230e1488391117f17741768ba8915717741738cfa913f00cc00f8ce0913717742f082ed08be33ca440c057207121ee2fd88798b0a399a43acbe10fe221c6008838690bb21747d98fe703da37b242ec85d03ea07bc6d3485d9f1207ec6dc481d95b6408a3fdc39103d11f563ea856910ba115a0fcc16f032107a63fd81f903d220743fd81f903d2369242ec321094e12840ba90028fab0c843ea41f98ff607e40fd81ef1b6d20760f98da0901f30943fac5890b391f562e190cb094e05d45fb47a18c462a2a190ccd30b0e40cc685848906411be600c802b0df1158604b856b0ade1fe409787f487fb0f8421783fc80431e84049809502921584014801901e600843d3881c8043008429a880e8ac31f543d08093012a217443888750ac20522438c48310f121763ea87a1004200a400c85350fde03cc2b088518f4e22ac241889e8fdf024c04a81488fab00843ea885d0f4e1e840108093012a052441880e710a214d43f7856f10f521763d080930052006404a80f302911e9e1b9887e8f4302dc0c882f119ae026404980291d963b9c88991c3001e1f640e3470b8126025c3d046f9837a31b22b0cce9005200640794021804200b486742098132025c2b041cd8b8a173c28d4021839a000c4309101004217f437c852709360bcc0fd81fd00c602e404c80930112006404b802b012a0a4c0de870b1e763e8c7308f931f4a078c16482c507a60d1406180370f4e3bf47cf885d02ba03543f582610412198a41bc0b70e5733a4251402180421be4172470b817200640158293037a07a2010c021016e02e46b78099005202542938f0f1e36126c69d8837021612a42c981f51fca3c1c7f08f3f1fbe3fa427a870a8df3149c75a8d0c83d307d40fe81fb1f0d07366e581e9039a1cac29380b71d6a17f42b48191012600a400c802b012a052441886f901e6102c277483389f2383a418c2f319e11cae4618533110107366e58019005631b40de8dcb03d21cac4308cd70a4e13043d186030bbe02e4016849b058a26fc0e6472b8126025c636872b19cd07a66e5852703d22e1c68680b9016e00841878d6f22be19442fd883305ce21c46d188cc83d334346e58b870f1202e4430889b0bf220c42c981e9117d226e2938fec904f35244138d47044a352a413c227045236920f4c0b91b961e242c9802b03d2232427c882690cf02e405b8d0d061d1ad62e286b4906f026404a85c30901209e05c802b03d202dc18b8dbb1a1a20dc41382f910cd20c605c802b03d202dc01488310bf2230c085889b09f213d46b88dc9083e19246e248318b8202e405b83171062)) (q (ReplayFast.packedGroup 6 0x36c0fb8e251c5a311405d400181be09ec71e82731c52023c13c8e2f04aa036c0ed800b1c6a0f2471883410001002e71e8e29011e0d14000c4f107b600341c88d4300c6002c00081f71c4a314c718839d0712468c08291a502c6387a06fc06f01b600341c88d4300c600045e58bc922c638d404880df1c660f4c1a281fd03ee38ec5578e251c5a38f465d91690f160b2416082cb04ba13c42848e2f1c3e174c0b191a523460e241d0839d1c6e38c430a8f8a81bf01bc00080c1005a008471d8511010d036e7158c6f00420e446a1800103ea1b2c71340cf834e078a027c04f24cd032e0c98e3281770f6c12e800d017638a404780231c6e0e848b486b71c5e0b2470f8c7b0836058c43a40bb998e008a03bcc1d010e0d5c2744065898613b2020c34b0701005e0ad8cac80172f2c5e480310f1e38cc00b8e2101c2038c00583db07b20f4c71e8e391c6a11dc4c385590ba6192407540239642389a005c0cf1c4e002c71c878f1c660004011800d078e38ac108827104d6128c71e8e2909f6199446080ca804701dc70f800b1c72005c710802302ae388c09890c68047033c71380231c5e0f1c1378040804701dc70f80cf1c4e0ac4032800b1c72005c7108023021101960328e2b019e02ec7134065819e389c3c78e3300ee387c032832904e209ac71e8e2909f6023c8998664819f002c71c83c704e638a413d8e3d011e0ca41368e2b001a01dc70f806504f238bc0b18695009a032c00084a28197005c710878f1c66118423b870f1c69002e0658e27001609e41e3400b9c5e1e3c71980cf00ee387c06d87750d521c848c580cb1c4e059420f80650652037c8ea8c510015037e0068e2b04da0f1a06dc0cb1c4e037c715800d055201dc70f8165005e079465181e0819702ec715878f1c66032c71e84fb078e1e3c71980771c3e033c135826f1c5238bc158820b0ee9032e05d80db1c5502ee00d80ca802309dc0084017802e02ec71e80db804600a4000820c802f38ac1e3800d017638f400b8e2700ee387c0ae878f1c66033c018800104fa09dc7178e2901b60bec09583d907a6118471c8e35130e164425440bb802e389c02083c70f1e38cc00b8e2700ee387c0ae80cf000209ac1378e291c5e066415880ff0e1a38e43639161127204aa020cb211c55005e01780410176003400b8e2a81770bec3c78e33004600a400083db179e38f2020c02f008209e45c981e080830adc71d8041001a02ea020c4f11c5e0adc71d85090a1a05843c78e331c7a0f6c03b8e1f02ba02340328329004600a400092090082075c06042fb80ee387c046815d019e0ca4032872e83af09cc71481d7060105863c78e331c7a0f6c03b8e1f02ba02340328329019e00c400082a901be38ac0068eb724ca482471491610d0204ac2308563130e38d42a881610b06249471c42b780ee1e3c0918527056e09ec1e342b790fa073428d85cd01c9084603b8e1f004600a400087ab1c5e1b2c1588e268417449c33240df84da00bc66b40db8d72010436c81990562082c14282fa80ef0f1c03b8e3d04f6389c00d82711c56032e0f88cbc80ef0f1c06f80dd17962f242898e2b04da389c03b83911a8607d471d80cb0a0e38ca03bc211078e144c715826d1c4e019c06d8e21056e0234194851524ca145c71984fb0722350c03b89008a2f00c4043421181b638841e385131c5609ac714826d1c4e066415b8329019e00c48da9161042204ac2a3855108c2261c71a45139642389c71682c90a250ade1e380db1c42008c014815502be388c71783910e7a09e415b8d428a2b0f6c1eb8c908a2700048f043c7804600a400080c08717144c28b4329800200a412a884484cf15e42e084e884c70a747028e8c81ff099c20f84fb01fd083613880c081fb032408f807c81970df42b8859b0a3d0016131820c800300140008e27019638ec0f880ba819700040fa8e2680231574110400d819600161c88d42800302fc0068001228a001461d400d800a387c05f800d1a8642e400e8c2503c100360028e1f017e145471e8e2d0d2e0b243c54005817e001415483911a86000428a811300f638f4711869702d205bc0cd8cbb18b238e459b84f11c661dd420f83d90d521c841c54005817e078400e819b000a42e46a185150d2e38f2002c0bf03c2007485c8001817e350c0008e3b000a32ec1e34005800238ec6a1806302a613c428685111c7a38cc1ed80051c3e05dc0b8817902d638bc7108e391c4609a431f808d0192322a002c0011c76143471e85111c660f6c6a18011001a38e40bd816f000900460008e3b017e07840cd8e251c5a00442a082e68023350c71681f71c560ccc1948005800a388a006ce33083e38f42788153055203f435487210a320e3403c800d00222bcc1348263175e38ba000cd4302a602fc5e58bc90e3607ec0fe8e391c4a38b4715878b19760b2416282c105520b2c70f80011c4605a465b8e2118b208dc32a812f0d4245840b0812b1c6a1184794471b82f205ec0b78e1f0002388a34bce2503f607dc63545158a2a38dc63d811f02d6388a28ac5151c763114716468f86aa104a28ace2d017e07d471385151c3e0b2465745158226388c03280770a29146620f838a8a2b05b4717826902de38e431f83dd02d238840468153017e152c34a929f0d1e160427881e7198e0aa41808e28800b) (q (ReplayFast.packedGroup 6 0x2a1411b8a2b089e18c42d5859f0b4e188c30387990f221e6c35186f10d86074c27f82b904d23ac40ac82fc8a1300242c386310b3e2e8c2bc8309091243dc6b5852721d512c600483fb14ce189454387a1046e28ac53e858710760c847fe86af09622a1418381d303ce32ac30a8c9a896310dc47a444f80121e841fd8a670c4a2a1c2278a890bf220ec4a78ba2889f1e843128a870c4e29fc2c3844f0b82436a227c0090c4a2a1c3d083fb14ce29f42c3883b174615e418490f7089e149c6b5444f8c62167c2448a81086a30021fdc9df089e29ec54087a107f62a242fc86310b5623d4074844317960a8a227c8f5089e2a043d083fb151217e43188baf086e29f2227c62714fe16ac37388f50546039c602842915020fec54483190c4a2a1c3d08509089e12245e4444f8f420fec54485f90c4a2a1c31884b10ec21b4c5d3910487f7189c53f85ab0b3e18141fd8a7b11ea2a042278d3301ce117460243fb8c4a2a1c3138a7f0c6216a42cf862f07e64294557860b035e1e4c39b83fb06be01945418fd512e602a48704ce585e625ca384c70902a133861b6840c847300240548809051a1fb411c814e99af07747f848399072041265ec34106cd32ee18282e0996f0bcc12540ab815601f2659c40b20b52dfe86d85cd17dd2c7e0fb8dc296372c6c5bf8539163d2c6e299852d163509de274856704ee3bd22dec2750b7932be1d9908e995b3e7430a8fa6880718cc2014ca58a5a4232651c4c7033613aa50ecc110aa527064e08a1c993f154480e4c918bc2205469b4bdb97b626fa645cbdb001d32161128e6294b7022c0488e508def17a452d4301a126104a0afc15f06021bdc8b08ca086d70fdc023836a98f718b42e98c7187de0fb401a4b738b9a2dca637c055038531ae3118ad089a3134410b85628f8b025c3e24c1f897206d460f4c699af62dda584c48f09162c22632d27b05c1258e0d9896298bf05dc0b583370dfd266e2bd899b0aed2c5686b80fa9237244c58a84371235316e047808b1cf531665858c5b1b790b2e2b7828503660b2a583c91312662c1c2268b5298a717142e7851c970302a477249d193a227242b68b8098770f1451e4c258a22149260fc52d09b92f3e7ec85cd17e52f2e3738bae9793161c68548dd8bae2372500c5310a7628025d8c5e70a6218225d7c7590e0606148828bb109612eae049824c9727078c663826d04992d86177923516c11a9e0ed82790d4d1cce02e84e70e652dce072845a96c32f641264b47a136329259bceb9021e3be2593c55f0ba5099613282611fa1269617682da8b97269456245bd8b8a16f42e585d1168106562e785c50b96174466081948847173c2e2851d059e15ea1f2c3e5092a108a52dc5eb0bca296a590c64716e514660aa8518961f17bc6b449398b9a24e2490c9210ca12c2e1e98f72923f16e448f487b8a8221ea0e3d15d038d2c063158c0c95f3030c7744af7882e37e2444c62b11112bd60458ed095e705c48964ad78c5a003c31590de87eb188c1fa4aaf8bb62b5a449c5fb112524e61f690d080d718dc03549258ada3caa3e0c56f0f8124868148f6a82970bbc0a54777853a3a32347c34b0d1d11de5808b0f09222c2a0fec47703f9057602c910881f7057407d4115822a1dda353c5c30d4d059e0b3863f1915247e2e085cf0b8e3c5a48ac0f101de116a460c27903cd228e87f84530ca1220e1b9887721ca1734263841317a6307a281c5330a0521f629c85f7070612e40e9850090eb162c3c24845a0ee0092420c19d1f2920be148927702951ffe2fd896b22be204413d878a8fe30bc47fd47d18efa362491f47b383ba06b2281c5f70706140a3c7c5d510811dd621e900e8edf14cc0e98ff88ebb376c3ae416385de058a133c49f04cd1d5e30082d9202a0b723a4c5d70bb22be239cc439123d1cbe57a891515ee248421d8b268e37102c02d42db85b60b7413c80ce8e1f3d7c78381131b711c362ec87388a2b14542bb46d98bd61b2e2ea92288d931b3c1004689836a1ae2021c04306ce1a2404f46b98bb6197431a869b0d9a1ae2363c56f036e1d9437386b996ea136a34bc435073d19560bc84a68b1312040ba84a68b0743dc05d411b82361dba28cc1190f65145e2b590188a1b14347564515866e0cd44cd857a801b0f5c006405b80b62d441bd45138136089c0ec45119146433a229c2790f5908de2c38784809f08dc027438787b212b420b83870e92114a284ca81030a299a283c3d518d1136602c92308953196c2d384d887b70bbc7fd43c78a6e2c721c4c48f0ead0e063238b7c80c300cc10c821f04ee0182106c1b5041a0a9a1a8c5ff0bf21512194c3c50ffd0bee2208baa85971b2426d42b782f61942158cf8f03ea36c2139ca1712ba1df450c42718b120302108c3750825083669184dc8047008c7458e69044a3a0a105cb4709222d820fec1750945044644181111d5e04746bb4111822e04446ae41db8b86174416d41d7a102158a0b1c291066901be7098e170c7e37da005c06f0015058617c89fc8257117420740ff852e1f443c9909881c700d48498fea81c3029c1ba83d081bf09f464f40dba15e0a4a065d0af248102ee17883388047008c80582291f51008e11682271f3500361a18c648017066c1a8400181b6008c06d83911a86321406583911a86000406f827b1c7a) (ReplayFast.packedGroup 6 0x13aa181c48b16f50b4e8408cc50b39076e302802500dd06b64919037165106562c3850880df01bc088412b83b6033a094cc6916bd044629b853b1631036e6c8856480df01bc0ca8605238621e405f83030222281c22f8393025206fc0c780bb01b62eec0fd8c8882530c0c4174111832a21e418185270c0606b40378021122a063c05d87f1222a166400790df0a3501be0ca887900de05bc3a8406f832a21e41818643037e04ac5038875078e181422f83910726149c03785710b3215242d188e3025205ac0b4811108fa0cc4851412982521bf4169893908f921e60108527160e40d406046438256281c0ca8875078e00842938b9d0ae2163432180c105ea20be0c78c7e8ea305d43a841ad825e161443c8b9d0c2d04ae3028873032a1814010852706ea0db41e483cf17923e643ad81bf035a208409541ad899a06b23adc2ef105d06b60ee8cd7010606b2259c013038d0b3e2f088211801073618580c0832b06542e785d107fe181401082ed08ba28441b68b34832b06542c583c70ae212cc24489130a9106561ff85e10a4e23942e88c53039a0b3c16083bd0ca23e640ca875b0b131624250475b978a168c3ad853b150d23961ff86030c0a11742f086050042149c176891319ea1c64288851a8e33173448a840e896743fc1ff85e10c0a0084176845d12261c6467a85a315c20f9c6108b1109651c6630282ed08ba244c82e45a395520f1a125c24b18de093a1ffc6050042149c40a892111ca1c6447183ff0b462ad2554c53b19c90f1e29d83c68e9712142438aa880df01bc0fd874a966b17842078b11238602cc6004b119f6a103a503c6050a7614dc58847498bca120c3a448e5952214d453d48e391ea14d447f475d82ba104a38cc9df0a6a27a221ec71911c610f45034719885e112447244d587ce1d721ffcb6d07fe121c2d184d511f10ffe5b683ff125a2d542f2871887ff0ffc47e4aaf82f6030238cc0e90c16308c699879309ae16c438c43ff87c203a42f4839f0f261cdc1ff84d7184513561cf87930e6e304c26a84d7155d2c762b88c52924710f42178922949307743d145a3890e168a3aec5e10c5a1d72522c6230c4a2e0a521c625158128f624884350a91259e0428a88887f18ac80f4085994a10fc1788a3d0bc22ffc5418a87097615ac2f280848e93123c59a443fa14a32943a4843f0bd62a0c540896714860bd45cb4a4398fe32d24b3ca8114f605fc617849114f910fe1088b1d087e28140da8c328e93329410882b9149e292452190d3148e2f7424387930e920bd4517896718fe05fc2f28a47148630bc2488a448e9308443a48a4e99cb344c23b4ca59456329451e4b97972e29f2652ca6711ea339447a90950f221bc453e80f70be2277a51ec2111515228e1798ada8e93291c5cb8a448e2b123c38a465d9d6e37f228fc7491479084667d82108847330410f43298bae3372108c65d04220ca468e85e11506108c4518a66884717e4314858b0a8219442118f0f058a147a451ca8112e623d454281850fa10ca632e8a830bc2084465288a31a3a246c1944ca59a3a329454148a38bf218a42c585411146314c28fc5110a3d32962eb82b914ce2a04515897314fe15bc0d98285090618d485b86c505ea32943288a849a3b18a480f865c8653277c5158a8506522a1a68dc49f103205cc2ba4085810a277a67dc65d19e3178431490ae963314c458c4211842219745418a890c52407c17e845d12e6277c5408a7d036e120c2f48c231bbe29fa672c43d14f90846314865d203e0844541856f12e5084617e82b9151235d453e40e581ca084401a41179a7233947ac81171de1339669c8d8e90cf0c14384c867129d053e384814e995733f468f81af01ce32aa65aca2b12e634744ef4cab8fda346c4044bf585e62fd2612c5cd0ba23092180c1731df5002600483008f8b00243e24c7b801231ea638c00918e12dce0048b7282bb00240ae499b8012266a48ac00912291456004851491070024441445b8012116a64dc0091ff9160e004858284e300241384c61801232d206fc00901bd038e00480e29803002482c4bd180122f425f5c0091f0527fe00489fe979700247f9494f8012253a0e2c00903892de60048b789793002483a4bbf80122efa5e0c00917d512ce00484b2975f0024630473d80121cf25d3c009178111960048464958f002456347a980121ea23d5c0090f5504260048108960f002487b40c18012030201ac0090069208600490928f0f20843c343298a5a3cb2133c0090b0e334c1e283291236099c10a80c09237161c1e2832921b636442e0883b84ea2e8a3a4c3bd0a491976004891b150620ec7fe8a850a5a0024541891b10761d247fe8a85097218a48808a7b1502121c4ef865d0ade339232ec2b90cba1a6c0da84da92372a0c5448a7b1502429424389df0ec23dd44b948bd836a12e414b8d5f11791d8631490b30b6a094440490c5033a1d843d0c2211f2a09d42bd476180120bcc31490b304a234ac86285b50b0e2e8c10a916d0af118c617980a91662053c1d98ed88b4f0bc473f45099ad60024300912f0f5615e2258c58721b5113e05a85d287f7130c6b240b5801202d217ec91b160d0ae654087a107f6299c3128a87107629f42588a89086a14242ff8a850a621e8441d8625150e0fec53384b1151229f421a85090bfe)))) (q (q (ReplayFast.packedGroup 6 0x12a636c84a880c3133c0308ad89213133c5754647954e2424535420b8416191a584c5d718692bae84584e891df10cc4774ae1a49a2da256cc3c30acd2b4e253847c8417082c5b7848b16b1191e1058b7a8703191c1c08b2109162d724c7c98f21552b2e59b811902263aca556c5391391043e0878d828cbb16147cc865d025d143675b850d0a090bf617e891312652aa655484f709f24152554cfdf09ea3fa2419c8331b7e13d46e44a8d825e14142a24a618ac6159404c80b494bf194c62e83389027297c4098daf03e23e9a52fcfd7163e3e3252dc3bd002520ce27b883294a73e2473682291fa1287618380c0931f28740f8898e943b401464f902488ef339423b8b09162d250e50e86ac9267250c22684331265250e4a1843b16a51cd634887348a2f175c28b4a39894233e2514c6cf040523ae6cf88eb1b35278e625845b180127764048bf504d62d023a8c63319d61d445ea45ad8bd23582254ca5f14a9112630487930f2a1d9425444018b5a1002157c2af06e641b40dd8008875b0eb432c80e70891275e8918db893ab12ec6438a5b0d591c2e38580c08b7b17147ca85bd0af5263e6f38def0aa23732197c4bd065d257e4ac848712bd26264f0848713cd2596351850092a318942ea8c3e91a717ac30481010f2503fe48980fe918b1de42b584bb190e296c85340ff81fe28e446280af0bd6181c3c986e701fe27b476b8980918b03fc4f688c5015e2982462c0af0bd6181c3c986e701fe23144c78ed713d9231607f8605118a1e3457548c581fe02bc2f586070f261b9c4f685f1836a33f207fc0ff11da17c407f80af145218343ce86d3118a254491f818513ad2316306879d0da61e6436888d31d8e259414288c5247d234e0d88964918b046410145f18be218143c645f181fe02bc51a860d0f261de43b2856b09763cdc52d8b24865f0e0c28042bd88ba2f3a07fc0af01fe06bc66688e10c0a278c0f3c45d118903fe19780ff0c0a0bac6368a5308be3ebc1ff82bd1fc61dc40f380bf04f23774798432f815e17ac30387930dce0cbc0d78cfd13b90cbe2f880ff0c0a0bac6368a5308be3ebc15e8fe303ca0cbc3b8802f13aa041c46987751311294e07f82af17e603c407787a717a117c6302878d01fd0af60f683911bd103fe52989e914a603fc05785eb0c0e1e4437887930dce0a5c5308ee1135e23647918d050be20af417a89cb03a619444e24a618bd6181c3c986e70f3a1b4c6554a53815e17ac5548a611519231630282eb0eea294c62391f504fe2312554c5eb0c0e1e4c3b281b50d592a367b1895281ff02bc2f586070f261d9437380ff151a263476b89f4951b1ab415dc1b50366255207fc0af0bd6181c3c886f1151a2b7c4fa890d01fe03dc14b89950b960aea546c0af14c3181c3c9877914c103fe07f8ade94c315ac68884bb1c02296e0d7835f040903fe56c80ff13e9294e3ba8549a3c247d40b5854887bf0f7c2064431820e478406e843090730d54206423985e608e2088c11116350f962f783e4898b131441c4a51811a296a525c3e91fd5281e2438aac8953175c25443f58ad60fd21c4c48307110bee24382fa8fff14fc3ff45138502144a428cce910a1187689d861c940326c488048838f4e220a102cbf5040a2cc24dbc5c318491d2e8348dfb073a419a02fc0a700bd18c63a58a8d09062a3a224c35f0c6111062248441086a29424d2c94911e20be448649958c52407a094cbe7025124e62f585e714c1248e67e8a34919b2aac2458a9e916f2334565444991de1124529420b8416123c45b49198bbe42ba0b3c3dd02cd20be312856d0cb502be05780210a4e220c41740af815e1814417878d8bbe273401243ff965e0092057c3ff015e0ffc29d89190572280456981110a4e30cc0d784eb096e1e341f081b113292466005853114950ffe29383ff030620be29d800b01091d5e29381828b4727fc01243ff87fe00844ff8642810b181404241db8bd60a5c07484491a65067e68f85f1021a223a080c6e71dad01be05f84a2801704040ed8629203e20bc0ed806f02021814293857f033e180431485df004241dc17685a300161d5a417c10100de0dcc41748e58c4a2602471cf351ba212144db483986de43922c7c60118ca43ba272c05500b20542263c0bf10710b4e260915f06963b7a080c1010042076c03789ff0616180431485df05a6139402e836f1792174c2638509861a0302263c30b0c02149c2bb84c707e200bc28e904a898f008424f80c085a70c2c169830d0b1d0b4e185802113fe18042bb852705a605e42c743c782f20b82080c02103b601bc4ff8a010c0a115403781db020200844ff8527015e2b4c27583c7098e035c28482ed1e09131e302802103b601bc4ff8527098e14742e785cd0bbe238a080c527004227fc27584c70a3a173c1858601060a43bc1708c6502020302471c6010c5232ec4d2458f80420302185c30b0b1e44ba43cc37321c920be29384ee8ebb33ac3a8c4891c21190e30280248b47149c43b85df004243942e685c70b821d7216ec10105b902be569853b085e02ba2c6c4b3001d075e66381d68a3b078c8408ebe83bf180c2c681df0a390cc62e783308a9337a476e81191ee114de8c8911f09dd1426298853b12310b4e27790e50b9e170426382d305c10f1e010852709de0dbc5e04331833e) (ReplayFast.packedGroup 6 0x43c411c871904c72454209835f059e10a43fb8b2516e6137211cc87f1dde0d7c1798561113e098c19441dd89a613c430281dd04721124259809710fe0d7c66d8bf5078512ce5e985e118020212224c36d142108e65e990b9020616542cd82390792284211cc00f191612cc05481bf0c9507761f485d10b920b3c2f084d309e214444c380e103ba208443f835f0812336c11c83c38ac21124131d011102d07762f0808504c607742ca87a2859f0214052c4c910ae16147cc812f21b60f0c05286170a3e17845e98592814b132431584d105e60294167451f8b86147a2dbc00b010916466f38deb08d2361a094cae102522d5a037c1bf16061fd461f819d004a139c1ff85870b222ed410c806f0b6d30fe0df85430feb067410c8c950fea2c0a615cc3f07360ea46cc47bb886a30aa2c8c3c516621642212c42b0922121c1f08b0f084a1ed43dd87370d863c746814c578622003a629c0af0c112d663c987910e9a426c5ac450b8a160e52438d16b22aa107c1ec88710649312e78581a095c304a45704c4782da05bc40c44538d5e114c6854c3f9eee0e8c6cb4bcb8b322f2a3b8ceb70ee2093261cc8c11d5a1aba392c0c30e49017e078805e986b18041828b6f21dd2a362e18a8c98633f7c1ec8fe4985f166c86243798b9a0de44104c278c5a2f1a3dcc4910f7127362ee89cc984b18ac8574591898601941e2859097ab11cc25142d38c0637fc29e8c6d05a6017475247b98bde2f543dc88a8984708a48034c158986436a48fc91f217a43925d5cb4b1e292ea60f18f0b019d0dde1b78377179120ee301883a840f42841034b8d85e63a225bdc3e70eee28725bcc1b5186d2dce0da89ec92bf06cc0da895e966b06d40d9895c825717f42ee812b05ad233e0d981b5119d2c2625190ee960f06dc2674aef8c4a240a546c5cd0ba2404a48cc6fd1232206a52fc4471ba9133e29584ce94bb0f0c5984a1d8fb22de41ba80f1082922b62b788ac939f188c6aa424f88ca093a456c1b7161122ae1de924907a1206e1f38ad280bf0dd402f48179036120c40b483b9aa6035c4a6459f8ade3b522c9c62b0b3d02960528b728ac70064016837b10fd145605f8592867b161c5d18aaf0af109c661b89ec8413025c5d540858a2a0bcc0b180ff0c56181426980850a6a0824455863a841302a4179862b0b2a166c2a282091012407c138854f06791456269860502c603fc2b180850a6a14541c8860502c60bac26980ff0b2a166c5468eb70def06fc4d0451582c60c4430284d305ce06fc82085151f65158e48d8b350b0e0d4441d8a8c8a2b06cc4644217842e2fd226cc21521890cf61798c67029d0cde2f083e7078a2f4c5fb8bef026202d486d864904ed058e0578162865b116440a8cf2862f2ee45c5416389a6058c18b80a905e20a440a583db218a06745b981c2862f058c2f082f117fe18140b1825f0dee244c30387930eca0c5c59290b106030d7c508425f99e2058e0b182f10c0a097c0c78d4105d20c0450e8514862f27b4363898084bf058c4338c2282c70bc412f80a9062e058c1969205218a20248598b8d033a136452e416384be18140b1431784be02a4780829118fe2e34862425f84be42941788605066e0cac18b4337831e34343028b0716f50c5e22f8cf5139d0c062df88ac84bf181418b90b105e20ba419b833d226230c4180817b02e605dc5a89181004e3c54059802f0c76297c62b8cb919ee30e460a8ba919de326412f80c915dd0c5e878885705e2309c6128563062e063c92a833d0b320f2c2744c27a1e2215c6128563062e063c0b98f00984b43c442b860516f6308c0c78b0698470bc43028c8e972f2e5c69048af806622ba124c2490c31304e2658974967b15bc59e4bc586be13725c7ce7509f63a72565cb8f15961bd2138c3c5182e16ec2dc847b0902436c0ba827097830bd40b1c2e902c52d667e58b5921992d1e1f38887a1b62fbc2b8888683f70d8c0fd4787985a2d1c3b1459f89923002224c5d5089216842cf8cdc8ac702fc13a85628b7b03a43c341a9835216f23afd1530ebd1ece26687b28fb30fa467041378c5a18a485d800f0fb2071c09b86fa81cb292c07242778c5609da0b3c26902cd163e182858e8ebf09bc3af48bd8bb622f25cec5dd1921032e82980ca972f0e7468a4b6d80322db20a8c15101b219ca254c4a90fbd2dee17882e906692d662b88cb0848309045ac8dac96e7006c078814e8f670a743d94b6fa09249ec16b491982f215d23aac62d1231111625e8754856316541e48bf083f7111432c41ef856207ec0f78dc4901f16744078292889f18ac2274b6d816e02e488190b903d12da65e88c7a839b0c340e64b59848236fc0f58dd88a3f132428f422f9f0208ba5a9c62919821e825a0c5cf16e52cf60d98b088a1b07942868ca2966f3d6c78181131b652cd66b586ff18c634f241dcb1f10762c62267c383099d2cae5958b3d07062bf23a2c5d70e892c662c38b1917451da668587690d5d16462b384e90b22324a590c62515992c7e04191310af52c6e24f90d896331eb42bc456384e2158a588c7690af12bae2438ab495b329bc2438a68959712242b88b7e821f2b2c0878d668e972b643a54909983a021c019890895b32b646f883a320c92b661d4839b1be52a9e8138c7108f9136e83c8ad0899f12e427e8c2709b5)) (q (ReplayFast.packedGroup 6 0xb642fe84591fbe0d0479f8fe501920fcc05080431cd902860bb8fdb017e056c064806300e6051c53e80a1047e01cc0ce89a10476317a04fc07302fe0582029c07302fe1bf4387401180e605fc08f8fe304fa3f9408c8ec30e1e035c0648c99193a17142e780531cda00dc0af82a905a20a746598fdd055a083c7ef8c31098e0a6c01b8fe502b6032404f8fe102463f6c01b8fe500c603cc00880a19fa2099405040118116086400882231fd2027413491ae855b035c6598fdd006e01cc85f820f877a1bf47f0809f1e7d057e039817f02323b0c8fa870e81e70ab479f8fdb006e022c7f28063013e1e947f091a318a246947e8825b04d23f4c1078fe880a701cc0bf811f1fc609f408c8ec30e1e032403182cf23ea05c479f808d02ee3f6c05f805301263f940ad80d705520a745e480f3067e2a9c205823f1fa209940508a9b08d23f841a98fdf186242fc33440a1811a02840468ca102be45cc668423f843208ec11f89a0859f1c3c06e810484fb3d7c13e8db88597329c7e942ad99663f7214dc6fd1e7d01061d383ab07423f747f380411fbd09f6387811924fa3b0a11ac8630e61058638781190e523b0a0aac15502ae3cfc37e8f06814717e468587ad0af5005619c816101460aa400a80ff15b210b44c4823506de150c26290cf0ffe10f40e9827d0f4508d6051833902c200544c4829707be2b6468381b7124a1b9437385270042426c381823505361bd41fa831f09562a3a11ac3390146262468386eb0d3624843be843c82c30ce41118161123618c20b0c6310146005419c8ad9053605844148aca81470cd405182350c610a6e1658abc84fb10f42998a81090e29ea11ac2351a9e09f4005842c84fb00941b7842d0672132c4c44235846a009415683df04fa0a6c165c48715310ab611a8025078a3e642a2429b957a09f619c842d0bca302c1b742358a4e15042a182cf0672005456c8989087a0dbc25c877d055a0b2a118cd890ef9028e051852700422484005842d1aa20dbc296843c8147028c1188d51085908c61188989002a0ce431982cf06de12e4616876d0d9a0a841538ad9053609f4165423193120dbc21e83390d8e1c0c00a833915b2427c4fe40a39312005419c8ad9036218cc14282890c122ec42d28ee10dd61b4405190a9040608c411a8665006e1c92144c285036218cc3c9879d0dba1b9c1448234802b1194302863105e20ce411185b30016153460b81bf059e005422f8c88859f0ce4111895f1382121c16745b388ca058c318862d05e2345c1b7454d8eaa18c2292d0ad0ef913963168ef288cb0bc4318862d220210b221eca93090e2ada1efca95090e2ae219aca2d090e28ca10ad15b066904261e290db0aca173410a810917ed0dbe5758a9086730dbc216833907be18cc808898887bf06e455a848707bd10b654b84871575100e6388c830069100658d80c087ff04c41f78bf687bf06e454843b5988e06421c7c809108243121b7c5dd06de0e3c606862d0c610e3e60b88e286df0bcc19cc975090e25ea159c6330eba3a8a156c76d0d9a0a2677082a7053609f614286d30d8a27f491f820302320564249848709c508862168ef6842f12048a08c708373177c06cc2f3015209f43f68adb01b206e48598d630b8e01ac5a580bf21ca08846174109821211ea0dcc2890986222c3c481b9042e00d2144c36f14b909f681580a905e61e3488085431d1248142628987001d0926054814a83e71acc20041c78bc230920d4c81f061606a487787a1163e0b840bc819d08ca052a0e2c06f025d06f606487728267153c27281331756070a0ccc0e90806303a099c249037d027e1a185071ece027a093c6291e2d037e202837a80cf11842504015887a06b42658014803f06fc0028c8c802713940de4005800a3c840da8960800b3c844e44003803e00c401680330c5618a43168003217207cc1ef828900ce049c007838f00260c445fc867301220acc18c82ad0a9a40340cc88af2242088c002827d0f52037c429839722fa472c1ea917e800b088c15683b50b3a001427386db058e0036026800c824f0a2403386370c5a171c2df86290c56007c01880330766437c0e2848d058e0e6c1e581030266166c2ca808b0566071c1da8525239e049c27d88b702ce0ce485d839687bf18b4314925f03ca317432981e1055a13c4093800f056602fc13d808f0766473c1da848d00d212940b3839683e70f7c293801f217200cc2d9828903e60ffa2d9c65324b607820f9c5270b8e16fc0e481f30a42296c15943df803e42e401983df12ce040c2a081e505120ffe51581d315090f7e31b83ff0a8614dc08142a5897606dc2eb82a50f861b941af83df0b651e2e260853f0bf63b7c3c5827b219e25aa3d1ced7050a40b2151c6e70e6e0a8a3c3c5730ad61e1a38cc2ef165d0a8e15185b11b151c060058ece8cbb13247cc83bd118d164e30184c11bfe14f4924851a837736947d183a11f4d06e60dd81b90069158606887008a3f0b942fe82ec896f32542ce44b380d202441e991a4889327040c283c3857627d40d8898c8653150432e42cf934e06c450542638b6e0b3c11c81dd8c06077211cc16301fd077616785e10c0a077431683e70fe233a45e980ff04721124600423983ba33a431685e1059e1fc407f8b7b07ce12dc13141dd859e13c40ee85cd096e) (q (ReplayFast.packedGroup 6 0x48c7f08345001a447c6dc803b1fce0324031800707aa056c04884b324ca1a548d18c4f0d1a0e341df849d0ae600da01ec171012a00f201dc3a301ad005e6dc80c901423b0c01c806302463f8400383d502b602440088c9d08d2364c8b980510d0a152c35e8255030e0c641418fd30b360a4c0658223013a39b2006c00d1e7e025401d8171028a048c7f0800701423b0c00880630072032403e8675002e00f612a80c08077001c0508ec300223c1c01d8db90072032403e867510e2035a01dc00d02463f840ab8152801b001c0918fe101423b0c23485190289001e0918fe1000e0f4c7ef800d24923f72006c03b02463f8400383d31fbe0f5c7f4800d1fc60284761803d1b7200e407e86770cd60fdc1a18366807b3f9401d81231fc2001c1e98fdf07ae3fa40068fe301423b0c9248fdd07ee00f40bc8395219e142c30d803108223f9c57e800b021500f60508ec31fc60fdc0088f0701a20672006cfe324923f741d2800c800f00f47f4803b1fc6001c0208db902ce00f47f4803b1fc6001c1cc83a51fbe00362858fe6800f00f47f4800d1fb600ec7f180a11d86001c6dc803901fa19ec336805c800f00f47f4800d1fb600ec7f18fe502463f840508ec3013e001c01f825b04ca3f4c3e2804f02ea3e2479f80d30b36447c7f38fdd09ae0d0c08d836b0d161a72003c03b1fc60284761800700d23f7c9248fdd07ee065a04fc0cd013d00fe01e8fe9001a3f6c0ac81231fc2024436b86bd007d01760ac803f802205dc04f403d801a3f6c0ac803b1fc6048c7f0809101423b0c134803d1fba0174736803f018a05540a280630381055601e8fdd00763f8c10781551b71083e02e8e6d01423b0c062803d1fba00347ed82690ae205640918fe1012249247ef806924ca46f48c882190ea5070689480fc80bb00f41e78fdc807b00347ed826902b200ec7f181231fc202440508ec300220fdc01e8db900ba001c0cec4930339065e0918fe106860284761804700220d9c389866701d901760918fe1012200ec7f1800d1fb60564134803d1b72028476191231cda031459c9264807b018c1d380c9225200f2006c03b1fc6048c7f080a11d8601747ee804707ee0d0c0068db9074e382c01e400d81423b0c01d8fe300ba3f741fb8fe5002200347f482b50f5239b404a849301a63cfa006c0a100ba3f940bd8baf02fe00343f787aa801b048c7f08fd10aa23f747e991911f12065c00686da80bb051401d8fe300ba05561d080d680bb0f3c1078e6c807700ec0918fe105163f7c1e9806901220284761805d1fba42fc1cd81551fce166c2ca8fd31fd2033412e9265237a1f2c0ced1231cd9017601d81231fc20a2c7ef834507a6028476183cf1cda1f2c33f86d50776447c0918c99193a36e41d18fe70b36165431d89a121560174273823d038100ee7f280a11d86004401d828f1b7200e4064807d0cee46f41e7819c851f447c01dc03b01f3031406489d71cd900ee0918fe105163f7c1e983451fba0a3c35f86a101423b0c034809100220554932825500763c1c06880f90536024c55782f71fb50a6e09183d0807705e401d428f8cd6313c0508ec3008e048c7f083b906d21184269821109410a2e050827da19e0e543478b6508a9020e2ae808282bf326464e90848247057c091423f88c2261a0afc3c90722057c1de90be82bf02841e48ec3072236e47ee804702bd08ee192841f0d521c843d240f581a61c7c07a42198136294c7c4822d1fa609ac11183c91b21083e0a280a11d8600fc0afc01102bd055e0508ec3007e004478380d102ae083c10c869901da1f2c271867f08561b545db8b0b1ed23f7a10cc0a11d861a0c3e5420f81423b0c5678b390d4106763e58e6c82ef03345a6403d807a03f20b3d11f1fb905867f4825d1fa5057e57c80c30e4d054e1e78e6c8197032c42e4123879639b2050c12301421cbc7f141238142115a079c011094224ec7f240a1814203cc7ef92491932327420685c30ba2144207dc381010a04a2079c0a10fb23f8c07d8fdd184203ca07dc1231ebe02847f183f300220f241b98fe1068a03ec88f8db9074208441c386551fc903ee1e48fe106e6048c7af80a11fc60fcc78380fb0742051688f8db881f7106c1a2801104220e1c6de8c591fca1c7423084a50a1e05d407d8f3e8247028464e812306e6444c7f18011223e36e41d08ddd042205a40b7891d0aea24dc7f241239fc600447ee8c21218e04d49388fe51e7e3c1c20c8b1515ed02861f98c9d081602840a1911281433f748e18db91ebe02841d490bf1fce11742a0839481e7433c7ef839914fa106c20b8f0721ba3f92050c0c9007a004403e86770cd632f41b38fdf067e433a04fc5991fa500de2ca8fe88023027c73683911b7200dc0618063011600447af80a10b2a166c7f48fd304ba03cc04e867f0d0e1b8c1458319032207e40a987171fc903ce1118227045a3f440378f8881af49247ef40a1813e02844558fe91fce008404f8e6d072236e40618063011600447af8c99155220743af8fdb02ce3f940fc828f158d02861c88db90b320b2a04fc0111ebe051464c8c9d0c75014e355812080230044021c3911b7100460bf807302321c3c76180d70022010c083883b0729010e008807302fe047c7f1827d02323b0c3878053013e05dc06b807319663f7485f81070552) (ReplayFast.packedGroup 6 0x48dc0dc81c282c3177c5b441558b9226da0a9c56b13a905160059214815b02b45d640478e6e1d34023412389921504407411580de0fea027c04f00f32aec08a90a51502051455b852f0bce181c3c887410f321a8c34f86d10f261cdc0918015151e211c4248a9d07fa0e0c11090e30c420d841b280d102ca01e41d780d1108e212403d85610d42195c4f38299137101e61c181d30a0608040ff850104ba0f7403c84bf0cc5051602781571096168a027c11502ae150c0a28ab71aa2013a0a2c4f1028a055a091c9e7024606e40ab4123836225ea08ac157022a048c0d782bc8247048c4ca8115004a055a091c9e7022a2aec54081670246054c55b815712f60554142884514dd055629d85e70c0e1e4c373897b1dc216c42d782a70f221d043cc86a30da20aa442481ff0406074403d8079153a0e0c88784fd084e0f740b2889a82a70c4c0ab4123822a2aec540853b02ce055c51985eb0c0e1e4c3738153156e13040918bf282a7058408ac1570a8621dc0a981550229059e0ab8eed1576054c7768abb02ae056c08a416182c2279a0abc15711f9057e0da8ec882af2a0455a89e702ae2aec29a84cb12f6057c3b08abc82bf2a0455a89e702ae2aec22885350c1a1e4c39b81670eca06d445c89b901ce16bc26e835f10e5055e540815f02ad059e547801506c6297a0afc9e7156a057c75a85270a8206d447e8ab700f6059c3b286c71d92307c4bd80e906be061c5474167956a057c75a89e7036a149c36782030502169c55a815f13ce06d41718167037e063663c8ef282cf0bbc054821482af279c55a8a8114de055c47e8539036a01ec0bb897b0a82059c367820304020a040e4859d10f60e3a0b3cab513ce2a0429c81b502ae1d9435680d71571055e5408ab513ce29bc55b852b02ae2af447e807b02ee27344bd4157956e059c0da852b14de23f403d815706be2a741c1843b02ee25ec0c38ec90e460eba0c3c0e7216a104a0bbc1b5050a1b1c514417187220bfa0abc5ed036a14ac60f87630eda1a443628a9d02ae22a43158ab882cf188c29585dd151e00541b185170b3e2ae44d9897a82af01ec101828502ad05860b08abb0a6228cc0e984f105ce03fc6668007036a143455a4161957614c4519816111a625ea0b0cabb1466074c2f585310ce22f045044115956e058408a8ab482c32adc51985431502247c54e838320621dba0afc9e7150214e45198f2d1572021455d8329022a2ada0adc53f009d055e606897a82ab1e2c4084153828a06e416941458a862adc47e8a9d150214dc1ca8f18824706bc67e89e682371b9c2f84115950214cc51981d313ce40bc0da88fd00f6287c1004107971e3aaa07ec39d1a3103e67be8f79073a367a079ced319fd03b62ed88e081af161432e40d38a86220a066cbbf093e2faa065c2430b39031687083e7180604ec5fb40c38586041a058cecd064502b625b8504815730645b140a192c6272c0d88a248023233c008409f85aa033a04ed1f51e3e10c204bc42b0bb2273a03ec5f3070a31da034c3e316b1018e1f383ff168e2f4c05a405d929e1aba028c1d3000d013e26090e524921ffa026c5430e8d011e1f183ac808737bc0f8902480832f346f7403f8a723cb201ec5fb0a823fb201dc30b0a1244ba01cc29105de0c148778601061608dc63f816f0352093a01bc3a7217a3e8200bc1b312b5004646c81b111d1003635c8270800f001c05090cf06aa09f47f180a1081e1cba003c0071ebe00340b58c99193a00448f086fd151a30d456980f28023001c7af827f001b0e447838fdf02463f840508ec3002236e401c803b002e00346de4017807600dc6dc8f0702463f847ef83d307463f9c0038f5f0022326464e83cf0c76005c73680c314ea04e479f403b806e36e478381231fc23f7c1e980071ebe107c7f2816f00760e0c1d190c7094e3f9c230863d0b2a005c58582351fd100ee7ef80071ebe048c7f08011218e11841e78b0b1cda1cb433c8af8806f02847618db900723c1c06881231fc23f7c1a283d3000e3d7c0088fdd217e08ec7f2816f218e129c2308b0b0e5a1c441b484d30421003638e87210a1e19f4055818c800f001c0ad80a11d86004401d800d007a39b43e584e30d0646f4245918b006e2b3c7ef8f0702e21e5a01ec15f0075003601d81231fc200347ee80a11d86001c1ea803d02be39b201ec3430f963d9c1dc4037806e048c7f0800707aa056c048806901f2499201dc1231fc200347ee8343000e02847618f3f08d2364c35d804d0a0d00de021800d1fba00ec1d4803680770034039803d01423f74003803b1fbe433c5258456807700440508ec3008e02b403e867502463f841ea837d13a621c4783803b1fa616645548036807b36e47ee80a11d8600447f183f7074e1054488403b84b6095c12e8fdb1fa23fa404b879e806f3f9c00bc59b0b2a0582006c00702b602847618011001a3c1c0688017159e1a848c580b10d8200dc0568115030e3f8c88f8db9007203b414183f31fa6117c2cd8f12806f001c0068f07002e028476180d102463f841ea815b012200445f080c90289005e20f80d6801b447c00b8f3f001a1184579400d801a447c6dc803b1fce005c79f80c900c6048c7f0800707aa056c048801124923f7c01b8383007a06f490484910d0216542c08fe8806f447c00b8f3f007a))))) (q (q (q (ReplayFast.packedGroup 6 0xcdc4f683011649094e473856f0fbe189c4f2856f11ce1f7c31289ed0446246a121c1630016132c11b89ed0c4a244c3068793145e33c400a40d981b203020fac5e10659070e93a82528317375c0e1401b803600bc5ef4171897214b459e40d9831e02ea04ed07f1fea07d4704403f872205c401f88e1009e10dc138403f813a00fc12182f101b2062c3f68c2701520ccc0a7854f1011062e052803f01b205c404e818b01d22a3c21b825a831706fc07b872f1d79027601f824301b22d442ee809d0316470c07b82871de5062e2d385dd2166309c054880917020ccc03540f783623f2206cc72f04ad0276633857f01b2153a01fc03f2162103a01fd10b02e20bc404e82550b4e071407382650bee0a5c13e803f11ea0ae454180f7086e062c5898bc7054a25ca01fc43b086624f401f894084fb07141384265838a05c4885826504e30e4c779426584ca10ec477426591ea10dc523425d977e1aba12dc24f1de5095e178824f1a2d095668b85c91fb1015e1bd805704a506662238198838b447c8e1841482e3119c0b84017838a005c50941c5836a07120b8d10b1de60e442df8003049e15a453e808702e20e64163859b0b2a0f241e78bdb0b19093e1c8839283db3ec40f68dea8487125c2df8ef283ff35fc709841f1c11077639e899a838b06c44d7418388722d5a0b0c3630331042631a87450d9a2dd2076c9ed015e1ab2052c1090062241c07680a5016a17ec30785fd0c262404476804f11f212440e99031200244346ad8f24816b02d4481818302c223fc0278109014a23845bc8483171a23ea05ac0b501ae02920c1c8d1030623cc470816111fe15bc0278031120e188c0848689002a120c3f888fa83072344470828502c223fc0d9856f016a013c01889070c46042405286890d8e1dfc00a84830d9e1c0c3da88ed11f607fc18e88f91232072417a8b0f05c2150458e4161816a1304052853f01da10a401889070c46060c87288f7002a20441af85d9035e06e446881c5120615b431a86610d9a16c415088e0816b240405a81610062241c2f680ed0852013c0ee88fb091e306c32041dd920202d407681dd08ad088625c88ac83bb02943168c0d11a2238401889070bda034c47a88f911fe15bc58341618062241c2f6804f014a18cc00a848311f63a2406988f511f20bcc47f88e1160e234205ac901009e00c448387cf0ae215cc4818161002a120c47d83ff21b60f1407080b482c305843ac8765014a24042b88031120e15cc48180ad11fe18ac2ee877d216623420b0c5710062241c4808573120605840768429038312bc0274161809e00c44838489091e2dfc47d40ad8a8602b2076c0a501da15a42fe88ed11f2119c480804f0212074c8188fff086623d2076c0a508ce24042a188ff097223840da88f5009e03b4319801509063c9c47d876d180a1b343df40ed8062241c3118109014a17745bc8b3d120626cc468404d8ad2147c30f4031809e02942fc80311206013448083211746150c17a88ff0b4e2734479822111a101360188903014a1504190403181da01340188900809b02943e78c9a806300c447d84830382077447f403191f212f42788625014a17e431487cf0be6090c026803300620fb412788ff0f5e2f440b088d1052a15b412a8371072a0d6c1ae425591ee005444b424f87da00c40198629014a1f3c0ee83c1002a1204071813d2201090e0e088ff03ba00541f38bd283bb02944e688d1021235cc470404d814a0134052862903ba303446841dd91fe15ac05285f909e2021c2f985470212088c58f81dd11c206dc6b9801509aa23d426783831f7e15447cb41dd876623fc0528629021223840db86ad12861d8c2b887410d5e342c47a82f509123bcc219838311e6452c51b41c1809a0292084c8f5021214cc4804109821223fc3ab88f5021223fc05285331aa2056c48041098a7223d2052c8f90382241c482824f014a013c0ee8421120615c45f883b3032e305447d40a591fe23e448281c1120e013c48981dd147a240c2b880a50212070448389050e9223ea052c1c1120e013c1278243120a244c0ee890304aa1e4c3b288d10ade1f843be8015014a240212ac0851209093e0578904848707044839215120908ee005860883832414489823b11fe070422c9077047623fc47c87cf13fe240447a839507060bb482741c191f208ec47f88e108ba24145e781af009e070434b423b920a238411d808511c2002c265899511a108ee47c88f707c2021400584cb11a20bcc0548a07009d08d625c85f1036a14b469341dd83ba15ac11d41dd846a1de411d87650bca02bc4ea823503ba234211dc23503ba181431e823b004a236211ec0150cbd08ee0dc88fe846b1794057898a83bb17543bc856d0bca151c05786050c7a189411d81450f22426c11a82fb0cbe23dc1f38751004a24040ee88fe847723b42b680af0c4a1b6400a85e10a8e03fc6ce82358ada2bbc2ea8f2f11f508c6296828503661492110c23113f9086617180b283e706d4153820d03e61bb210ac2370049083e3b281b51ec901360ce804c83831e4c37382a701ce0dcc43941bd8bd2181c6ab879a833b034c22b40f9985603e20aac5bb02a9048e2c2812281bf0d3c06f41978bd21eea0c3c6b70ee103764528024818703740614167899a29220b2c7a7055d004e31b8b4b0026) (ReplayFast.packedGroup 6 0x31b40d782a11009036e041808910aa024404785570ae2213c000806d0632164c07f40898122023c25e88990aaa22ec2b681b91001020e000806d063203fc04480830f261de406d885510b603ac2b8803a81d7024404780f281b702244ff884e80db000406d80eb015e01b40868b89105901b60008165015e042c06d883502c601b40a281231195059641a80db000205940b18145046e21920b2c0eb109d042e0758001106a042c06d88350002051408681b51046048e43a8164821b000406d8145001603ac41a810d117503ae06d8001011203ac09180db02f6000404688a7116a2e6444e417b800217940bd41658a522152091c0db000205940a28123110a425c45a4165906a1d540b2417b98a600020b2c001106a042e0b180db150620b42f5853b0215048e000800b01b620d4086c875122643ec42a410b8c120002075c9ff1762215206dc8350f26036c075884f0002058c3bc8b9f10b608dc0058d9d0b7616e4443886481d71e4c3bc80b5109e2e7c0e3885a816b1d340468091016a20f206dc5df0f261d34046809101b6013c085803901d62192085c8050dba0004302808b011e1fa40d882330ada085442d41078fd21d3437386dd011a0244045808f035e08cc15086330ada16c442d847115e20f1442140f3897a155a06dc0db0bbe1d34046809110ca013c075c46f1b3a210a06dc6e70e321fa44028ed7104902d65c88842815b059441e4083800201c6057806f92261832036c6ad18222e7a000c85f01e620d40008283009e1fa42fe808b011e02d44028185050a06c4117923e800301b4000808d0122022c62b8311106a219441282f91e9e09dc749406d850601b4244806f0fd2000412d406f850620d43f4804f01b60a0c037800100da03ac03880830e060a145b887cc810717f404185dd011a024404586dd0e9a11bc421847308464304056884e81b70004432406f800201b4075810c80db023c03780db00da022c7408cc904ed036e000883f10ca1244027406f80da000414185dd011645d430b8083062a01bc10e8265017e04c423c84230bfa17ec0858c1d10aa036c1348107024639bc27d8e90824718fc43241079d2e3a7c721841f0c8d036e141917504ed01be03782830106185c04583cb0246215460e826880df01b406d83cb0abe000418a82830106185c8ba808b00de048c42a810700ee0a0c0918855015a000404590db220204e40bd84fb05163a420bdce5f1cd63964737831b0785041e041861717fa166c0198087020e13dc27a8e7081b701b40458283009e036c04183cb02f639742568ea70246215460e82571d561854747417b850645d409c910081b7020c30b83cb1ced01b6141810d01060a0c086861700020234045806d1606087c01981ab004e261c1f38893002a215460e80db030205ec27d83cb1c8d060670d8617011a3d0c7a381eb1e7905ee10f81ab22620234048808b011e393c7a683cd0c7e13b413e40db9ea63d0427d8f5080db0234045806d07963952036c10d0506185c036826b052501b62ce808d011601b41e58e4501b6394c256804e81b7023404586151c9501b603882830bba0234045812305be215460e8e471cae13ec7274001850617e406d800100da342c086855d163d01b6000828301b601b4086c3cb15e901b62fc85dd163e1574357817b17aa1872000c0db0bf20a0c2ee8001163e157468586af08ea1872000c0db051e07f42fc86290bba022c04788191a16289c0b9830f04b239e403682bf1c7e174c2ac8317182e04f409c80011cb6043401840db8c520a0c2ee8181210a0a5414185f9011a02440478f45163e09d406d8091011a023c7a282830bf2161c58f4295850617e40468091011e0a547a28ba3163d0a561418181051f18a413bc5dd210906062fc85dd0122022c0478e7d14a22c7c0c088190d5e11d42ad8276830317e40458091011e39f458f8a510bba187413a817308ea161c0c0428381520a0c045809117c63032141c0a90506022c0478bd718190a0e1418b8d0152022c5328d0b052a17f42fd831110aa30741db829904d22bcc147429585062e345328d0b0bba0a545ec829918aa0964132862b164d0a661418d0b171a02a4046808b1caa395c1458e4c852b2e3458082aa851f0a3c41f808b05163a7c20f8e42851f022c74a8e911c82107c448889d091e2232145c63f107e22d424588a685072e34054808d0116023c141817502f629447248a650d5e1282141cb8d094509f645d86a5119509c60a6857502de206a134ce731d5213ec74d426585560c5a12dc835104a21a443240f3809e096c42f88430f9a20fc01f809101e6115c41291150722086212dc4e510bd095e04584f709f23a7c2ae8c5a84ab06146044253886a43b424887910e8210843d8826907ca065c837837f0af9090e042800b0486132c4f885b70bca18243c8909b0f261de42b786230d963b3c129804f0906098c40389e513d6018c1f3875113d9094e12180150ade094c4948fd5048627c4129c0150ade181412987d70fc1094e31180150ade1c0474c84410fc1090e12185b70995090e2db804f11ce18343c9879d0eca1de43698253002a120c12180850c020c2c12a8cd30679095604289ed01da2c941af825507662e542a982250ae22ef212ac5e113860fe44f24243809e120c00a82430446181440589f307ce)) (q (ReplayFast.packedGroup 6 0x1fc17a804f211e284c52c87c7052e0494667418f80b2180405d817501fd062630080bb01fe05d430080bb01fe01cc53f85ff187a2d7c5b38b45070623340c440738b82170c86d864917dd016600a85f9068e0164507818f00e606e451140738bf218042ff8ac9142a276c0398a02831f17e44b086010bfe2b240cc8a150bc6063c36f86ef0efa288c032802913da149c1978a02831f17e44b0804f0e9e063c41789ec831f17e450a85c10b0e436c2748caf1435016602c818f02ea17e42ff8ac90c02295c0e985e303722cfc4d48029097a3b5c29386eb165625920c7c0590bf217fc56483470c02178c0ba81b914762a9414b8b2107c2260c56684451dad016602c85f9158501660c785f90bfe2b240d487e30b5214b40da84b9068e17040ec83e11e5a016459f857121b507662fc85ff159214b42e08f2d09622d6a0d4c8bd0c5e08d20c7c5f90c0228ea0bcc5f9102902260ec8089190a3a120bac1b900c902ee05d825e82a30bc40a88f0081ab05d445140bb99e243bc3c283050c02002c15482f10c520c646a0818f0176161c0d485830c76165c0bc8175199634246148c4904c20354935418f831e2efa02bcd8500ad085622a8b9c83ab253c2bd419d802a12a2041c833010501362a1819d007e01320e3c1c705e6177c60b84a0838f0bcc59741bb8b3a15ec3d585788357165401d415d86f205720ccc1d313b505ee24f8c4282df115c01f41658c4e1f9a0b0c5710b5904562a18028813b06e401440558dd216c4386402981a63d840698347022a00a40bd81610032247c53e881508aa027402a82e920bd015615c80af1592280c4ce8a4d09f213cc27a81b100a904560b0801901a63d8440a845505d2417c0578533159101660e980558be60a5c67e86eb0dca1a8c378841c8053447c87285c10c52177c27790e50b9a3a8200cc01901a6354200cc1650616034c40a82d300aa006402c80ad005600a467381e30b1e0c8c4094059970e015405640198b9e066400c859b0c020b4c00c85df0ba2034c40a86290616033c78482bf0b2a44ba02ac60105a6034c18586290bbe02dc1868c43093e05bc0ba817917520b840ea81ab022a016402a81488357173c1bb84ec8333464488f84ec803318040bd833100320c341e38c4280330064056c30b018100660bd80190052339c85c80ad09d50606149859c82f7328c0b0851c82cb034c22a40ad8b9e163c05641618df227fa069c0d306e6058450885cd07ce21e42ca8b110af505862e185f902bb0dcc508405980b204563148eda80cb0454032414580de1e4c00585d50cbe1e3c3138ab280df002c037411b82362a42091c97306c6254c2698fc903320292086c10d12e5046e60989e0821b2a241088a8315161c044ef400180021dca075c47f014902f605e81e2815b0c8c0f4407390fa1cd444a4037806e03ac4e68323179500de07589cd14fe134c05680730a5604344f9895d037e2cd4139876d050a1b147d48203195a00dc788410d939a2cd40398a7f0236134c0df80ad01d60e54086852b024610ec03d817715b9048e485892b050a0e0c7d1410d94fe02b44e6810d166a01cc08d839509a606fc0758cad028a048c7e04145939a134c08681bf166a32b453f80ad00e6046c1ca80eb0c2a3eb4091c383050a2b7208dc10d139a046c46b8615139a2cd426981bf14fe01ec1c88da6823727344938b3509a606fc53f88d700f605846d781c5134504360758a6d139a2cd453f80730a5602b426981bf1f520e547e28383050a26aa039c0ad1432043407589cd14fe134c57289bb036e06fc0bb828500e63ea47ce8615195a00dc0dd410d8a7229fa056c0ad094643fa056c0ad02170adc87f40ad94fe14e44e68b35017e03ac2fc810b061a2c64086876d0d9a02b44f2410b94fe14e44e68b3509a606fc62380eb0d5e0e542ca8f5b1f523f147db831b15ca0e0c56e40eb939a29fc269803f037e2cd40758539021602dc623830917960cec30a82e3072240c48048fa882172c24085410d8d5a2dac3be89bc8217219c686825c81d718f432880eb16c9041e623830918fd03ce0b98175103103ae17187091565037668680c081b700fc63a40c5887611345a140b580f614e41d8820f0e4502b667e8a308123074c299811b036a1b22047c0e905450236113822d1f2d022e63385e102b902260ec851304523e72041cdc71c1a13ec70e406580ca0ac45d6406d8a5a3132023c04717d9000600080830f2601b411d85e9107d01b604187930e061bcc000806d011221944128805052e2ec4582909f10a90226041879302f5020e40280890dba020c045808f011a1fa43e0884f0986041c5f9408d8112020c04681af0122213c1b98064812302240da808d80020fcc3a686e70eca020c0468091054e0a8467e80e70b5e16c42d28825015a002c42784dd214e0d7c31980c508e2210a044c08901b6037405a81af100a020c1e286e70eca0004150884f010a16bc598800b1789037605a80830002024404583c5109e021405488090016216206dc1b90113036c04487e9035e1b74036808b011e432206dc84f0dba01b404590c10fd102260448083123602d2044c08309860372041c083000202bc42d8089173d020e42d8001015e020c044c77b0f2a01ba041c00100da0c6407f80830112215406d85a10b5e08ec3c986e7109e) (q (ReplayFast.packedGroup 6 0x1a451f809b13e60b940488b6515c901b6036816f013501b604d804d1de617240368bd301521d6a036c1bf05e2026c1c8910119e2067455984a1166a27045f3839680d3026c034806c82bb07147048087217a20e208ac3911bd501b6536803793ca01b4052804f030a00dc91f87030d8e031629c803c806f2a6c06280370c7a12844bc8491013630341c88396818b031404d803d022a2d7c4bc83910a7230340598615020503164bc80a50136303401e80c5049d04a6226803c806f045404d8ab3006e2aaa08ac04d013501b6036809b95620454559807301a62aac08a8ab1156601cc4ca80d3013604a408a8a7f156214bc5598073132a132c4bc415b8616180419e4129822a2acc5588073132a29fc094853504c626ec2658a18825304545598ab100e6034c55541158c7a056c5588085156204a408a415b804a2aaa08ac979022a06e4555411592f20454558806f0f261de43b2800b02a717940a94115822a25e455881298c7a00941218aaa822b007c44490b281fb007c61240fb86c600f204dc95d0486285a036c04d1555015e0d98b48803f0e44830801f039e2eea00fc057003e073c9248d14803f015c01e83a9039e34dc2ca801f039e17842ef85630b6a16ec1de806d0b11015e04d803d039e015a04dc5dd0bc2148c2f085df0ac600f41d181cb003e16ec69b83c90b1216542da806d83aa06ac3ed401f8bbe16d42ee85e10b76057401e8171039e007c02b835f07920f3c23d88151a4234b45f283d907460d145ce85950af203ec0948381048601bc32787930cfe1d9436a8b250775015e5cb83a70742343a00fc01f039e00f40ae924900ae41840c9815a80af026c036401f839e00f40ae801f0bbe18e42f08cdf07420eac08a8cd919c60d2c3998c7300ae03f20b8c5dd0bc2073c40a8d3482bb17742f0906108b22eea0adc1f11951045600f8ba5074e335207ec03d0bc21ce4415401f82e2007c01e85df0bba09440578aac803f177c11181bf003d026e1d583a71a3101b668a83a91a6d007e04d8223007a177c2ee859b01fa007c2cc80af1ada00149248f6900d9007e11181150b36177c2f08ccb191a007c1158073014200543c740fd8b3600f42ef85dd072a04446928be922460f3c07e8bc2822b177c2ee81148137088c2ef85dd013604562cd81150b3235b40888170822b09ac86783bd072a00cc7cc821a8137026c01e81151156056c0ae83a3223e2e841148b9a82e317742f0859b0429045604d803d022a22ac0ad839b02bb0574114888082bb166c646415b990208a4661411598fa08a465f40fb8bbe177407d406d97360ea463e401f8bbe177400f40698bba0e4410c90ae807b277c01e806d00d2056c0ae8ad505c60454314862d041628e208ac06d02ba056c56a9115022905760ad803d00d2057475a8a6682bb1504034415b80d205740368a8500d201340ad80691506150423380d711ea10a40b8818d0ad62a1a0c6c04f14fa176c4e78a8a82e3013c0c281150c6605c46bc870516e248fc140859d071e25ca0b8c04f090604541f38a7e82b701a40d78ec502e1011e2478046822b04546ac8068807b01a408a803d02b62a0a01ec069007a277c0da803f031a177422b8d9d222a067423b84a123220e5a0b8c1b5150500f6034803d022b2a14036c11500d20134541852d00da277c5bc8a86822b01a43158c0d022a2a0c0cc895700da0ae40b8419da22a0e44143419980d2013403682b9150614b41108972822b0134034406d80da04540c6819914fe120c58b41998c5a3034034418d80d205760268210822b057410880190229057608a806d133e2814154818c822b01b4034815d022a293a0aec06d0c6601a40ae8115822a08420aec069140a08d40cc406d93be05743198069009a2a0c4b9806d0ec6426c34980690c66177460689b30c5a2a1c53f846319d505760ae89df031b01a40268a830efa1db436681b304460a9c0df8a2b033a299c171818c833b14b40bb87d1023223d20aec06902ba06660268a8282bb18cc11a89de821b1e9c836815c80d306740868a8303322a240348a8300b200920cec10d03722a0a086c0691512175415c823900de1e54086865b0ad62c4c2698211164602bc06c8a7c821b2a24034823909a604345448069047201bc3c980af14fa17a4462907313d901a60ce8a83151201a404240d9886a06f2034ca89033a06a410881c10ac601a408689b305da07d2034ca8900de002c31590f121620bc431d8069015206b4148814b0c3207d419580d880d3267c4c98999110e01a44cb41c18c56407c08641ad851a13620d4c243150506760ba802483330064012418f872236ca0c4c085033901ce05d8073010a01640ba8cd3008a161c0dd852717462c6413a812f127218243cd86c30af2122400a81ad038101ce3b08073008a2e8c18685870af2246c25140f59486197a039c7610baa00540378793003201cc32f80f512fa05e62b58980824b162c01d40f5848601fe2b68ac080e723941218a4280b302ec07f40458c02178c0bc8059017603fc042807f151e182c3c987910f361b9c3a687410d8604940c78a551652347c67e804500e62cb467f8c0701ea11b2092c059017601fc300808501fe05d4505407f8c02016404280bb01fe05e400a85e30b8206241f1818f0c161e4c3a6858709d20ecc238846b0912) (ReplayFast.packedGroup 6 0x9c45e98a11179204c41af81cb164a14ac0ac41618bde191438a87b70f7a00dc36983e7063a21ac6bc415f810a03d2000c0011585056e0008d8082b300045644005800200120a9c00109b5052e0008c6a828b0004461412580023c8208dc0011c29040600088b281ff000455240f5800229da06cc00113dd032600087fc8177000456840af80022d72056c00116f902ae00089828123000451d407d80022a5a039c00110c101be000896e80c71fc401b405980022b32018c00100322742005c3e7006d0006000801f0061000605d805900c62afc000800b0176018c5d88793020227a2000c0bb0002018c51a400b8176018c4be4001812218140128063012200c407e80ab00de1e7436987910e821e64368800b00b227a44be8ac514e22afc4268073023635140d8923f13fa0a1485481d102b2080c0648a9f085e02b4000849900f902b600580d8815702ac078860506ea21ca055c03101fa181404880250016181402c8545007a06fc17690b91f6637b403d801081230164018860502c605d430080698a8a161c66981ba80b3024402c8068812300c42648857024a013c0188f990b0a30ec01b83b3001601640318197007a2d5c225874880b302ac018c0590c86013c034803d0062016403180af015a06bc0488015090600dc54f862d07ce2b0456287b90316067c55f409180c601a4037879b0d861e4c373809113d20a9c07387ed02fe2fec54f40ad80d201bc3ce86d30062018c054880902960a045388b7111fd02460318ac48063018c2ea8031002a024407f806f0f26053c07a4091806200540318059012202b40a78144815b018c02c8a45015e053c0c4403180c600c403185d500de1e5402780ad0fe200dc0a78164815b01bc03180ad029f2b042b6897c815b1e4c0318059148a02bc2ea865f00e7018c4be815313d101660278073132a016203fc1cd02f6030202cc063029e056c03f814f00b2018c4e380630fe600f4056810b135e00ec0b089c482b701cc02c830b00de1e4c3ca80630baa059407a803710a2056a0a9c063051229c20a7c0d300e502ee05d80730c8503b66018036810b004c80f406381da41cc0dc80631546021403789510f25018e01e80ed00c618942b58c4080c703b4042806f0f26057c042806f0f261cdc01e889500c606e4076800b01ce2a540da8c0306be41aa031c063010a002c037879301da06e40a982f30152070c525814f1dca00bc1af84b5035e41aa0e1c0e702bd054e042806f0f261cdc01e803703f606e43bc87650016018c0398a9502a62a62004c87f001106e631581a700c505e604383bd1f3103b6031801f010a002c03787930eca27b4592835f01da06bc3bc856b00c612ec10241718b92079a0abc47b006d041e2ba803680c7018c0dc817902ae05c40318349020e175411e41b9820e021400586c700c61d9480b89ec82e3090c0ab826300c60214037879121361e5408385d502f206e40b8803683730f9c1a487790baa197c4c28981056625fa0abc063010a002c083876500e6055c6748093005a3b94121835f164a1fe20abc085061601cc031806f0f2a134c2ea824302ae26042b58165006e056e1f3840080c7090c04280630372056c4c241b999a6200a031c2430a8e0214005803d009e1fac091897500c600dc1298976820f1e4c037808481bb037418586150bf2013440c8579061a0b142cc87fb19b6030206ec6151eba041c40c8a2706120372083c6151eba30e4026883717961fec0df83db020e128a009c0130491054631584b516960532009d191016606e40a8800f0796004c178800f0c5a18ac0e18bb915ce053a009c2f106660914009814c82a318b419580a902a102d6178818c80e300f429c835f041e1e4c03886cf036a029405a807b087610a422682031266447c143803f14d60a1460689ac83eb411c82284691e9107c601b862d034d007e00f89b2813f007c04f4127803e049a099c01f026507ae00f8c4a83cf007c54640cf803e033a0edc01f1751076600f8b5283ab007c22741d3803e0d620e7c01f13b9072e00f89e28383007c16d41bd803e0b320d6c01f0a2106a600f838a834f007c85941a1803e0b7a0cfc01f0eed067600f81a68333007c0d04193803e18ea0c6c01f1385060e16086b482e3059402741058e5204141f5841282df05ac0a4416380d218140b180730049058e03480bb8c0a026e069802480d30214018c06900622b7c0348031148200f4574844b121a18140f34031803e01a407f803d006226cc52c89d908720e7c3c986e712da248a018c09b006201a4302891705d6117405d8775153d02ee3c08548813700f404d8a35017628944e58183036230ca05dca35013625f44f482f9052e28da04dc09b00d210fc07f409b80e601a401e8b3301362894034803d1666026c4708069007a2ccc04d89d9007a2ccc05d888f030a013a05dc069007a2ccc4fa809b80e6026c3c886f10f261b9c05d816f02c629540cf8a6882df026c3ce86d30f221bc43c986e711e226944868cfd141207ac7f7416380e6026c3c986e7176628d205dc07314c625240ed8b3a80d3007c0b18069012200dc48b80bb01361e542ea804f02ca1d244e5856d05e22ffc5c1409b97ba22fa048c62d00db007c8574069803e18141748391016642ca01bc09b009a01b401b8ae3006e01b4485803d00f6)))) (q (q (ReplayFast.packedGroup 6 0x40fc05a80a7207a42f481d40858a820002039c07b1bc901be2c880b901e50186247892c80b33f0c7e380b5072236c201dc467000100a60268000804b02540664001805200ec000400595ae33b2000c0d900020034014806f000200940308179000a003422e82fd01590096000843f005100060128029001a016408680010ad612ec00285d7005203fc0558125009e056c0458073001628441af87c909be1d0c8a5407382ca1b841f24025801a02ea002c02505e600a4002839105da02cc889406380a2407a012c001001a052c06c8005015615bc0db80f50176009401480ff011a0564039804f02b63ccc048848300a2002c0cf845d1439009635c809f01a9001607e8029010a0094189800500020424031804e8213031461b40638052120c03140fd81fa0162037c00b00de162401cc06f00f90096012803880fb002c0ab4039805202140df8005014a1514088807b031d00a6006802900fa013c01c80ba820303a40524039807203fa014c025000215bc0558025000215ac01440ad815a019c83e40f3a0a23d2c234904c81c72a8424a830281bb40ec05c903c81a71b4c5b840cd813201e2058cf551b56044c77f4047901a011a00dc4b900360882010c52701a603342fd802106ea03cc0588b650ad2102c92481670306038c06e812d0fc902c692480d306ea033401080b1122a0f3c06e845b025a05bc5a040b181a603cc29380cd0bf6447c28d852104f603e40f04019904e02c400c40f9806606740d1819b1362166480640f381a6149c77140eb8792162206ecec1018103562eb810881a70dcc0628000819b03341b98110819b028c062804d157d0326005840e815f04d408340ad823602b424580ae807b0ec401e40b9873a00f205ac3a1007901d603a803c81630e8c01e40a7874e00f203dc07b0079028e299803c813f0e6c01e409d875200f204dc4470079025e1cc803c812710ec01e408d870600f2045c433007901fe2308b8a806f11f401b4079890200da037c3c5006d01a61e0803680a318b401b404585e60542018c031118100ee026809a8073121c04b403184f2027a014c01f00b100960068024803718cc48740198116006473d82251d0d00660468c22801b00ec0068019009a16540d58d0b016e1cac2b14019801a006c014876100321512015cf6f0c2a3dea006c03b00720134018830b001a455c02281be801b00ec01c800d0616006c5b68051072200ec3008039093615a475a800d00560c2c00d862903d2033c16282c9034a049c0ed8405080e00f407c874b014a043c3ee8533063629ca02ec0f90079014662380c0808b00ec01c8601001a0134015862905e6265465b81eb049500e601580370c4e006c0ac809d00021d8406c804f0156120c110852b0079003601d800d009a00640e38c4300e60732006c03b061600e40068eb50525003601c800d002a00c400d815900b20004002852d186d00e601d8601007201cc5d381cd03ba03546214039807601145d380f300720ed44514045807600e41da8830801b00c44ca800c806300ec6698194801b00ec02280310002006c0ac802b006e189c0028079090614b40064045805600ec300801b1d6a15a424d86ff09460372015c03b005633a4022402b807600ac00c81c71886409c0e6402b805601441798d2e805701440df802b00ba2e1c0f4405d8b3202c2028c03b008b0c2c03f402b80761804185801b0c52033c28e802b008a142462140458076180401581bb07de0fb4185864d008900ee0288029805200ec2ca876880a300a42fc849b016a0b9201dc029009a00ec01485f900a216540348bbe80a300a45e5805d031a1d84028804d1a16114c0df806f03f206fc05181fd07a2447c04940a38292470c0df809385ca2682037c13f0796029c10b405d8bf2033402e40699a363532032c1990315014613380290bf207641f38b1f0f42084c61380a30b2a3532022c0450aee030424f83f08053006c0148ead118240c42bd804501a60d42014c629034e006c0ac802900ca161c0df800500a217042748c1d022215147e28f9109f63f3a028c065003601a2014c0d90036016401480d30222024c0004029808a006c0ac802900de014405a82e68053006c0ac84bd0ada024400d81590bea3b5c11a86eb0dca000435186f1005243f429382f51a6213fa049cf2d0121022e7cb8e65044e3e8a00dc629034e006a01dcce90ac5006e328801b04de05140c6401b8b1616742a0853d0002042c3288baf025e016425d86250a4e006c06081010ac6336c6748209006e03242418b3c8037162c2ce8541021619445d7803b060e0c2c173801b2322022412680aa8037162c2ce85410616194418382e704f202e40858baf0a7a00ec2ff86290dee04c41268155115e006c04580ea80771944085858b0126326c8918153007603041e5830704f209d47cc82e7131e01620a9c651031a09bc1238145864e0a4a075d25301d504c60989153034d04c60b681310ec22f648624131810a0bbc22f881507220e4c0c9410d815204341798d2f010a0164000856b161a057c09881450176013c07f816101b104c601e80a905e6016405d804f01fe10cc0b187590f6a2c3c0a9860302ea00dc31683e720e209c40cf81cf17a628440988c61080505d612a80a482c700f405482f30ad618943b2865f090600dc31683e720e2) (q (ReplayFast.packedGroup 6 0x1cc0148391002206fc6d7804912123f02024c03f09e215c427d808d01723e347dd8cc700920f3c7d38aff11a901ce0378039007e00a41c881bf00f636bc7e481b1036627a2037c01f0009006e0bb87d10232006a002c039007e15cc278806f014a2a8c03d8093000901c66d084fb1b5901be29380a5005227b45608a95097203ec074820c8073001c2b88071072213c403b80a302de00e40418e1900be18fc6fd403980e2028c2b884f100ee01ec01c85710b3a00a40df8011030209b40374039800e18f40b7857109e201dc098814309a21474437845700c200e2038c0290ae613c42b889ed01460e44081807300f6251c0da8395126202340388fc480e715cc278839101460e54706808d154501c601481bf0196064a037cf9109f63f12036c08d01b10006061800080cb06f400040638592000202fc2c50001010e1608000808304e4000403f988a000201bc2bf000100ce8e184090792056409a80790df60352018c08501ae008c01890cf1156050434740318002008c01d8125016e06241c8816d005e08740038029037e1ecc02f8821030205a40af8183170a03940d48c97020602ac163402f834e02a41a68103058e22ac055402388ae00ea00cc0190045007605780c8800f039c0004005811a0572000c00d0001000e08088b0800302c402181310062115c1c880b3000a000c2028001016e02fc067836d06ea00d45e482dc8003000402180030062115c2028131072202cc2698065003a1c6c092800708fd007603888e0800f00c4092871b0dfa2282001c03108ae00bc0828043072200c41ca802f0caa1bf422b810702be00ac00e80b30002134c09880bf019e001c032803f00da069c001402f80860e44059802f15f64434095402f872202cc00e803108ae00bc076808b006d00be00e8005008605e42cd859500620e541c880b308ae0004098802f019e408402080e2805f010c059813103820a7c2698031017e062403f802b222601bc03283cb00da00bc5c98b6105ad00be2698003119d0076002804300620e541c884570b9a0fa4005817100ce078c0eb80630d4d001602181790b2a00c41ca83910166115c098801d005e00cc14e894d033a331c202800b14c2019c00282070085018e37e8005847e01ba000c029157e00044978949127a0234248800500c60e5482840638062115c021813100ce2bec1ca800b0176033c0328de522a2001a002ccf9221a0012000c00116ae042402781850062115c03d80730112063c03140738102021a000c03108ae2afc00080d9024e01ec0468491022a019c1ca80bb1bc900060188457008604c4000806715f6014400580cf221a2dba000c03108ae2afc0218131085202240398b4f01e6028c03d818500a2002c08380bb000201940b48da703121c2c00b4073811a063c03e80bb183a01ca044c39100f637aa043c3911b29010e058804280a706143e985bd00a61cfc0fb80d280870e4405981a7001a04b401481bf072202cc018808903920794818801d005e00cc09b80bd010e037c021806d02c605840b2823102b5022601481bf072226842cd885c808703746f04031828a166c0184041800e010c02084fb203500c61c8819500760e540c8810d0b8605541e4858902ae00c40c78deb016a4142018c03b032a0e540c8810d0b8602cc1e781310052063406c80b302aa26846638031030e0224048896905f226d20cac03b032a166c0a24195821a04c41c88f090d6e374a0c8c1911bca029c8214191812e02d46f14059805206fc0068061002201620c7c48b009d06360d381be83170044001c003089106060018180800323ac00041898006237a06bc0d7000105ee001878282f321b4000412b825600020bac003057505be3ea800082cb000c2e54163800622da0b0c0031191057e001827e82b7000c1e14159800607e20aad0c30001054e00186fe82a32804000414b800627e20a2c61f0001050e2b480008273184400041378c1e0002098c5fd000104be0018a68825b000c188412780062ba2092c0030321048600189f68237000c4fa4113800627ea088c0030525043624b80008217000c4aa410980062bb207fc00314e103f6001897081eb000c53940bd833a02f2079cb57091e2d3a073c00305c901360008051009a30344d340db80060004062804d13e903660018a6a81ab050c0c940cd80a2022e09e8192807b026c07d803c80bb04e40c9402b800210a402e85270c2a00ac47580b91ed9018e000808b019203b488f8063005202840df80d50c2a03346d340d580c6022c01481bf014203b488f8ac5018a36cc066c07b0149022e0008051181a03c405280e7019a0004027808b217201ec0c2804d000600044fd8991036206fc5768daf1b4e031430a8db2819b022c03d81210cde1c1c4c2923f000629e2045c0cd126a022c4a240cd812604a45aa40bba23e470c076409f81b6000204ac0fb03e501b67d68fab0172369a035c5ed0bde2a8201fc06700c207b2001c001007e000c0364013818a3c32001c09500a20e44081800305fe027c16383cf079204dc03540038002171c75a85bf09364924872837d0006004c1c881bf091a0ecc4df92190c9502c65b28000815b2cdc058809d013e36b2055c09f05fd01be03781f4812b18541c880b280a703a4047805280c30184831894480c3125403040919bc2) (ReplayFast.packedGroup 5 0x72008c0010022278200ec01f13d9002e042800a803300040114017802e00a408d40178002036c09780fb002e042c2b7817509c21dac35888e100f600f200bc00d0052007c000811b13da031409780fb164a1dac3598113003200ec090814b002d0066000812f085219640f840178002046c062812f01f62c943b18691097617b403684fc802312140f8400b8722040c0d34009818a0252003c0550b5216ac6804001801a013c0058017007e0044003839100120f241de802b00320f2c0a4840701de03c41de83c90132019c09888830796228c0a681bf031618dc00081d303aa009a000c0670002010c056806103de3f3200cc391077a0f24015803f0032104c077813d00fe05cc0148151032622bc017818b050d006637e8391077a0f24015803f003242d40df818b015a0292004c007002e0e440058067007e004415483f300121bf400e80250042043c0308e191e723e147758075009603440634025882617240c9813f07a10076205801c8013005c1c8800b00ce1bec0c9802d000e004400580170722019c37d819305e600cc01481bf007e054c2ce80e1004a05241e78413001217340b385150ace185c3fd40338022002c00b839100ce1bec0c982f3004a00fc0198149079e00ac08284130b9a43940df818b015a01847e68db1013a3ef2019c00b002e0e4403386fb032600b6205814707a1009600380170722002c033803f002204c41ca9249219e00b41ab868f003a1bec0d6806503be00dc0be80c0803b04ec1e84019807e220a005c0070176002c0128051002e00fc0988019221a2bec07585890caa03b403480ef01e2407c5e48035030203e41704019803201f41e480ec8033033408340178022071400b83930032002c064840d01d6022c083401980ce029403d8d9b1c2606140c780d8802f04a405240118022020400e8031072a05ec1c8812500521f640b589bf203e01640df812900f607fc00b8dae802300fc0088031072a05ec1c88189005200bc08881bf014207a41438cc7034200644c24011807e10a40188081072206240bf806b006612441cb8011071215c480f8180806700c40358429010205fc550800507120046028805d020d00160028039008200fc04f40058072149c2788571000a01bc0248029072206fc484803311c2004402d80711b5a0724046809704021b3c107892e80b706fc05380b51f72166c1208cc707921592019c4f1000a01bc0248909005206fc049801700be047408f80a7016a3aec7dc8f570066016a02fc03900de001402480290126005c2788909037e0e4401f807100be018c6d481170c7e05646d8404980de001401c803f09e2))) (q (ReplayFast.packedGroup 4 0x2408080fb0035002609180058026029403d800b018a00440bb81b500060214018801705e60e4400c8db28007000c002800e80070034002801501f600244a580c50006236c000893f008e07c2001c0030021002600a80fb002203a400481f1000a00444bf801b818a22c2004c01101d200542428008802b001455f40018002005200cc0010265005e000897480270004548400f80022a4a005c00101fe004409780fb018a002c00180fc801703fc062800b01ea0016007801700020044009800f001a00a40528015000a2a445bb844300a62d5a002c001044617b40028019151e061409483890099006604d8001002a023c3ac804f04aa07c2009c0290022004c05280e90032003c00d870312fa0a145b8804e8037004437380f7054d0066014800f01fd005e01480fe8027000400780291521003e0008013002e0014008852d036a00640d3801f152a1e1c4a182f50766003a00cc013002e004431180010a5a04bc4ba801b0149005e009800d00022a62009c0110202004429684b901f60832008c0010026004401480231441004e0278001002200a4505800d144a284c002842511c1004600080c50032005c470807b0022004c4ac8a0d003a1df2009c01111c201ec00b80fb12a60314009801d8ece015a008c001018a00444f080fb11ba) (q (ReplayFast.packedGroup 1 0x294074814f000d002e001803105e6069c054801900890026008800501f6000c01d8429001207c432c873b0d361cfc36680c5036a3632004c0050022) (ReplayFast.packedGroup 0 0x290022000c002803b01ae10a4004800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35420 : (runProg 6 (evenMask 217) (s35420,get4 s35420 0) p35420).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 43] [57] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h29 h30 h64 h76 h78 h84 h90 h93 h102 h104 h107 h120 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s35420 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4251,Z7630,(R u1 Z4 1)⟩,⟨(R (R u20 Z994 20) u28 28),(R (R Z5358 u90 90) u100 100),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨Z2161,Z6138,Z2161,Z2161⟩,⟨(R u121 Z3057 121),Z6860,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),(R Z4508 u100 100),Z7830,(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1182,(R (R (R (R Z5525 u29 29) u93 93) u100 100) u112 112),Z1182,Z1182⟩,⟨(R Z2346 u110 110),Z6374,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3373,Z6979,Z3373,Z3373⟩⟩,⟨⟨Z531,(R (R (R Z4821 u29 29) u76 76) u93 93),Z531,Z531⟩,⟨(R Z1579 u29 29),(R (R Z5672 u100 100) u107 107),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2637,Z6572,Z2637,Z2637⟩,⟨Z3613,Z7211,Z3613,Z3613⟩⟩,⟨⟨Z775,(R (R Z5231 u29 29) u93 93),Z775,Z775⟩,⟨Z1770,Z5858,Z1770,Z1770⟩,⟨(R Z2850 u56 56),Z6761,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3821,Z7484,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4306 u90 90),(R Z7694 u28 28),(R u65 Z24 65)⟩,⟨(R Z1075 u93 93),(R Z5403 u90 90),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2209,Z6208,Z2209,Z2209⟩,⟨Z3124,Z6885,Z3124,Z3124⟩⟩,⟨⟨(R Z270 u38 38),Z4632,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R Z5554 u29 29) u93 93) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u112 112),Z6420,(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112)⟩,⟨Z3424,Z7025,Z3424,Z3424⟩⟩,⟨⟨(R Z572 u28 28),(R (R Z4861 u76 76) u112 112),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5701 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2663,Z6638,Z2663,Z2663⟩,⟨Z3651,(R Z7253 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z847 65),(R Z5268 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1827,Z5982,Z1827,Z1827⟩,⟨(R u57 Z2939 57),Z6793,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3868,Z7514,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4390 u29 29) u93 93),(R Z7739 u28 28),(R u1 Z41 1)⟩,⟨Z1110,Z5437,Z1110,Z1110⟩,⟨Z2254,Z6268,Z2254,Z2254⟩,⟨(R Z3232 u64 64),Z6908,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4702,(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨Z1369,(R (R Z5573 u29 29) u93 93),Z1369,Z1369⟩,⟨(R u121 Z2535 121),Z6464,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3471,Z7096,Z3471,Z3471⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4885 u76 76) u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u1 Z1663 1),Z5788,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 Z2697 120),Z6712,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3716,Z7329,Z3716,Z3716⟩⟩,⟨⟨(R Z913 u84 84),(R Z5292 u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u102 Z1902 102),Z6020,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2955 121),Z6812,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z3939 u107 107),Z7548,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4416 u29 29) u93 93),(R Z7765 u28 28),Z88⟩,⟨(R u7 Z1143 7),Z5494,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2295,Z6328,Z2295,Z2295⟩,⟨Z3323,Z6948,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R (R Z4785 u29 29) u76 76) u90 90) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1393,(R Z5623 u107 107),Z1393,Z1393⟩,⟨Z2586,Z6524,Z2586,Z2586⟩,⟨Z3534,Z7154,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z720 7),(R Z5206 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1714,(R Z5818 u112 112),Z1714,Z1714⟩,⟨(R Z2766 u118 118),Z6742,(R Z2766 u118 118),(R Z2766 u118 118)⟩,⟨Z3764,Z7416,Z3764,Z3764⟩⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5330 u29 29) u90 90) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u57 Z2086 57),Z6076,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6839 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R Z4030 u76 76),(R Z7591 u28 28),(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4262 u90 90),Z7639,(R u1 Z11 1)⟩,⟨Z1030,(R (R Z5375 u90 90) u112 112),Z1030,Z1030⟩,⟨Z2171,Z6172,Z2171,Z2171⟩,⟨(R (R Z3093 u28 28) u64 64),Z6865,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z194,Z4570,Z7851,Z194⟩,⟨(R u20 Z1199 20),(R (R (R Z5530 u29 29) u93 93) u100 100),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2401,Z6386,Z2401,Z2401⟩,⟨Z3380,Z6988,Z3380,Z3380⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4829 u76 76) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1589,(R (R Z5679 u100 100) u107 107),Z1589,Z1589⟩,⟨Z2643,Z6594,Z2643,Z2643⟩,⟨Z3619,Z7219,Z3619,Z3619⟩⟩,⟨⟨(R Z780 u14 14),(R Z5238 u107 107),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1788,Z5930,Z1788,Z1788⟩,⟨(R u120 Z2855 120),Z6772,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3830,(R Z7491 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4322 u100 100),Z7708,(R u65 Z28 65)⟩,⟨Z1082,(R (R Z5418 u29 29) u93 93),Z1082,Z1082⟩,⟨Z2242,Z6226,Z2242,Z2242⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6889,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),(R Z4650 u112 112),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1341,(R (R (R Z5559 u29 29) u93 93) u112 112),Z1341,Z1341⟩,⟨(R (R Z2453 u103 103) u107 107),Z6434,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,⟨Z3430,Z7035,Z3430,Z3430⟩⟩,⟨⟨(R (R Z623 u14 14) u29 29),(R Z4867 u76 76),(R (R Z623 u14 14) u29 29),(R (R Z623 u14 14) u29 29)⟩,⟨Z1637,(R Z5755 u107 107),Z1637,Z1637⟩,⟨Z2668,Z6650,Z2668,Z2668⟩,⟨Z3661,Z7265,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z854 65),Z5275,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,(R Z5990 u28 28),Z1834,Z1834⟩,⟨(R u57 Z2943 57),Z6797,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3876,Z7520,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4395 u29 29) u93 93) u112 112),(R Z7746 u28 28),(R u1 Z45 1)⟩,⟨Z1119,(R Z5448 u100 100),Z1119,Z1119⟩,⟨Z2258,Z6286,Z2258,Z2258⟩,⟨Z3254,Z6920,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z339 7),Z4716,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1375,(R (R Z5579 u29 29) u93 93),Z1375,Z1375⟩,⟨(R u121 Z2544 121),Z6484,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3501,Z7101,Z3501,Z3501⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4893 u76 76),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u1 Z1675 1),(R Z5792 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2722,Z6719,Z2722,Z2722⟩,⟨Z3725,(R Z7354 u28 28),Z3725,Z3725⟩⟩,⟨⟨Z917,Z5301,Z917,Z917⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6030,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u121 Z2959 121),Z6817,(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z3990 u76 76),Z7562,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4422 u100 100),Z7780,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),(R (R Z5511 u29 29) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2310,Z6348,Z2310,Z2310⟩,⟨Z3328,Z6957,Z3328,Z3328⟩⟩,⟨⟨Z456,(R (R Z4793 u76 76) u90 90),Z456,Z456⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5632 u112 112),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R Z2607 u118 118),(R Z6536 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3566,Z7169,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z733 71),(R Z5213 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1735 u38 38),Z5827,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2771,Z6747,Z2771,Z2771⟩,⟨Z3780,Z7437,Z3780,Z3780⟩⟩,⟨⟨Z969,(R (R (R Z5334 u29 29) u90 90) u93 93),Z969,Z969⟩,⟨(R u121 Z2117 121),Z6094,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3021 57),(R Z6844 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R (R Z4199 u29 29) u93 93),(R Z7596 u28 28),(R (R Z4199 u29 29) u93 93),(R (R Z4199 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4274 u90 90),(R Z7650 u28 28),(R u1 Z16 1)⟩,⟨(R Z1049 u29 29),(R (R (R Z5383 u90 90) u107 107) u112 112),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2186,Z6188,Z2186,Z2186⟩,⟨Z3106,Z6870,Z3106,Z3106⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4595 u107 107) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u120 Z1223 120),(R (R Z5545 u29 29) u93 93),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2407,Z6398,Z2407,Z2407⟩,⟨Z3386,Z7002,Z3386,Z3386⟩⟩,⟨⟨Z550,(R (R Z4839 u76 76) u100 100),Z550,Z550⟩,⟨(R Z1601 u93 93),(R (R Z5687 u100 100) u112 112),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2649,Z6604,Z2649,Z2649⟩,⟨Z3635,Z7225,Z3635,Z3635⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u112 112),Z5246,(R (R (R Z809 u72 72) u76 76) u112 112),(R (R (R Z809 u72 72) u76 76) u112 112)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5960,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2866,Z6780,Z2866,Z2866⟩,⟨Z3858,Z7499,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4352,Z7716,(R u65 Z32 65)⟩,⟨(R Z1098 u30 30),(R (R Z5423 u29 29) u93 93),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2246,Z6240,Z2246,Z2246⟩,⟨(R u62 Z3182 62),Z6893,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4666 u112 112),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1358,(R (R Z5564 u29 29) u93 93),Z1358,Z1358⟩,⟨(R Z2477 u64 64),Z6444,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3441,Z7049,Z3441,Z3441⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4872 u76 76) u107 107),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1644,Z5767,Z1644,Z1644⟩,⟨(R u20 Z2675 20),Z6668,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3668,Z7275,Z3668,Z3668⟩⟩,⟨⟨(R u20 Z875 20),(R Z5280 u107 107),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1844 u40 40),Z6000,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u57 Z2947 57),Z6803,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3880,(R Z7528 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4400 u29 29) u93 93),(R Z7751 u28 28),(R u65 Z65 65)⟩,⟨(R Z1127 u118 118),(R Z5464 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2262,Z6300,Z2262,Z2262⟩,⟨(R Z3259 u128 128),Z6926,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4770 u29 29) u76 76) u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1379,(R (R Z5586 u29 29) u93 93),Z1379,Z1379⟩,⟨(R u121 Z2551 121),(R Z6496 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3512,Z7116,Z3512,Z3512⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5193 u90 90),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u65 Z1695 65),(R (R Z5797 u107 107) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2735,Z6727,Z2735,Z2735⟩,⟨Z3754,Z7380,Z3754,Z3754⟩⟩,⟨⟨(R u20 Z924 20),Z5308,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6044,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R u121 Z2963 121),Z6825,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z3998 u76 76),(R Z7568 u28 28),(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4464,Z7801,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5515 u29 29) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2320,Z6356,Z2320,Z2320⟩,⟨Z3339,Z6964,Z3339,Z3339⟩⟩,⟨⟨(R u78 Z484 78),(R Z4807 u76 76),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5649,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2613,(R Z6548 u28 28),Z2613,Z2613⟩,⟨Z3572,Z7188,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5222 u29 29) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1746,Z5834,Z1746,Z1746⟩,⟨Z2825,Z6751,Z2825,Z2825⟩,⟨Z3786,(R Z7449 u28 28),Z3786,Z3786⟩⟩,⟨⟨(R u20 Z976 20),(R (R (R Z5339 u29 29) u90 90) u93 93),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R Z2131 u107 107),Z6108,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u57 Z3031 57),Z6848,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R Z4226 u112 112),Z7610,(R Z4226 u112 112),(R Z4226 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4286 u90 90) u112 112),(R Z7689 u28 28),(R u65 Z20 65)⟩,⟨(R Z1070 u93 93),(R Z5392 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2196,Z6200,Z2196,Z2196⟩,⟨(R Z3119 u128 128),Z6881,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4614 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1244 57),(R (R Z5550 u29 29) u93 93),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2418,(R Z6410 u28 28),Z2418,Z2418⟩,⟨Z3415,Z7018,Z3415,Z3415⟩⟩,⟨⟨Z557,(R (R Z4844 u76 76) u100 100),Z557,Z557⟩,⟨Z1606,(R Z5693 u100 100),Z1606,Z1606⟩,⟨Z2658,Z6622,Z2658,Z2658⟩,⟨Z3644,Z7245,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5251 u100 100) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1820,Z5972,Z1820,Z1820⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6786,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨Z3862,Z7508,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4374 u29 29) u93 93) u100 100),Z7731,(R u1 Z37 1)⟩,⟨Z1104,(R (R Z5427 u29 29) u93 93),Z1104,Z1104⟩,⟨Z2250,(R Z6254 u28 28),Z2250,Z2250⟩,⟨(R u126 Z3206 126),Z6898,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4686,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5568 u29 29) u93 93) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u57 Z2509 57),(R Z6454 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3447,Z7080,Z3447,Z3447⟩⟩,⟨⟨(R u78 Z681 78),(R Z4879 u76 76),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1656 u128 128),Z5777,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u20 Z2682 20),Z6700,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3710,Z7290,Z3710,Z3710⟩⟩,⟨⟨Z897,Z5286,Z897,Z897⟩,⟨(R Z1893 u38 38),Z6013,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u121 Z2951 121),(R Z6808 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3884,Z7539,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4406 u29 29) u93 93),(R Z7756 u28 28),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),(R Z5475 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z6312 u28 28),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3319,Z6933,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z418 65),(R Z4778 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,Z5611,Z1389,Z1389⟩,⟨Z2581,Z6506,Z2581,Z2581⟩,⟨Z3524,Z7126,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z713 7),(R Z5198 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),(R Z5810 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2757,Z6735,Z2757,Z2757⟩,⟨Z3759,Z7407,Z3759,Z3759⟩⟩,⟨⟨Z954,(R Z5321 u90 90),Z954,Z954⟩,⟨(R u7 Z1995 7),Z6060,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6832,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4018 u76 76),Z7586,(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z4488 u100 100) u112 112),Z7819,(R u20 Z160 20)⟩,⟨(R u71 Z1172 71),(R (R Z5520 u29 29) u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2339,(R Z6364 u28 28),Z2339,Z2339⟩,⟨Z3353,(R Z6972 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z514,(R (R (R (R Z4817 u29 29) u76 76) u93 93) u107 107),Z514,Z514⟩,⟨Z1560,(R Z5666 u100 100),Z1560,Z1560⟩,⟨Z2623,(R Z6560 u28 28),Z2623,Z2623⟩,⟨Z3609,Z7200,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5227 u29 29) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,(R Z5845 u112 112),Z1758,Z1758⟩,⟨Z2840,Z6756,Z2840,Z2840⟩,⟨Z3803,Z7466,Z3803,Z3803⟩⟩,⟨⟨(R u20 Z983 20),(R Z5348 u90 90),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z2154,Z6124,Z2154,Z2154⟩,⟨(R u121 Z3045 121),Z6853,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨Z4240,Z7616,Z4240,Z4240⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4252,Z7631,(R u1 Z5 1)⟩,⟨(R (R u20 Z996 20) u28 28),(R (R Z5361 u90 90) u100 100),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨Z2162,Z6148,Z2162,Z2162⟩,⟨(R u121 Z3059 121),Z6861,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R Z4510 u100 100),Z7831,(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u20 Z1187 20),(R (R (R Z5526 u29 29) u93 93) u100 100),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u62 Z2351 62),Z6376,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3375,Z6980,Z3375,Z3375⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4822 u29 29) u76 76) u93 93),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1585,(R (R (R Z5673 u100 100) u107 107) u112 112),Z1585,Z1585⟩,⟨Z2638,Z6576,Z2638,Z2638⟩,⟨Z3615,Z7213,Z3615,Z3615⟩⟩,⟨⟨Z776,(R (R Z5233 u29 29) u93 93),Z776,Z776⟩,⟨Z1773,Z5859,Z1773,Z1773⟩,⟨Z2851,Z6762,Z2851,Z2851⟩,⟨Z3823,Z7485,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4311 u90 90),(R Z7695 u28 28),(R u65 Z25 65)⟩,⟨Z1076,(R Z5406 u90 90),Z1076,Z1076⟩,⟨Z2210,Z6212,Z2210,Z2210⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6886,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R (R Z271 u14 14) u38 38),Z4636,(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R Z5555 u29 29) u93 93) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z6422,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3425,Z7031,Z3425,Z3425⟩⟩,⟨⟨Z599,(R Z4862 u76 76),Z599,Z599⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5704 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2664,Z6644,Z2664,Z2664⟩,⟨Z3653,(R Z7254 u28 28),Z3653,Z3653⟩⟩,⟨⟨(R u65 Z849 65),Z5269,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1828,Z5984,Z1828,Z1828⟩,⟨(R u57 Z2940 57),Z6794,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3873,Z7515,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4391 u29 29) u93 93),(R Z7741 u28 28),(R u1 Z42 1)⟩,⟨Z1113,(R Z5444 u100 100),Z1113,Z1113⟩,⟨Z2255,Z6272,Z2255,Z2255⟩,⟨(R Z3233 u64 64),Z6916,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4704,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1370,(R (R Z5575 u29 29) u93 93),Z1370,Z1370⟩,⟨(R u121 Z2538 121),Z6466,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3472,(R Z7097 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4887 u76 76) u112 112),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u1 Z1666 1),(R (R Z5789 u107 107) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u120 Z2703 120),Z6713,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3718,Z7331,Z3718,Z3718⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5296 u112 112),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1903 102),Z6022,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2956 121),Z6814,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3955,Z7549,Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4418 u29 29) u93 93),(R Z7767 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),Z5498,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2297,Z6336,Z2297,Z2297⟩,⟨Z3324,(R Z6949 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4789 u76 76) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1427,Z5626,Z1427,Z1427⟩,⟨Z2589,Z6526,Z2589,Z2589⟩,⟨Z3550,Z7156,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z722 7),(R Z5207 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,(R Z5821 u112 112),Z1726,Z1726⟩,⟨(R Z2767 u118 118),Z6744,(R Z2767 u118 118),(R Z2767 u118 118)⟩,⟨Z3775,Z7419,Z3775,Z3775⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R (R Z5331 u29 29) u90 90) u93 93) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u57 Z2089 57),Z6080,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3018,(R Z6840 u28 28),Z3018,Z3018⟩,⟨(R Z4042 u76 76),(R Z7593 u28 28),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4264 u90 90),Z7641,(R u1 Z12 1)⟩,⟨(R Z1044 u29 29),(R Z5376 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2177,Z6176,Z2177,Z2177⟩,⟨(R (R Z3094 u28 28) u64 64),Z6866,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4590 u107 107),Z7852,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1206 u56 56),(R (R (R Z5531 u29 29) u93 93) u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2402,Z6392,Z2402,Z2402⟩,⟨Z3382,Z6990,Z3382,Z3382⟩⟩,⟨⟨(R Z545 u107 107),(R Z4830 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1597,(R (R Z5680 u100 100) u112 112),Z1597,Z1597⟩,⟨Z2645,Z6596,Z2645,Z2645⟩,⟨Z3620,Z7220,Z3620,Z3620⟩⟩,⟨⟨(R Z782 u14 14),Z5239,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1790,Z5950,Z1790,Z1790⟩,⟨(R u120 Z2856 120),Z6775,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3833,Z7494,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4334 u107 107),Z7710,(R u65 Z29 65)⟩,⟨Z1083,(R (R (R Z5419 u29 29) u93 93) u100 100),Z1083,Z1083⟩,⟨Z2243,Z6228,Z2243,Z2243⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6890,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4652 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1352,(R (R Z5560 u29 29) u93 93),Z1352,Z1352⟩,⟨Z2458,Z6435,Z2458,Z2458⟩,⟨Z3433,Z7036,Z3433,Z3433⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4868 u76 76) u107 107),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1638,(R Z5759 u107 107),Z1638,Z1638⟩,⟨Z2669,Z6652,Z2669,Z2669⟩,⟨Z3663,Z7270,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z856 65),(R Z5277 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1838,(R Z5992 u28 28),Z1838,Z1838⟩,⟨(R u57 Z2944 57),Z6798,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3877,(R Z7523 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4396 u29 29) u93 93) u112 112),(R Z7747 u28 28),(R u65 Z62 65)⟩,⟨(R Z1124 u118 118),(R Z5449 u100 100),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2259,Z6288,Z2259,Z2259⟩,⟨Z3256,(R Z6922 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z340 7),Z4719,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1376,(R (R Z5580 u29 29) u93 93),Z1376,Z1376⟩,⟨(R u121 Z2547 121),Z6486,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3503,Z7105,Z3503,Z3503⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z4897 u76 76),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u65 Z1689 65),(R Z5794 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2723,Z6720,Z2723,Z2723⟩,⟨Z3733,(R Z7355 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u20 Z918 20),Z5302,(R u20 Z918 20),(R u20 Z918 20)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6032,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u121 Z2960 121),Z6818,(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R (R (R Z3994 u29 29) u76 76) u93 93),Z7563,(R (R (R Z3994 u29 29) u76 76) u93 93),(R (R (R Z3994 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4434 u107 107),Z7791,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5512 u29 29) u93 93) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2316,Z6350,Z2316,Z2316⟩,⟨Z3333,Z6960,Z3333,Z3333⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4797 u76 76) u90 90),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5639,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2608 u118 118),(R Z6542 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3568,Z7170,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z736 71),Z5214,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1736,Z5828,Z1736,Z1736⟩,⟨(R u62 Z2777 62),Z6748,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3782,Z7442,Z3782,Z3782⟩⟩,⟨⟨(R u20 Z971 20),(R (R (R Z5335 u29 29) u90 90) u93 93),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u121 Z2119 121),Z6096,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3022 57),(R Z6845 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z4200 u29 29) u93 93),Z7598,(R (R Z4200 u29 29) u93 93),(R (R Z4200 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4278 u90 90) u107 107),Z7682,(R u1 Z17 1)⟩,⟨Z1050,(R (R Z5384 u90 90) u107 107),Z1050,Z1050⟩,⟨(R Z2187 u110 110),Z6192,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3107,Z6878,Z3107,Z3107⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4598 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5546 u29 29) u93 93),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨Z2412,Z6400,Z2412,Z2412⟩,⟨Z3388,Z7003,Z3388,Z3388⟩⟩,⟨⟨Z551,(R (R (R Z4840 u76 76) u100 100) u107 107),Z551,Z551⟩,⟨(R Z1602 u93 93),(R (R Z5689 u100 100) u112 112),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2652,Z6608,Z2652,Z2652⟩,⟨Z3637,Z7231,Z3637,Z3637⟩⟩,⟨⟨Z811,(R Z5248 u100 100),Z811,Z811⟩,⟨(R (R Z1815 u100 100) u107 107),Z5962,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2877 u103 103),Z6782,(R Z2877 u103 103),(R Z2877 u103 103)⟩,⟨Z3859,Z7501,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4364,Z7727,(R u65 Z33 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z5424 u29 29) u93 93) u112 112),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2247,Z6244,Z2247,Z2247⟩,⟨(R u62 Z3191 62),Z6894,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4668 u112 112),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1359,(R (R Z5565 u29 29) u93 93),Z1359,Z1359⟩,⟨(R (R Z2479 u40 40) u64 64),Z6446,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3443,Z7051,Z3443,Z3443⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4874 u76 76) u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1649,(R Z5768 u112 112),Z1649,Z1649⟩,⟨(R u20 Z2676 20),Z6672,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3670,Z7276,Z3670,Z3670⟩⟩,⟨⟨(R u20 Z877 20),(R Z5283 u107 107),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1871,Z6002,Z1871,Z1871⟩,⟨(R u57 Z2948 57),Z6804,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3881,(R Z7529 u28 28),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4402 u29 29) u93 93),(R Z7752 u28 28),(R u65 Z66 65)⟩,⟨(R Z1128 u118 118),(R Z5466 u112 112),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2264,Z6304,Z2264,Z2264⟩,⟨(R Z3260 u128 128),Z6928,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4771 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,(R Z5588 u100 100),Z1384,Z1384⟩,⟨Z2560,Z6500,Z2560,Z2560⟩,⟨Z3515,Z7120,Z3515,Z3515⟩⟩,⟨⟨Z705,(R (R (R Z5194 u29 29) u90 90) u93 93),Z705,Z705⟩,⟨(R u65 Z1698 65),(R (R Z5800 u107 107) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2740,Z6729,Z2740,Z2740⟩,⟨Z3756,Z7396,Z3756,Z3756⟩⟩,⟨⟨(R u20 Z926 20),Z5309,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1990 7),Z6048,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2964 121),(R Z6829 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R Z4002 u76 76) u100 100),(R Z7578 u28 28),(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4478 u100 100) u107 107),Z7812,Z141⟩,⟨(R u71 Z1167 71),(R (R Z5516 u29 29) u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2332,Z6358,Z2332,Z2332⟩,⟨Z3341,Z6968,Z3341,Z3341⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4813 u29 29) u76 76) u93 93),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5652,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2616,(R Z6554 u28 28),Z2616,Z2616⟩,⟨Z3574,(R Z7192 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5223 u29 29) u93 93) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1755 102),Z5837,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2836,Z6752,Z2836,Z2836⟩,⟨Z3787,(R Z7450 u28 28),Z3787,Z3787⟩⟩,⟨⟨(R u20 Z977 20),(R Z5344 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z2136,Z6112,Z2136,Z2136⟩,⟨(R u57 Z3032 57),Z6849,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z4232,Z7612,Z4232,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4288 u90 90) u112 112),(R Z7690 u28 28),(R u65 Z21 65)⟩,⟨Z1072,(R Z5395 u90 90),Z1072,Z1072⟩,⟨Z2198,Z6202,Z2198,Z2198⟩,⟨(R Z3120 u128 128),Z6882,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z247,(R Z4616 u107 107),Z247,Z247⟩,⟨(R u57 Z1245 57),(R (R (R Z5551 u29 29) u93 93) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2425,(R Z6411 u28 28),Z2425,Z2425⟩,⟨Z3417,Z7019,Z3417,Z3417⟩⟩,⟨⟨Z559,(R (R Z4847 u76 76) u100 100),Z559,Z559⟩,⟨Z1614,(R Z5696 u100 100),Z1614,Z1614⟩,⟨Z2660,Z6624,Z2660,Z2660⟩,⟨Z3645,Z7246,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z840 65),(R Z5253 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1821,Z5974,Z1821,Z1821⟩,⟨(R u120 (R u104 Z2923 104) 120),Z6789,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,⟨Z3863,Z7510,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4376 u29 29) u93 93) u100 100),(R Z7733 u28 28),(R u1 Z38 1)⟩,⟨Z1105,(R (R Z5429 u29 29) u93 93),Z1105,Z1105⟩,⟨Z2251,(R Z6256 u28 28),Z2251,Z2251⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),Z6899,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4691,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5570 u29 29) u93 93) u112 112),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u57 Z2512 57),(R Z6456 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3449,Z7088,Z3449,Z3449⟩⟩,⟨⟨(R u78 Z683 78),(R Z4882 u76 76),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1657 u128 128),Z5778,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u20 Z2686 20),Z6704,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3712,Z7309,Z3712,Z3712⟩⟩,⟨⟨Z909,Z5287,Z909,Z909⟩,⟨(R Z1894 u38 38),Z6014,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u121 Z2952 121),Z6809,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3885,Z7542,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4407 u29 29) u93 93),(R Z7757 u28 28),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),(R Z5480 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6316,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3320,Z6934,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z424 65),(R Z4779 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1390,Z5615,Z1390,Z1390⟩,⟨Z2582,Z6508,Z2582,Z2582⟩,⟨Z3525,Z7127,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5199 u90 90) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),(R Z5812 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2758,Z6737,Z2758,Z2758⟩,⟨Z3760,Z7409,Z3760,Z3760⟩⟩,⟨⟨Z956,(R Z5325 u90 90),Z956,Z956⟩,⟨(R u7 Z1996 7),(R Z6064 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6835,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R (R Z4022 u76 76) u112 112),(R Z7588 u28 28),(R (R Z4022 u76 76) u112 112),(R (R Z4022 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4494 u100 100),Z7822,(R u20 Z161 20)⟩,⟨(R u71 Z1174 71),(R (R (R Z5522 u29 29) u93 93) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2342 u110 110),Z6368,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3355,Z6975,Z3355,Z3355⟩⟩,⟨⟨Z515,(R (R (R Z4818 u29 29) u76 76) u93 93),Z515,Z515⟩,⟨(R Z1574 u29 29),(R Z5667 u100 100),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2632,(R Z6562 u28 28),Z2632,Z2632⟩,⟨Z3610,Z7202,Z3610,Z3610⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5228 u29 29) u93 93) u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1762 u100 100),(R Z5846 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2842,Z6757,Z2842,Z2842⟩,⟨Z3805,Z7470,Z3805,Z3805⟩⟩,⟨⟨(R u20 Z986 20),(R Z5351 u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2157,Z6128,Z2157,Z2157⟩,⟨(R u121 Z3046 121),Z6854,(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨Z4246,Z7622,Z4246,Z4246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4259 u29 29) u90 90) u93 93),(R Z7633 u28 28),(R u1 Z7 1)⟩,⟨Z1023,(R (R Z5362 u90 90) u100 100),Z1023,Z1023⟩,⟨Z2164,Z6160,Z2164,Z2164⟩,⟨Z3071,Z6862,Z3071,Z3071⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R Z4511 u100 100),Z7838,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u20 Z1193 20),(R (R (R Z5527 u29 29) u93 93) u100 100),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u62 Z2354 62),Z6378,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3376,(R Z6982 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4824 u29 29) u76 76) u93 93),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1586,(R (R Z5675 u100 100) u107 107),Z1586,Z1586⟩,⟨Z2639,Z6580,Z2639,Z2639⟩,⟨Z3616,Z7216,Z3616,Z3616⟩⟩,⟨⟨Z777,(R (R Z5234 u29 29) u93 93),Z777,Z777⟩,⟨Z1782,Z5871,Z1782,Z1782⟩,⟨(R u120 Z2852 120),Z6763,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3824,Z7486,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4315 u29 29) u93 93),(R Z7696 u28 28),(R u65 Z26 65)⟩,⟨Z1077,(R Z5407 u90 90),Z1077,Z1077⟩,⟨Z2212,Z6220,Z2212,Z2212⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6887,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u78 Z290 78),Z4645,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1312 u28 28),(R (R (R Z5557 u29 29) u93 93) u107 107),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2451 u103 103) u112 112),Z6424,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,⟨Z3427,Z7032,Z3427,Z3427⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4864 u76 76),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1633,(R Z5707 u100 100),Z1633,Z1633⟩,⟨Z2665,Z6646,Z2665,Z2665⟩,⟨Z3656,(R Z7255 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z851 65),(R Z5270 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1832,Z5986,Z1832,Z1832⟩,⟨(R u57 Z2941 57),Z6795,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3874,Z7516,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4392 u29 29) u93 93),(R Z7742 u28 28),(R u1 Z43 1)⟩,⟨Z1114,(R (R Z5445 u100 100) u107 107),Z1114,Z1114⟩,⟨Z2256,Z6280,Z2256,Z2256⟩,⟨(R Z3234 u64 64),Z6917,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4706,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1372,(R (R Z5576 u29 29) u93 93),Z1372,Z1372⟩,⟨(R u121 Z2541 121),Z6468,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3473,Z7099,Z3473,Z3473⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4888 u76 76) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u1 Z1672 1),(R Z5790 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6714,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3719,Z7337,Z3719,Z3719⟩⟩,⟨⟨(R Z915 u90 90),Z5298,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u102 Z1905 102),Z6024,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2957 121),Z6815,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z3982 u76 76),Z7550,(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4419 u29 29) u93 93),Z7769,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),Z5502,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2299,Z6340,Z2299,Z2299⟩,⟨Z3325,Z6952,Z3325,Z3325⟩⟩,⟨⟨Z436,(R (R (R Z4790 u76 76) u90 90) u107 107),Z436,Z436⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5627,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2596,Z6528,Z2596,Z2596⟩,⟨Z3563,Z7161,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5208 u29 29) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1727,(R Z5822 u112 112),Z1727,Z1727⟩,⟨(R Z2769 u118 118),Z6745,(R Z2769 u118 118),(R Z2769 u118 118)⟩,⟨Z3776,Z7420,Z3776,Z3776⟩⟩,⟨⟨(R Z967 u84 84),(R (R (R Z5332 u29 29) u90 90) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u57 Z2095 57),Z6086,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3019 57),(R Z6841 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4046 u76 76),(R Z7594 u28 28),(R Z4046 u76 76),(R Z4046 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4266 u90 90) u100 100),(R Z7648 u28 28),(R u1 Z14 1)⟩,⟨Z1046,(R Z5377 u90 90),Z1046,Z1046⟩,⟨(R Z2183 u110 110),Z6180,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z3097 u28 28) u64 64),Z6867,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4591 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1212 120),(R (R Z5543 u29 29) u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2403,Z6394,Z2403,Z2403⟩,⟨Z3384,(R Z6999 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z547,(R Z4832 u76 76),Z547,Z547⟩,⟨Z1598,(R Z5683 u100 100),Z1598,Z1598⟩,⟨Z2646,Z6600,Z2646,Z2646⟩,⟨Z3632,Z7223,Z3632,Z3632⟩⟩,⟨⟨Z783,Z5241,Z783,Z783⟩,⟨Z1791,Z5956,Z1791,Z1791⟩,⟨(R u120 Z2858 120),Z6777,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3835,Z7497,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4347,Z7714,(R u65 Z30 65)⟩,⟨Z1088,(R (R Z5421 u29 29) u93 93),Z1088,Z1088⟩,⟨Z2244,Z6232,Z2244,Z2244⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6891 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4654 u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1353,(R (R Z5561 u29 29) u93 93),Z1353,Z1353⟩,⟨Z2461,Z6440,Z2461,Z2461⟩,⟨Z3434,Z7042,Z3434,Z3434⟩⟩,⟨⟨(R u78 Z626 78),(R (R (R Z4869 u76 76) u107 107) u112 112),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1640,Z5762,Z1640,Z1640⟩,⟨(R u20 Z2670 20),Z6658,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3665,Z7272,Z3665,Z3665⟩⟩,⟨⟨Z859,(R (R Z5278 u107 107) u112 112),Z859,Z859⟩,⟨(R Z1839 u40 40),Z5996,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u57 Z2945 57),Z6799,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3878,(R Z7524 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4397 u29 29) u93 93),(R Z7748 u28 28),(R u65 Z63 65)⟩,⟨(R Z1125 u118 118),(R Z5452 u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2260,Z6292,Z2260,Z2260⟩,⟨Z3257,Z6923,Z3257,Z3257⟩⟩,⟨⟨(R u7 Z342 7),Z4732,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1377,(R (R Z5582 u29 29) u93 93),Z1377,Z1377⟩,⟨(R u121 Z2548 121),Z6488,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3505,Z7106,Z3505,Z3505⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4900 u76 76),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u65 Z1692 65),(R Z5795 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2731,(R Z6721 u28 28),Z2731,Z2731⟩,⟨Z3735,Z7363,Z3735,Z3735⟩⟩,⟨⟨(R u20 Z919 20),Z5305,(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u102 Z1957 102),Z6036,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2961 121),(R Z6819 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R (R Z3995 u29 29) u76 76) u93 93),Z7564,(R (R (R Z3995 u29 29) u76 76) u93 93),(R (R (R Z3995 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4446,Z7792,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5513 u29 29) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2318,Z6352,Z2318,Z2318⟩,⟨Z3335,(R Z6961 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4799 u29 29) u76 76) u93 93),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5642,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2611 u118 118),(R Z6544 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3569,Z7172,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z739 71),Z5216,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u102 Z1743 102),Z5830,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u62 Z2781 62),Z6749,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3783,(R Z7445 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R u20 Z973 20),(R (R (R Z5336 u29 29) u90 90) u93 93),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u121 Z2126 121),Z6100,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3029 57),(R Z6846 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z4202,Z7605,Z4202,Z4202⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4282 u90 90),Z7683,(R u1 Z18 1)⟩,⟨Z1053,(R (R Z5388 u90 90) u107 107),Z1053,Z1053⟩,⟨(R Z2188 u110 110),(R Z6194 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3117,Z6879,Z3117,Z3117⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4602 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,(R (R Z5547 u29 29) u93 93),Z1235,Z1235⟩,⟨Z2413,Z6404,Z2413,Z2413⟩,⟨Z3390,Z7006,Z3390,Z3390⟩⟩,⟨⟨Z553,(R (R (R Z4842 u76 76) u100 100) u112 112),Z553,Z553⟩,⟨(R Z1603 u93 93),(R (R Z5691 u100 100) u112 112),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2655,Z6614,Z2655,Z2655⟩,⟨Z3641,Z7240,Z3641,Z3641⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5249 u100 100) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z5964,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u120 (R u104 Z2910 104) 120),(R Z6783 u28 28),(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,⟨Z3860,(R Z7502 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4371 u29 29) u93 93),Z7728,(R u65 Z34 65)⟩,⟨(R Z1102 u30 30),(R (R Z5425 u29 29) u93 93),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2248,Z6248,Z2248,Z2248⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6895,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4671 u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1360,(R (R (R Z5566 u29 29) u93 93) u112 112),Z1360,Z1360⟩,⟨(R (R Z2480 u40 40) u64 64),Z6448,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3445,(R Z7072 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4875 u76 76) u107 107),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1654 u128 128),(R Z5772 u112 112),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2680,Z6690,Z2680,Z2680⟩,⟨Z3707,Z7277,Z3707,Z3707⟩⟩,⟨⟨(R u20 Z879 20),(R Z5284 u107 107),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1885,Z6004,Z1885,Z1885⟩,⟨(R u121 Z2949 121),Z6806,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3882,Z7535,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4403 u29 29) u93 93),(R Z7753 u28 28),(R u65 Z67 65)⟩,⟨Z1129,Z5467,Z1129,Z1129⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6308,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨(R Z3261 u128 128),Z6929,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4775 u76 76) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1385,(R Z5593 u100 100),Z1385,Z1385⟩,⟨Z2572,Z6502,Z2572,Z2572⟩,⟨Z3519,Z7121,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),(R Z5195 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R (R Z5801 u107 107) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2744,Z6731,Z2744,Z2744⟩,⟨Z3757,Z7403,Z3757,Z3757⟩⟩,⟨⟨Z928,Z5312,Z928,Z928⟩,⟨(R u7 Z1992 7),Z6052,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6830,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4004 u76 76) u100 100),Z7581,(R (R Z4004 u76 76) u100 100),(R (R Z4004 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),(R Z4484 u100 100),Z7813,(R u20 Z157 20)⟩,⟨(R u71 Z1169 71),(R (R Z5517 u29 29) u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2334,Z6360,Z2334,Z2334⟩,⟨Z3351,Z6969,Z3351,Z3351⟩⟩,⟨⟨Z493,(R (R (R (R Z4814 u29 29) u76 76) u93 93) u100 100),Z493,Z493⟩,⟨Z1553,(R (R Z5663 u100 100) u107 107),Z1553,Z1553⟩,⟨Z2619,(R Z6556 u28 28),Z2619,Z2619⟩,⟨Z3579,Z7198,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5225 u29 29) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1756 102),(R Z5841 u112 112),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2837,Z6753,Z2837,Z2837⟩,⟨Z3789,(R Z7451 u28 28),Z3789,Z3789⟩⟩,⟨⟨(R u20 Z980 20),(R Z5346 u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2141,Z6116,Z2141,Z2141⟩,⟨(R u57 Z3033 57),Z6850,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨Z4236,Z7614,Z4236,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4292 u90 90),(R Z7691 u28 28),(R u65 Z22 65)⟩,⟨(R Z1073 u93 93),(R (R Z5397 u90 90) u112 112),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2204,Z6204,Z2204,Z2204⟩,⟨Z3121,Z6883,Z3121,Z3121⟩⟩,⟨⟨(R Z268 u14 14),(R Z4619 u107 107),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u121 Z1276 121),(R (R (R (R Z5552 u29 29) u93 93) u107 107) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2427,(R Z6412 u28 28),Z2427,Z2427⟩,⟨Z3420,Z7020,Z3420,Z3420⟩⟩,⟨⟨Z561,(R (R Z4848 u76 76) u100 100),Z561,Z561⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5697 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2661,Z6628,Z2661,Z2661⟩,⟨Z3647,(R Z7249 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z843 65),(R Z5256 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1822,Z5976,Z1822,Z1822⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6790,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨Z3864,(R Z7512 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4383 u29 29) u93 93),(R Z7734 u28 28),(R u1 Z39 1)⟩,⟨Z1107,(R (R Z5430 u29 29) u93 93),Z1107,Z1107⟩,⟨Z2252,Z6260,Z2252,Z2252⟩,⟨Z3211,Z6900,Z3211,Z3211⟩⟩,⟨⟨(R u71 Z328 71),Z4694,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5571 u29 29) u93 93) u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2518 57),Z6460,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3469,Z7091,Z3469,Z3469⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4883 u76 76) u112 112),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1658 u128 128),Z5781,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u120 Z2693 120),Z6708,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3713,Z7319,Z3713,Z3713⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5288,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1895 u38 38),Z6015,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u121 Z2953 121),Z6810,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3886,Z7543,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4408 u29 29) u93 93),(R Z7763 u28 28),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),Z5487,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),Z6320,(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3321,Z6945,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z427 65),(R Z4782 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1391,(R Z5617 u107 107),Z1391,Z1391⟩,⟨Z2584,Z6512,Z2584,Z2584⟩,⟨Z3528,(R Z7133 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z716 7),(R Z5200 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,(R Z5816 u107 107),Z1706,Z1706⟩,⟨Z2761,(R Z6738 u28 28),Z2761,Z2761⟩,⟨Z3762,Z7412,Z3762,Z3762⟩⟩,⟨⟨Z958,(R (R (R Z5327 u29 29) u90 90) u93 93),Z958,Z958⟩,⟨(R u7 Z1997 7),Z6068,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6836,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R (R Z4024 u76 76) u112 112),(R Z7589 u28 28),(R (R Z4024 u76 76) u112 112),(R (R Z4024 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨Z163,(R Z4498 u100 100),Z7827,Z163⟩,⟨(R u71 Z1175 71),(R (R (R (R Z5523 u29 29) u93 93) u100 100) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2344 u110 110),Z6370,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3359,Z6976,Z3359,Z3359⟩⟩,⟨⟨Z518,(R (R (R (R Z4819 u29 29) u76 76) u93 93) u112 112),Z518,Z518⟩,⟨(R Z1577 u29 29),(R Z5670 u100 100),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2634,(R Z6564 u28 28),Z2634,Z2634⟩,⟨Z3611,Z7204,Z3611,Z3611⟩⟩,⟨⟨Z754,(R (R Z5229 u29 29) u93 93),Z754,Z754⟩,⟨Z1765,(R Z5852 u112 112),Z1765,Z1765⟩,⟨(R Z2848 u56 56),Z6758,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3806,Z7472,Z3806,Z3806⟩⟩,⟨⟨(R u20 Z989 20),(R (R Z5353 u90 90) u100 100),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z2159,(R Z6132 u28 28),Z2159,Z2159⟩,⟨(R u121 Z3048 121),Z6856,(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨Z4248,Z7627,Z4248,Z4248⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z4260 u29 29) u90 90) u93 93),Z7636,(R u1 Z9 1)⟩,⟨Z1027,(R (R Z5373 u90 90) u107 107),Z1027,Z1027⟩,⟨Z2166,Z6168,Z2166,Z2166⟩,⟨(R Z3092 u64 64),Z6863,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z4562 u112 112),Z7849,(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u20 Z1194 20),(R (R (R Z5528 u29 29) u93 93) u100 100),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R u62 Z2360 62),Z6380,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3378,Z6985,Z3378,Z3378⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4825 u29 29) u76 76) u93 93),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1588,(R (R Z5678 u100 100) u107 107),Z1588,Z1588⟩,⟨Z2642,Z6592,Z2642,Z2642⟩,⟨Z3618,(R Z7217 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R Z779 u14 14),(R Z5235 u100 100),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1787,Z5902,Z1787,Z1787⟩,⟨(R u120 Z2853 120),(R Z6769 u28 28),(R u120 Z2853 120),(R u120 Z2853 120)⟩,⟨Z3825,Z7490,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4316 u29 29) u93 93),Z7705,(R u65 Z27 65)⟩,⟨Z1079,(R Z5417 u90 90),Z1079,Z1079⟩,⟨Z2213,Z6224,Z2213,Z2213⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6888,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4647,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5558 u29 29) u93 93) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u112 112),Z6428,(R (R (R Z2452 u103 103) u107 107) u112 112),(R (R (R Z2452 u103 103) u107 107) u112 112)⟩,⟨Z3428,Z7033,Z3428,Z3428⟩⟩,⟨⟨(R Z621 u14 14),(R Z4866 u76 76),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1634,(R (R Z5754 u107 107) u112 112),Z1634,Z1634⟩,⟨Z2666,Z6648,Z2666,Z2666⟩,⟨Z3658,Z7258,Z3658,Z3658⟩⟩,⟨⟨(R u65 Z853 65),Z5271,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1833,Z5988,Z1833,Z1833⟩,⟨(R u57 Z2942 57),(R Z6796 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3875,Z7518,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4393 u29 29) u93 93) u112 112),(R Z7745 u28 28),(R u1 Z44 1)⟩,⟨Z1116,(R (R Z5447 u100 100) u112 112),Z1116,Z1116⟩,⟨Z2257,Z6284,Z2257,Z2257⟩,⟨(R Z3235 u64 64),Z6919,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4707,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1373,(R (R Z5577 u29 29) u93 93),Z1373,Z1373⟩,⟨(R u121 Z2542 121),Z6472,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3500,Z7100,Z3500,Z3500⟩⟩,⟨⟨(R u78 Z695 78),(R Z4890 u76 76),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u1 Z1674 1),(R Z5791 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2719,Z6717,Z2719,Z2719⟩,⟨Z3722,Z7352,Z3722,Z3722⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5299,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1923 u103 103),Z6028,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u121 Z2958 121),Z6816,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R (R Z3986 u76 76) u90 90),Z7561,(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4420 u29 29) u93 93),Z7774,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z5509 u29 29) u93 93) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2308,Z6344,Z2308,Z2308⟩,⟨Z3326,Z6955,Z3326,Z3326⟩⟩,⟨⟨Z440,(R (R (R Z4792 u76 76) u90 90) u112 112),Z440,Z440⟩,⟨(R (R Z1442 u84 84) u90 90),Z5631,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2602,Z6532,Z2602,Z2602⟩,⟨Z3564,Z7168,Z3564,Z3564⟩⟩,⟨⟨(R u7 Z725 7),(R Z5210 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1734 u38 38),Z5823,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2770 u118 118),Z6746,(R Z2770 u118 118),(R Z2770 u118 118)⟩,⟨Z3778,Z7421,Z3778,Z3778⟩⟩,⟨⟨(R Z968 u84 84),(R (R (R (R Z5333 u29 29) u90 90) u93 93) u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u121 Z2115 121),Z6092,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3020 57),(R Z6842 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R (R Z4197 u29 29) u93 93),(R Z7595 u28 28),(R (R Z4197 u29 29) u93 93),(R (R Z4197 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4268 u90 90) u100 100),(R Z7649 u28 28),(R u1 Z15 1)⟩,⟨(R Z1047 u29 29),(R Z5380 u90 90),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z2185 u110 110),Z6184,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3105,Z6868,Z3105,Z3105⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4594 u107 107) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1217 120),(R (R (R Z5544 u29 29) u93 93) u112 112),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2404,Z6396,Z2404,Z2404⟩,⟨Z3385,(R Z7000 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z548,(R Z4836 u76 76),Z548,Z548⟩,⟨(R Z1600 u93 93),(R Z5686 u100 100),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2647,Z6602,Z2647,Z2647⟩,⟨Z3633,Z7224,Z3633,Z3633⟩⟩,⟨⟨(R u78 Z787 78),Z5243,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5958,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u120 Z2860 120),Z6779,(R u120 Z2860 120),(R u120 Z2860 120)⟩,⟨Z3854,Z7498,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4350,Z7715,(R u65 Z31 65)⟩,⟨(R Z1097 u30 30),(R (R (R Z5422 u29 29) u93 93) u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2245,Z6236,Z2245,Z2245⟩,⟨(R u62 Z3181 62),Z6892,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4658 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1355,(R (R Z5562 u29 29) u93 93),Z1355,Z1355⟩,⟨(R (R Z2475 u40 40) u64 64),Z6442,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3437,(R Z7043 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4870 u76 76) u107 107),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1643,Z5766,Z1643,Z1643⟩,⟨Z2674,Z6664,Z2674,Z2674⟩,⟨Z3666,Z7274,Z3666,Z3666⟩⟩,⟨⟨Z864,(R Z5279 u107 107),Z864,Z864⟩,⟨(R Z1843 u40 40),Z5998,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u57 Z2946 57),Z6802,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3879,(R Z7527 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4399 u29 29) u93 93),(R Z7750 u28 28),(R u65 Z64 65)⟩,⟨(R Z1126 u118 118),(R Z5453 u100 100),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2261,Z6296,Z2261,Z2261⟩,⟨(R Z3258 u128 128),Z6925,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z387,(R (R Z4768 u76 76) u90 90),Z387,Z387⟩,⟨Z1378,(R (R Z5583 u29 29) u93 93),Z1378,Z1378⟩,⟨(R u121 Z2550 121),Z6492,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3509,Z7107,Z3509,Z3509⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4903 u76 76),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u65 Z1694 65),(R (R Z5796 u107 107) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2732,Z6724,Z2732,Z2732⟩,⟨Z3737,Z7364,Z3737,Z3737⟩⟩,⟨⟨(R u20 Z922 20),Z5306,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6040,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u121 Z2962 121),Z6822,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R (R Z3996 u29 29) u76 76) u93 93),Z7566,(R (R (R Z3996 u29 29) u76 76) u93 93),(R (R (R Z3996 u29 29) u76 76) u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4450,Z7799,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1163 71),(R (R (R Z5514 u29 29) u93 93) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2319,Z6354,Z2319,Z2319⟩,⟨Z3337,Z6962,Z3337,Z3337⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4806 u76 76) u112 112),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u126 Z1541 126),Z5646,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2612 u118 118),(R Z6546 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3570,Z7181,Z3570,Z3570⟩⟩,⟨⟨(R u71 Z740 71),Z5220,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1744 102),Z5831,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u62 Z2790 62),Z6750,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3784,(R Z7446 u28 28),Z3784,Z3784⟩⟩,⟨⟨(R u20 Z974 20),(R (R (R Z5338 u29 29) u90 90) u93 93),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u121 Z2128 121),Z6104,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3030 57),(R Z6847 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z4208 u100 100),Z7608,(R Z4208 u100 100),(R Z4208 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4284 u90 90),Z7684,(R u65 Z19 65)⟩,⟨Z1056,(R Z5391 u90 90),Z1056,Z1056⟩,⟨Z2194,(R Z6196 u28 28),Z2194,Z2194⟩,⟨(R Z3118 u128 128),Z6880,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4603 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1239 57),(R (R Z5549 u29 29) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2415,Z6408,Z2415,Z2415⟩,⟨Z3413,Z7008,Z3413,Z3413⟩⟩,⟨⟨Z555,(R (R Z4843 u76 76) u100 100),Z555,Z555⟩,⟨(R Z1605 u93 93),(R (R Z5692 u100 100) u112 112),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2657,Z6620,Z2657,Z2657⟩,⟨Z3642,Z7241,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z817 1),(R Z5250 u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5968,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u120 Z2911 120),Z6785,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3861,Z7505,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4372 u29 29) u93 93),Z7729,(R u1 Z36 1)⟩,⟨Z1103,(R (R Z5426 u29 29) u93 93),Z1103,Z1103⟩,⟨Z2249,Z6252,Z2249,Z2249⟩,⟨(R u126 Z3199 126),Z6897,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z324 71),Z4674,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1361,(R (R (R Z5567 u29 29) u93 93) u112 112),Z1361,Z1361⟩,⟨Z2507,Z6452,Z2507,Z2507⟩,⟨Z3446,Z7078,Z3446,Z3446⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4876 u76 76) u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1655 u128 128),(R Z5773 u112 112),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u20 Z2681 20),Z6694,(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3708,Z7288,Z3708,Z3708⟩⟩,⟨⟨Z882,(R Z5285 u112 112),Z882,Z882⟩,⟨Z1888,Z6008,Z1888,Z1888⟩,⟨(R u121 Z2950 121),Z6807,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3883,Z7537,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4404 u29 29) u93 93),(R Z7755 u28 28),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),Z5471,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R Z6310 u28 28),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3318,Z6931,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z415 65),(R Z4776 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,(R Z5610 u112 112),Z1388,Z1388⟩,⟨Z2576,Z6504,Z2576,Z2576⟩,⟨Z3522,Z7122,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5196 u90 90) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),(R Z5806 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2745,Z6732,Z2745,Z2745⟩,⟨Z3758,Z7404,Z3758,Z3758⟩⟩,⟨⟨Z943,(R (R Z5320 u90 90) u112 112),Z943,Z943⟩,⟨(R u7 Z1993 7),Z6056,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6831,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4014 u76 76) u107 107),Z7584,(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R (R Z4486 u100 100) u112 112),Z7814,(R u20 Z158 20)⟩,⟨(R u71 Z1171 71),(R (R Z5519 u29 29) u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2336,(R Z6362 u28 28),Z2336,Z2336⟩,⟨Z3352,Z6970,Z3352,Z3352⟩⟩,⟨⟨Z503,(R (R (R Z4816 u29 29) u76 76) u93 93),Z503,Z503⟩,⟨Z1558,(R (R Z5665 u100 100) u112 112),Z1558,Z1558⟩,⟨Z2620,(R Z6558 u28 28),Z2620,Z2620⟩,⟨Z3608,Z7199,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5226 u29 29) u93 93) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1757 102),(R Z5842 u112 112),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2839,(R Z6754 u28 28),Z2839,Z2839⟩,⟨Z3801,Z7461,Z3801,Z3801⟩⟩,⟨⟨(R u20 Z982 20),(R Z5347 u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2151,Z6120,Z2151,Z2151⟩,⟨(R u57 Z3034 57),Z6852,(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨Z4238,Z7615,Z4238,Z4238⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4294 u90 90),(R Z7693 u28 28),(R u65 Z23 65)⟩,⟨(R Z1074 u93 93),(R (R Z5401 u90 90) u112 112),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2207,Z6206,Z2207,Z2207⟩,⟨(R Z3123 u128 128),Z6884,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4628,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u121 Z1277 121),(R (R (R Z5553 u29 29) u93 93) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2443,Z6416,Z2443,Z2443⟩,⟨Z3422,Z7021,Z3422,Z3422⟩⟩,⟨⟨Z564,(R (R Z4859 u76 76) u107 107),Z564,Z564⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5700 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2662,Z6632,Z2662,Z2662⟩,⟨Z3649,(R Z7250 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z845 65),(R Z5257 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1826,Z5980,Z1826,Z1826⟩,⟨(R u57 Z2938 57),Z6791,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3866,Z7513,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4387 u29 29) u93 93) u107 107),(R Z7737 u28 28),(R u1 Z40 1)⟩,⟨Z1108,Z5435,Z1108,Z1108⟩,⟨Z2253,Z6264,Z2253,Z2253⟩,⟨Z3231,Z6905,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z330 71),Z4696,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1368,(R (R Z5572 u29 29) u93 93),Z1368,Z1368⟩,⟨(R u57 Z2522 57),Z6462,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3470,Z7095,Z3470,Z3470⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4884 u76 76) u112 112),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1659,Z5784,Z1659,Z1659⟩,⟨Z2694,Z6710,Z2694,Z2694⟩,⟨Z3715,(R Z7322 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5290,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1897,Z6016,Z1897,Z1897⟩,⟨(R u121 Z2954 121),Z6811,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z3895 u76 76),Z7546,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4415 u29 29) u93 93),(R Z7764 u28 28),Z87⟩,⟨(R u7 Z1141 7),(R Z5488 u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),Z6324,(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3322,Z6946,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z428 65),(R Z4783 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1392,(R Z5619 u107 107),Z1392,Z1392⟩,⟨Z2585,Z6518,Z2585,Z2585⟩,⟨Z3531,Z7150,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5201 u90 90) u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,(R Z5817 u112 112),Z1712,Z1712⟩,⟨Z2764,Z6741,Z2764,Z2764⟩,⟨Z3763,(R Z7413 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z961,(R (R (R (R Z5328 u29 29) u90 90) u93 93) u100 100),Z961,Z961⟩,⟨Z2083,Z6072,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6837,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4026 u76 76),(R Z7590 u28 28),(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z4506 u100 100),Z7828,(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1177,(R (R (R Z5524 u29 29) u93 93) u100 100),Z1177,Z1177⟩,⟨(R Z2345 u110 110),Z6372,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3372,Z6978,Z3372,Z3372⟩⟩,⟨⟨Z519,(R (R (R Z4820 u29 29) u76 76) u93 93),Z519,Z519⟩,⟨Z1578,(R Z5671 u100 100),Z1578,Z1578⟩,⟨Z2635,(R Z6568 u28 28),Z2635,Z2635⟩,⟨Z3612,Z7207,Z3612,Z3612⟩⟩,⟨⟨Z758,(R (R Z5230 u29 29) u93 93),Z758,Z758⟩,⟨Z1767,Z5855,Z1767,Z1767⟩,⟨(R Z2849 u56 56),Z6760,(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3820,Z7483,Z3820,Z3820⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R (R (R Z5356 u90 90) u100 100) u112 112),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2160,Z6136,Z2160,Z2160⟩,⟨(R u121 Z3055 121),Z6859,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨Z4250,Z7628,Z4250,Z4250⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35420 ok35420)
