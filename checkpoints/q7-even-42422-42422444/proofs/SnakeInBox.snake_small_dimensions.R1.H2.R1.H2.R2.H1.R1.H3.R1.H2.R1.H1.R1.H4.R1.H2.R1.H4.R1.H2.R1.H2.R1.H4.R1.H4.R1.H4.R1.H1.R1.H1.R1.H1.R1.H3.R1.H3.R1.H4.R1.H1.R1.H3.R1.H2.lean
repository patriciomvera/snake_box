import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s27451 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126452897726504) (lf 90117) (lf 90117)) (node (lf 11208532131) (lf 1117012562409111592) (lf 11208532131) (lf 11208532131)) (node (lf 7449731143) (lf 9372063008604333998182) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485231) (lf 8191246163922941165590) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1663115) (lf 1035944471588290644) (lf 1663115) (lf 1663115)) (node (lf 97318390292645) (lf 8634058105779951190060) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076798002144061571222) (lf 1103496268921569316) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1121531563521802424) (lf 972886383511928902) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10403111059) (lf 7895981168451274506268) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957911) (lf 1144039658134208564) (lf 101717107957911) (lf 101717107957911)) (node (lf 123710025195735) (lf 828750301493461000) (lf 123710025195735) (lf 123710025195735)) (lf 3195173)) (node (node (lf 10671579283) (lf 9371954881531346681884) (lf 10671579283) (lf 10671579283)) (node (lf 1026937276495052932) (lf 8634040113371674230868) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805726941383) (lf 7674539165976971395084) (lf 135805726941383) (lf 135805726941383)) (lf 3457393))) (node (node (node (lf 1597575) (lf 1116987274916986924) (lf 1597575) (lf 1597575)) (node (lf 125905692565667) (lf 1144042956669141032) (lf 125905692565667) (lf 125905692565667)) (node (lf 6107619411) (lf 1103492968507588616) (lf 6107619411) (lf 6107619411)) (node (lf 132507124760752) (lf 7305703374689027883040) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 647185) (lf 1008926169741606923) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 963870381587218484) (lf 7449468971) (lf 7449468971)) (node (lf 136903762043093) (lf 134703463465030) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195139) (lf 7969930296323065118788) (lf 3195139) (lf 3195139))) (node (node (lf 954848892909928580) (lf 1035913683047710748) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136352328261814) (lf 8855392018564662329398) (lf 136352328261814) (lf 136352328261814)) (node (lf 53332690018337) (lf 7231916385199915925512) (lf 53332690018337) (lf 53332690018337)) (lf 3375413)) (node (node (lf 990879889489084564) (lf 819749693805658152) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 5436399625) (lf 8634112170965712289876) (lf 5436399625) (lf 5436399625)) (node (lf 7584145449) (lf 7969876222341210996748) (lf 7584145449) (lf 7584145449)) (lf 3359103))) (node (node (node (lf 4630683653) (lf 126450682724363) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583015338118) (lf 7084369473998944649260) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1531270608053633044) (lf 1103503963892465676) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1859763) (lf 7305703377987562766374) (lf 1859763) (lf 1859763))) (node (node (lf 1433759) (lf 1035953265466703883) (lf 1433759) (lf 1433759)) (node (lf 91882494582086001678942224) (lf 1144019866924613684) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12765570287405265141786) (lf 1103500669920936016) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293449)) (node (node (lf 12416376981) (lf 8412580074508629049372) (lf 12416376981) (lf 12416376981)) (node (lf 11732696719070564040734) (lf 8265096213702441074752) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1013431976446263456) (lf 7969876220142187741192) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3375445)) (node (node (lf 10805829783) (lf 136347495333928) (lf 10805829783) (lf 10805829783)) (node (lf 12175256455500754599946) (lf 9150621006130030886998) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 61030076604459) (lf 7674566191972782178324) (lf 61030076604459) (lf 61030076604459)) (lf 864776899422322716))) (node (node (node (lf 1122439) (lf 1035927976698888203) (lf 1122439) (lf 1122439)) (node (lf 90068884478223274941366282) (lf 9150449846254446313516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 47834326425623) (lf 134702523662358) (lf 47834326425623) (lf 47834326425623)) (node (lf 7986667575) (lf 7674737340853250474026) (lf 7986667575) (lf 7986667575))) (node (node (lf 14026940557) (lf 774704900767809564) (lf 14026940557) (lf 14026940557)) (node (lf 1499315) (lf 1117010363385823284) (lf 1499315) (lf 1499315)) (node (lf 1843421) (lf 7231790284410349322248) (lf 1843421) (lf 1843421)) (lf 3162391)) (node (node (lf 14564139145) (lf 8412679153700431380508) (lf 14564139145) (lf 14564139145)) (node (lf 14161600707) (lf 8634085138372831739968) (lf 14161600707) (lf 14161600707)) (node (lf 6778560549) (lf 6272559594774731063308) (lf 6778560549) (lf 6778560549)) (lf 3375457)) (node (node (lf 123708011454623) (lf 1053947873035026472) (lf 123708011454623) (lf 123708011454623)) (node (lf 14832771213) (lf 9150612004428334268512) (lf 14832771213) (lf 14832771213)) (node (lf 62129856929895) (lf 8191246162823429537812) (lf 62129856929895) (lf 62129856929895)) (lf 1116978477548142603)))) (node (node (node (node (lf 286731) (lf 136348770959400) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 1117015860944044072) (lf 11476983971) (lf 11476983971)) (node (lf 7583965263) (lf 9372063014101892137072) (lf 7583965263) (lf 7583965263)) (node (lf 1144046262788374702) (lf 7305631313796454940698) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 9887652990688889487364) (lf 1117009263874179083) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 792728653582860428) (lf 8634085127377715462188) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1777753) (lf 134701314981926) (lf 1777753) (lf 1777753)) (node (lf 1999068) (lf 972891881070067792) (lf 1999068) (lf 1999068))) (node (node (lf 14161240211) (lf 8486276978811053899804) (lf 14161240211) (lf 14161240211)) (node (lf 100617327796375) (lf 1144040757645852724) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025162911) (lf 7969714090555602108424) (lf 123710025162911) (lf 123710025162911)) (lf 3260711)) (node (node (lf 1286173) (lf 9150611967044938924060) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768159698950) (lf 8634058127770183745620) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108016365720846534) (lf 7305631306099873546252) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3424627))) (node (node (node (lf 1335443) (lf 116557292929076) (lf 1335443) (lf 1335443)) (node (lf 125355399856260) (lf 819749693805723692) (lf 125355399856260) (lf 125355399856260)) (node (lf 14295916739) (lf 1103512759717183496) (lf 14295916739) (lf 14295916739)) (node (lf 974931) (lf 7305793446681575456800) (lf 974931) (lf 974931))) (node (node (lf 385055) (lf 1117012562409111563) (lf 385055) (lf 385055)) (node (lf 11879702699) (lf 1035927976698888244) (lf 11879702699) (lf 11879702699)) (node (lf 16711885015) (lf 134705074077790) (lf 16711885015) (lf 16711885015)) (node (lf 3318163) (lf 7969930297422576746566) (lf 3318163) (lf 3318163))) (node (node (lf 10256777031044682629126) (lf 1144000075715215388) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1392794) (lf 8486466144289054965814) (lf 1392794) (lf 1392794)) (node (lf 1585320401457315872) (lf 909828288926007304) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3244351)) (node (node (lf 1302559) (lf 1116987273641295912) (lf 1302559) (lf 1302559)) (node (lf 5973352517) (lf 9150666041026793046100) (lf 5973352517) (lf 5973352517)) (node (lf 8121098341) (lf 675621312126959636) (lf 8121098341) (lf 8121098341)) (lf 3506559))) (node (node (node (lf 13221568645) (lf 136347495333895) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 8264961094718503436332) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510599237829) (lf 1103472078591655956) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007269) (lf 891813892429758502) (lf 2007269) (lf 2007269))) (node (node (lf 2214731789) (lf 1053968763756265483) (lf 2214731789) (lf 2214731789)) (node (lf 132504104607919) (lf 1026937269984591924) (lf 132504104607919) (lf 132504104607919)) (node (lf 122610245066907) (lf 5460866824533992112136) (lf 122610245066907) (lf 122610245066907)) (lf 3260685)) (node (node (lf 14563942551) (lf 9150449837458353291292) (lf 14563942551) (lf 14563942551)) (node (lf 106115288670369) (lf 8855392024062220468288) (lf 106115288670369) (lf 106115288670369)) (node (lf 7181492323) (lf 7969885227341442498568) (lf 7181492323) (lf 7181492323)) (lf 3359063)) (node (node (lf 14966579351) (lf 963870381587218472) (lf 14966579351) (lf 14966579351)) (node (lf 15772246211) (lf 9372062999808240975958) (lf 15772246211) (lf 15772246211)) (node (lf 1630363545428901930) (lf 7969732111551181389844) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 963856087935844363))) (node (node (node (lf 1122313) (lf 963875882433953856) (lf 1122313) (lf 1122313)) (node (lf 15772000427) (lf 8412670155297269645356) (lf 15772000427) (lf 15772000427)) (node (lf 103367511432038939215151126) (lf 1103500666028621846) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130743) (lf 891809487940730928) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879587985) (lf 954848888546983964) (lf 11879587985) (lf 11879587985)) (node (lf 1466515) (lf 1053962166686400564) (lf 1466515) (lf 1466515)) (node (lf 1810589) (lf 7969660047360073564168) (lf 1810589) (lf 1810589)) (lf 3293463)) (node (node (lf 972878684649324680) (lf 8265123215508996046876) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 8338874188302428700867) (lf 9150611986836148224064) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134155788370084) (lf 7231790286609372577804) (lf 134155788370084) (lf 134155788370084)) (lf 3514795)) (node (node (lf 106113677893777) (lf 963886874261880872) (lf 106113677893777) (lf 106113677893777)) (node (lf 114362766885004) (lf 9150666047623862812768) (lf 114362766885004) (lf 114362766885004)) (node (lf 69826438324303) (lf 7305631311597431685142) (lf 69826438324303) (lf 69826438324303)) (lf 94560953106443)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954857684640038923) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235113123) (lf 1117018059967332392) (lf 15235113123) (lf 15235113123)) (node (lf 16175079633) (lf 1103469878763061256) (lf 16175079633) (lf 16175079633)) (node (lf 7584211025) (lf 936849887898239002) (lf 7584211025) (lf 7584211025))) (node (node (lf 10537279629) (lf 1008923970718318603) (lf 10537279629) (lf 10537279629)) (node (lf 96768634421388) (lf 9150611975841031946284) (lf 96768634421388) (lf 96768634421388)) (node (lf 6510288983) (lf 1103490771766001706) (lf 6510288983) (lf 6510288983)) (node (lf 1720444884563640382) (lf 972885277557686334) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 46732801187861) (lf 9371720694350722990108) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107986675685277846) (lf 1117024657037197364) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 140202699579551) (lf 7674584199774221926408) (lf 140202699579551) (lf 140202699579551)) (lf 3195179)) (node (node (lf 1946378261) (lf 9371981903129110954012) (lf 1946378261) (lf 1946378261)) (node (lf 126458200121478) (lf 8486511196778003169364) (lf 126458200121478) (lf 126458200121478)) (node (lf 1108016365720617126) (lf 828753600296828940) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3408249))) (node (node (node (lf 1089541) (lf 119852807651335) (lf 1089541) (lf 1089541)) (node (lf 30239724199971) (lf 981879282806980652) (lf 30239724199971) (lf 30239724199971)) (node (lf 14430134419) (lf 1103472078054785036) (lf 14430134419) (lf 14430134419)) (node (lf 2023669) (lf 7674737335355692335136) (lf 2023669) (lf 2023669))) (node (node (lf 1187979) (lf 1035951068658057312) (lf 1187979) (lf 1187979)) (node (lf 16040452267) (lf 963875879145439284) (lf 16040452267) (lf 16040452267)) (node (lf 16711950553) (lf 1103492972534120516) (lf 16711950553) (lf 16711950553)) (lf 3482023)) (node (node (lf 12282159251) (lf 8264961085922410414108) (lf 12282159251) (lf 12282159251)) (node (lf 532525) (lf 9150593966940080570422) (lf 532525) (lf 532525)) (node (lf 123710025179345) (lf 1071957875511640072) (lf 123710025179345) (lf 123710025179345)) (lf 3211591)) (node (node (lf 6375612447) (lf 116553870114856) (lf 6375612447) (lf 6375612447)) (node (lf 5973254153) (lf 8486484176279750525014) (lf 5973254153) (lf 5973254153)) (node (lf 8120999977) (lf 828747003763834900) (lf 8120999977) (lf 8120999977)) (lf 123154362793995))) (node (node (node (lf 11074183301) (lf 139647037456436) (lf 11074183301) (lf 11074183301)) (node (lf 3288670247) (lf 9150404810258172526636) (lf 3288670247) (lf 3288670247)) (node (lf 9003002018649834406036) (lf 1103489670777962516) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147495) (lf 999900283486847014) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 1144040758250029158) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607889) (lf 1117009263874179124) (lf 132504104607889) (lf 132504104607889)) (node (lf 999920078253867162) (lf 7231754255613330292744) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244303)) (node (node (lf 12416458901) (lf 8265096193911231774748) (lf 12416458901) (lf 12416458901)) (node (lf 12953452704) (lf 8265105220901695832128) (lf 12953452704) (lf 12953452704)) (node (lf 15369789635) (lf 8191291192222633558024) (lf 15369789635) (lf 15369789635)) (lf 3359067)) (node (node (lf 10625612834976808796176) (lf 1080963973643681832) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14027415749) (lf 9150612001129799385178) (lf 14027415749) (lf 14027415749)) (node (lf 131407411962027) (lf 891813891221798932) (lf 131407411962027) (lf 131407411962027)) (lf 1026906483658555403))) (node (node (node (lf 1138699) (lf 1116998268757737483) (lf 1138699) (lf 1138699)) (node (lf 8633859947400709554314) (lf 9150539918246993887276) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 122610110881943) (lf 1103489671583268896) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781975) (lf 118759604551742) (lf 16577781975) (lf 16577781975))) (node (node (lf 1204243) (lf 1026906483658653724) (lf 1204243) (lf 1204243)) (node (lf 34638307680295) (lf 1035951066443415604) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332690001999) (lf 7231799291609604079624) (lf 53332690001999) (lf 53332690001999)) (lf 3244315)) (node (node (lf 10404098780955983101962) (lf 8855419025868775440412) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 55531042021381) (lf 8855491103254022799424) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913024039) (lf 7969660049559096819724) (lf 6913024039) (lf 6913024039)) (lf 3441003)) (node (node (lf 15100813457) (lf 1080980466318344232) (lf 15100813457) (lf 15100813457)) (node (lf 5436465227) (lf 9371981942711529554020) (lf 5436465227) (lf 5436465227)) (node (lf 132507192090855) (lf 8191102048734865047574) (lf 132507192090855) (lf 132507192090855)) (lf 116553870016519)))) (node (node (node (node (lf 1335429) (lf 1035922479140667403) (lf 1335429) (lf 1335429)) (node (lf 55528357437477) (lf 1117019159478976552) (lf 55528357437477) (lf 55528357437477)) (node (lf 131956429430928) (lf 1103478674856214536) (lf 131956429430928) (lf 131956429430928)) (node (lf 1657386792661942320) (lf 7969732118148251156512) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 11611119757) (lf 1117010364392734806) (lf 11611119757) (lf 11611119757)) (node (lf 4228259887) (lf 9371999926323713490988) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769429) (lf 1103500667773452336) (lf 66526963769429) (lf 66526963769429)) (node (lf 140204243271902) (lf 999917870841004094) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 14295408787) (lf 963856087936040988) (lf 14295408787) (lf 14295408787)) (node (lf 12953526455) (lf 8412580088802280210486) (lf 12953526455) (lf 12953526455)) (node (lf 1144037465621446814) (lf 7674593206973476683784) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3178801)) (node (node (lf 88521223397517) (lf 9150666010240467468316) (lf 88521223397517) (lf 88521223397517)) (node (lf 581701) (lf 9371954912317672259668) (lf 581701) (lf 581701)) (node (lf 843877) (lf 891813890684928012) (lf 843877) (lf 843877)) (lf 3539321))) (node (node (node (lf 4630585349) (lf 123154362794036) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 1053936877918650412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1744981) (lf 1103489670241091596) (lf 1744981) (lf 1744981)) (node (lf 2023651) (lf 999900283352629284) (lf 2023651) (lf 2023651))) (node (node (lf 1302667) (lf 1117015861950873696) (lf 1302667) (lf 1302667)) (node (lf 62125695672361) (lf 1035933474257109044) (lf 62125695672361) (lf 62125695672361)) (node (lf 1558297154224275530) (lf 1103512763743715396) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178761)) (node (node (lf 100615985488019) (lf 7822284264148849655836) (lf 100615985488019) (lf 100615985488019)) (node (lf 368669) (lf 9150666024534118629430) (lf 368669) (lf 368669)) (node (lf 123709890896033) (lf 972852292208803848) (lf 123709890896033) (lf 123709890896033)) (lf 3162443)) (node (node (lf 4228112407) (lf 125351036878888) (lf 4228112407) (lf 4228112407)) (node (lf 663561) (lf 8855446079352376918102) (lf 663561) (lf 663561)) (node (lf 925737) (lf 828750302298767380) (lf 925737) (lf 925737)) (lf 774704900767711243))) (node (node (node (lf 73735) (lf 981884780365135883) (lf 73735) (lf 73735)) (node (lf 2751766537) (lf 8265006130714777223212) (lf 2751766537) (lf 2751766537)) (node (lf 1761367) (lf 1103503964429336596) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 8191246172719034187814) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436219409) (lf 1144042956669141003) (lf 5436219409) (lf 5436219409)) (node (lf 1466419) (lf 1026938369496236084) (lf 1466419) (lf 1466419)) (node (lf 14832853205) (lf 5682263782215928414216) (lf 14832853205) (lf 14832853205)) (lf 3178773)) (node (node (lf 14564139157) (lf 9150539909450900865052) (lf 14564139157) (lf 14564139157)) (node (lf 13624713411) (lf 8855419045659984740416) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 5682263784414951669772) (lf 15504007331) (lf 15504007331)) (lf 3490139)) (node (node (lf 106113677910173) (lf 981890277923356712) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624713357) (lf 9150666044325327929434) (lf 13624713357) (lf 13624713357)) (node (lf 130857656139946) (lf 7969876226739257507860) (lf 130857656139946) (lf 130857656139946)) (lf 1053928081825431563))) (node (node (node (lf 614411) (lf 963886874261880843) (lf 614411) (lf 614411)) (node (lf 3020251173) (lf 8634040091381441675308) (lf 3020251173) (lf 3020251173)) (node (lf 135804653068487) (lf 1103512761327796256) (lf 135804653068487) (lf 135804653068487)) (node (lf 206716307161176) (lf 972885284000301124) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1812127763) (lf 1144000075715117084) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 1035953265466703924) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825364451407) (lf 8191029983444245594120) (lf 69825364451407) (lf 69825364451407)) (lf 3178785)) (node (node (lf 120407194837147) (lf 8486511165991677591580) (lf 120407194837147) (lf 120407194837147)) (node (lf 15369674949) (lf 9372026958916594040896) (lf 15369674949) (lf 15369674949)) (node (lf 61029808136231) (lf 6272586616372495335436) (lf 61029808136231) (lf 61029808136231)) (lf 3244399)) (node (node (lf 1335331) (lf 1117010363385823272) (lf 1335331) (lf 1335331)) (node (lf 5302214727) (lf 9372026978707803340900) (lf 5302214727) (lf 5302214727)) (node (lf 132507192058031) (lf 7969876227838769135638) (lf 132507192058031) (lf 132507192058031)) (lf 123154362794024))))) (node (node (node (node (node (lf 155653) (lf 126450682626059) (lf 155653) (lf 155653)) (node (lf 11476967587) (lf 1026943867054456872) (lf 11476967587) (lf 11476967587)) (node (lf 7449862223) (lf 9150666053121420951658) (lf 7449862223) (lf 7449862223)) (node (lf 140203773452463) (lf 8191327228716233981974) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1155085) (lf 1035944469373550603) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 8855419034664868462636) (lf 97318390292621) (lf 97318390292621)) (node (lf 9076770979996205891734) (lf 1103500666968145956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1121531563521802424) (lf 999907981276201030) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013723795) (lf 8043555121041219354652) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 1053968763756265524) (lf 101717107859607) (lf 101717107859607)) (node (lf 140202833862875) (lf 7231844327605877866504) (lf 140202833862875) (lf 140202833862875)) (lf 3162407)) (node (node (lf 14698143899) (lf 8486529180390187106332) (lf 14698143899) (lf 14698143899)) (node (lf 5839052867) (lf 8855401042256591503444) (lf 5839052867) (lf 5839052867)) (node (lf 135805726941351) (lf 8781343810401557757964) (lf 135805726941351) (lf 135805726941351)) (lf 3482023))) (node (node (node (lf 1204363) (lf 100064618266676) (lf 1204363) (lf 1204363)) (node (lf 125905692565637) (lf 1117024657037197352) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107586579) (lf 1103496267042521096) (lf 6107586579) (lf 6107586579)) (node (lf 132507124760752) (lf 891813892027105312) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 253963) (lf 1026940568519524363) (lf 253963) (lf 253963)) (node (lf 4228243495) (lf 981884780365135924) (lf 4228243495) (lf 4228243495)) (node (lf 14564384981) (lf 134703731900490) (lf 14564384981) (lf 14564384981)) (node (lf 3227907) (lf 8191291225207982391364) (lf 3227907) (lf 3227907))) (node (node (lf 1237015) (lf 1053928081825628188) (lf 1237015) (lf 1237015)) (node (lf 12013887643) (lf 9150539923744552026166) (lf 12013887643) (lf 12013887643)) (node (lf 53332689952801) (lf 7305703361494888349704) (lf 53332689952801) (lf 53332689952801)) (lf 3408183)) (node (node (lf 990879889489084556) (lf 864785690750451752) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 729159) (lf 8855473099850629562452) (lf 729159) (lf 729159)) (node (lf 991335) (lf 8191237151226128269324) (lf 991335) (lf 991335)) (lf 3383707))) (node (node (node (lf 9463472261) (lf 128651921014836) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 7822239236948668891180) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1531272257522401300) (lf 1103512759985618956) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1728691) (lf 7674638259462424887334) (lf 1728691) (lf 1728691))) (node (node (lf 783713206245867654) (lf 1053967664244621323) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 91882494649641645491159056) (lf 963886874261880884) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122610379350171) (lf 1103503968992739416) (lf 122610379350171) (lf 122610379350171)) (lf 3178765)) (node (node (lf 14563860629) (lf 8486367050803601473564) (lf 14563860629) (lf 14563860629)) (node (lf 1581121) (lf 8412670166292385923136) (lf 1581121) (lf 1581121)) (node (lf 1013430876934635680) (lf 8781532959386884407304) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3391829)) (node (node (lf 14966595743) (lf 139646432870440) (lf 14966595743) (lf 14966595743)) (node (lf 12175328513094792527882) (lf 8855491115348650704982) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 58830516477995) (lf 8191075026037589147668) (lf 58830516477995) (lf 58830516477995)) (lf 864776894657298443))) (node (node (node (lf 1237127) (lf 1116992772206690358) (lf 1237127) (lf 1237127)) (node (lf 10994736874783047434250) (lf 7896161321232462676012) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 52232641372183) (lf 1103489670912180246) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114800375) (lf 891813893100847152) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805715081) (lf 85765396955164) (lf 10805715081) (lf 10805715081)) (node (lf 12282388643) (lf 1144031961552699444) (lf 12282388643) (lf 12282388643)) (node (lf 15101304989) (lf 7305577260705321746440) (lf 15101304989) (lf 15101304989)) (lf 3211543)) (node (node (lf 828750302433935496) (lf 8486466129995403804700) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 15235342531) (lf 9150593972437638709312) (lf 15235342531) (lf 15235342531)) (node (lf 1603336999258325028) (lf 6493920523659648335884) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408225)) (node (node (lf 10805813393) (lf 1080969471201902632) (lf 10805813393) (lf 10805813393)) (node (lf 14832672909) (lf 9150621011627589025888) (lf 14832672909) (lf 14832672909)) (node (lf 69826572574827) (lf 7969930269934786052116) (lf 69826572574827) (lf 69826572574827)) (lf 1116978478823964700)))) (node (node (node (node (lf 548875) (lf 139646432772107) (lf 548875) (lf 548875)) (node (lf 12013854883) (lf 1035953265466703912) (lf 12013854883) (lf 12013854883)) (node (lf 7584096337) (lf 1103458883646619656) (lf 7584096337) (lf 7584096337)) (node (lf 1144046262788341934) (lf 7674566195271317061658) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 9887652997285959254020) (lf 1144030862041055243) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 96768634470564) (lf 9150593961442522431532) (lf 96768634470564) (lf 96768634470564)) (node (lf 53332287348821) (lf 1103489671985922086) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089087) (lf 999913478834339920) (lf 2089087) (lf 2089087))) (node (node (lf 7748434236364146507923) (lf 8633850931400998748188) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 1080992560946430004) (lf 135801968320663) (lf 135801968320663)) (node (lf 140202833862815) (lf 6125057697579801018376) (lf 140202833862815) (lf 140202833862815)) (lf 3309863)) (node (node (lf 18143888236565) (lf 9371972895929856196636) (lf 18143888236565) (lf 18143888236565)) (node (lf 127008023044291) (lf 8855419056655101018196) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365720846502) (lf 7674566187574735667212) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506547))) (node (node (node (lf 1597587) (lf 116553870114827) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 864785690750517292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295916691) (lf 1103463281961631756) (lf 14295916691) (lf 14295916691)) (node (lf 974899) (lf 7674728328156437577760) (lf 974899) (lf 974899))) (node (node (lf 647199) (lf 1144034160575987723) (lf 647199) (lf 647199)) (node (lf 11879702695) (lf 1053942375476805684) (lf 11879702695) (lf 11879702695)) (node (lf 136904298930389) (lf 134703328297022) (lf 136904298930389) (lf 136904298930389)) (node (lf 3326211) (lf 8191327255104513048646) (lf 3326211) (lf 3326211))) (node (node (lf 10256777044238822162438) (lf 7084369465202851627036) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11946770586) (lf 9150548930943806783542) (lf 11946770586) (lf 11946770586)) (node (lf 1585320401054597152) (lf 936849886690279432) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3277119)) (node (node (lf 2214846491) (lf 1144008871808172072) (lf 2214846491) (lf 2214846491)) (node (lf 663621) (lf 9372062998708729348180) (lf 663621) (lf 663621)) (node (lf 925797) (lf 7969669061156398088212) (lf 925797) (lf 925797)) (lf 85770966892555))) (node (node (node (lf 10000375941) (lf 136348502523956) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 8412535047308448284716) (lf 22542605918217) (lf 22542605918217)) (node (lf 119311307415701) (lf 1103478675661520916) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007253) (lf 909828290939273254) (lf 2007253) (lf 2007253))) (node (node (lf 3288473613) (lf 1080990361923141643) (lf 3288473613) (lf 3288473613)) (node (lf 106114751766673) (lf 1035944469373550644) (lf 106114751766673) (lf 106114751766673)) (node (lf 122610245001371) (lf 5534653800828964536328) (lf 122610245001371) (lf 122610245001371)) (lf 3293453)) (node (node (lf 12416376969) (lf 9371810766343270563868) (lf 12416376969) (lf 12416376969)) (node (lf 106115221553312) (lf 9150539929242110165056) (lf 106115221553312) (lf 106115221553312)) (node (lf 7181459491) (lf 8191246156226359771144) (lf 7181459491) (lf 7181459491)) (lf 3408215)) (node (node (lf 999887088878043286) (lf 1008906378532012072) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 15772377291) (lf 8855446081551400173658) (lf 15772377291) (lf 15772377291)) (node (lf 1630361895557480490) (lf 828753600833699860) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 981870486713761803))) (node (node (node (lf 9740061023700435124228) (lf 1008911878707740736) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11745452195) (lf 8486457131592242069548) (lf 11745452195) (lf 11745452195)) (node (lf 119311441748167) (lf 1103472079396962336) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783975) (lf 7674737344151785357360) (lf 17114783975) (lf 17114783975))) (node (node (lf 14027071633) (lf 963856087935942684) (lf 14027071633) (lf 14027071633)) (node (lf 3557072917) (lf 1080983764853276724) (lf 3557072917) (lf 3557072917)) (node (lf 1826911) (lf 8191020976244990836744) (lf 1826911) (lf 1826911)) (lf 3326231)) (node (node (lf 972878685320429704) (lf 8412697168098940895260) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1613893) (lf 9371972915721065496640) (lf 1613893) (lf 1613893)) (node (lf 1099004218327990436) (lf 7305577262904345001996) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3424613)) (node (node (lf 123705863938193) (lf 981901273039798312) (lf 123705863938193) (lf 123705863938193)) (node (lf 120960239353996) (lf 9372063005305799114848) (lf 120960239353996) (lf 120960239353996)) (node (lf 110620845065368920025317422) (lf 7969714098252183502870) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3489988619)))) (node (node (node (node (lf 1106053) (lf 981879285827190828) (lf 1106053) (lf 1106053)) (node (lf 8338730055520019054755) (lf 1144039658134208552) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15101206673) (lf 1103472077786349576) (lf 15101206673) (lf 15101206673)) (node (lf 7584210993) (lf 7305793443383040573466) (lf 7584210993) (lf 7584210993))) (node (node (lf 11611021453) (lf 1026938371845161046) (lf 11611021453) (lf 11611021453)) (node (lf 1433647) (lf 9371972904725949218860) (lf 1433647) (lf 1433647)) (node (lf 66526963769431) (lf 134702523875376) (lf 66526963769431) (lf 66526963769431)) (node (lf 1720444884563509310) (lf 936857579513495614) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10182836931262867980292) (lf 819740897712701468) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076626847213796245654) (lf 1144046255204073524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1144037465621479638) (lf 828753600028393480) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3244331)) (node (node (lf 18143888187405) (lf 8855491083462813499420) (lf 18143888187405) (lf 18143888187405)) (node (lf 1035945575395639430) (lf 8634085149367948017748) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9076870067985174806694) (lf 7969741114352389636108) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424633))) (node (node (node (lf 872488965) (lf 119855827861556) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 1008900880973856812) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14698569923) (lf 1103478675124649996) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 828753601907441700) (lf 2007267) (lf 2007267))) (node (node (lf 1187975) (lf 1035951066443415563) (lf 1187975) (lf 1187975)) (node (lf 16040452263) (lf 981890277923356724) (lf 16040452263) (lf 16040452263)) (node (lf 1117015867454570708) (lf 1103496271069052996) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3514795)) (node (node (lf 12282224791) (lf 8855256896282189807644) (lf 12282224791) (lf 12282224791)) (node (lf 532509) (lf 9371972910223507357750) (lf 532509) (lf 532509)) (node (lf 123710025179297) (lf 882780298319216648) (lf 123710025179297) (lf 123710025179297)) (lf 3227975)) (node (node (lf 2080595991) (lf 117653515960360) (lf 2080595991) (lf 2080595991)) (node (lf 565257) (lf 9150566962934502342742) (lf 565257) (lf 565257)) (node (lf 827433) (lf 7231817312605183361044) (lf 827433) (lf 827433)) (lf 126452897726475))) (node (node (node (lf 13221666949) (lf 139646432870411) (lf 13221666949) (lf 13221666949)) (node (lf 2751782921) (lf 7822284272944942678060) (lf 2751782921) (lf 2751782921)) (node (lf 9002984002601856041108) (lf 1103490770289606676) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8121147479) (lf 1071957877524906022) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957257) (lf 1144040757645852683) (lf 5435957257) (lf 5435957257)) (node (lf 864788446912544912) (lf 1144030862041055284) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999920078253801626) (lf 7305541231908302716936) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260687)) (node (node (lf 14563942549) (lf 8412670146501176623132) (lf 14563942549) (lf 14563942549)) (node (lf 5033730115) (lf 8412679173491640680512) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 8191327221019652587528) (lf 15369789603) (lf 15369789603)) (lf 3391835)) (node (node (lf 10625756950164884652048) (lf 1116992771199516712) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14832771275) (lf 9150621008329054142554) (lf 14832771275) (lf 14832771275)) (node (lf 131407411765419) (lf 936849887495585812) (lf 131407411765419) (lf 131407411765419)) (lf 1035913685262712860))) (node (node (node (lf 106507) (lf 1144019867529101376) (lf 106507) (lf 106507)) (node (lf 1417261) (lf 8043744281021662281772) (lf 1417261) (lf 1417261)) (node (lf 135804250415303) (lf 1103496268653133856) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781943) (lf 122058139484222) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 1035913683047612444) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680279) (lf 1053965465221333044) (lf 34638307680279) (lf 34638307680279)) (node (lf 69825498701911) (lf 7305586267904576503816) (lf 69825498701911) (lf 69825498701911)) (lf 3277083)) (node (node (lf 85232590831888008332066826) (lf 9150566931048665137180) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14295802051) (lf 9150639008433912496192) (lf 14295802051) (lf 14295802051)) (node (lf 7449927751) (lf 8191020978444014092300) (lf 7449927751) (lf 7449927751)) (lf 3457387)) (node (node (lf 15101075617) (lf 1117009263874179112) (lf 15101075617) (lf 15101075617)) (node (lf 5436465223) (lf 8855491123045232099428) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735787) (lf 891813891356016662) (lf 140203907735787) (lf 140203907735787)) (lf 116557292929064)))) (node (node (node (node (lf 1597573) (lf 1053936877918584843) (lf 1597573) (lf 1597573)) (node (lf 55528894308389) (lf 1144040757645852712) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728595) (lf 134702523547656) (lf 1728595) (lf 1728595)) (node (lf 132507191877809) (lf 828753601639006240) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6346382602072256233604) (lf 1117010363385823243) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449485359) (lf 9150666019036560490540) (lf 7449485359) (lf 7449485359)) (node (lf 8120901717) (lf 1103503966308384816) (lf 8120901717) (lf 8120901717)) (node (lf 17114775790) (lf 7674737355146901635140) (lf 17114775790) (lf 17114775790))) (node (node (lf 10537312389) (lf 981870486713958428) (lf 10537312389) (lf 10537312389)) (node (lf 136902151184567) (lf 8486367065097252634678) (lf 136902151184567) (lf 136902151184567)) (node (lf 1144036915530088606) (lf 7969741112153366380552) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3211569)) (node (node (lf 86322065875085) (lf 9372026939125384740892) (lf 86322065875085) (lf 86322065875085)) (node (lf 4765294601) (lf 8486529211176512684116) (lf 4765294601) (lf 4765294601)) (node (lf 6913040425) (lf 882782497342472204) (lf 6913040425) (lf 6913040425)) (lf 3187075))) (node (node (node (lf 1409392645) (lf 125353386082356) (lf 1409392645) (lf 1409392645)) (node (lf 127005875298467) (lf 1080958476085526572) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933972254741) (lf 1103490769752735756) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 7674737337554715590692) (lf 2023635) (lf 2023635))) (node (node (lf 1433739) (lf 1117015860944044043) (lf 1433739) (lf 1433739)) (node (lf 62125695672337) (lf 1053947873035026484) (lf 62125695672337) (lf 62125695672337)) (node (lf 1558297154224275482) (lf 1103496271203270726) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211529)) (node (node (lf 118209782210711) (lf 7896071240443822080028) (lf 118209782210711) (lf 118209782210711)) (node (lf 69823350956087) (lf 9372026953419035902006) (lf 69823350956087) (lf 69823350956087)) (node (lf 1013431976714764496) (lf 7305793433487435923464) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3195211)) (node (node (lf 6375596055) (lf 126450682724392) (lf 6375596055) (lf 6375596055)) (node (lf 729097) (lf 9150593984532266614870) (lf 729097) (lf 729097)) (node (lf 991273) (lf 720657308400746516) (lf 991273) (lf 991273)) (lf 85770967089180))) (node (node (node (lf 188423) (lf 1008906381149601846) (lf 188423) (lf 188423)) (node (lf 3288670217) (lf 8412580083304722071596) (lf 3288670217) (lf 3288670217)) (node (lf 52232775721031) (lf 1103512760522489876) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800631) (lf 8191291208715307974694) (lf 8523800631) (lf 8523800631))) (node (node (lf 9731940489) (lf 1117024657037197323) (lf 9731940489) (lf 9731940489)) (node (lf 3691421747) (lf 1035945568885194804) (lf 3691421747) (lf 3691421747)) (node (lf 1810651) (lf 5903624711100845686792) (lf 1810651) (lf 1810651)) (lf 3195157)) (node (node (lf 12416458889) (lf 9371900838335818137628) (lf 12416458889) (lf 12416458889)) (node (lf 14161584323) (lf 9150566950839874437184) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 5903624713299868942348) (lf 15772442819) (lf 15772442819)) (lf 3211615)) (node (node (lf 123705863954589) (lf 1008911876090232872) (lf 123705863954589) (lf 123705863954589)) (node (lf 14832722061) (lf 9372026973210245202010) (lf 14832722061) (lf 14832722061)) (node (lf 130857655943338) (lf 8191237155624174780436) (lf 130857655943338) (lf 130857655943338)) (lf 1080949681536499740))) (node (node (node (lf 1155211) (lf 981901273039798283) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 9150548925446248644652) (lf 24741897609229) (lf 24741897609229)) (node (lf 122609976533143) (lf 134702523777060) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775325369) (lf 999906881764573252) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403094675) (lf 774704901304713244) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578646) (lf 1053967664244621364) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825364418639) (lf 5903651732698609958920) (lf 69825364418639) (lf 69825364418639)) (lf 3211553)) (node (node (lf 10537361555) (lf 8634085118581622439964) (lf 10537361555) (lf 10537361555)) (node (lf 14295801989) (lf 8043744303011894837332) (lf 14295801989) (lf 14295801989)) (node (lf 131407143526599) (lf 828747003226963980) (lf 131407143526599) (lf 131407143526599)) (lf 3285391)) (node (node (lf 2617548835) (lf 1026940568519524392) (lf 2617548835) (lf 2617548835)) (node (lf 6375989323) (lf 9372063007504822370404) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735727) (lf 8191237156723686408214) (lf 140203907735727) (lf 140203907735727)) (lf 123151745089547))))) (node (node (node (node (node (lf 286725) (lf 136348502523944) (lf 286725) (lf 286725)) (node (lf 12013838499) (lf 1035951066443415592) (lf 12013838499) (lf 12013838499)) (node (lf 1712209) (lf 9372026982006338224234) (lf 1712209) (lf 1712209)) (node (lf 1144046262788374758) (lf 828750302701420570) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 80999653353768227677749252) (lf 1053958868151468043) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 9150566939844758159404) (lf 95119232770189) (lf 95119232770189)) (node (lf 9076798002144061472918) (lf 1103503965503078436) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905573990584) (lf 1071965575314260038) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 14161207443) (lf 8264916049926136627228) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 1080990361923141684) (lf 135802102669479) (lf 135802102669479)) (node (lf 123710025195679) (lf 7305631303900850290696) (lf 123710025195679) (lf 123710025195679)) (lf 3211559)) (node (node (lf 14698111123) (lf 8634103132980131954716) (lf 14698111123) (lf 14698111123)) (node (lf 5839118407) (lf 9150548947436481200212) (lf 5839118407) (lf 5839118407)) (node (lf 131407143297191) (lf 828750301761896460) (lf 131407143297191) (lf 131407143297191)) (lf 3359091))) (node (node (node (lf 1335435) (lf 105562176487476) (lf 1335435) (lf 1335435)) (node (lf 94569074278532) (lf 1144046255204073512) (lf 94569074278532) (lf 94569074278532)) (node (lf 14430150867) (lf 1103500665089097736) (lf 14430150867) (lf 14430150867)) (node (lf 16174940336) (lf 936849888300892192) (lf 16174940336) (lf 16174940336))) (node (node (lf 385035) (lf 1035947767908483083) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 1008906378532012084) (lf 7449468967) (lf 7449468967)) (node (lf 136904298930391) (lf 134704134553680) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260675) (lf 8191327254005001420868) (lf 3260675) (lf 3260675))) (node (node (lf 47832446984211) (lf 1080949679992504348) (lf 47832446984211) (lf 47832446984211)) (node (lf 1458346) (lf 8265105215404137693238) (lf 1458346) (lf 1458346)) (node (lf 53332287299617) (lf 882806691161735176) (lf 53332287299617) (lf 53332287299617)) (lf 3424567)) (node (node (lf 990878240020267148) (lf 1008900880973791272) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 5973270537) (lf 8855491114249139077204) (lf 5973270537) (lf 5973270537)) (node (lf 8121016361) (lf 8781532961585907662860) (lf 8121016361) (lf 8121016361)) (lf 3408255))) (node (node (node (lf 10000343173) (lf 128652189450292) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981531652230) (lf 7896026213243641315372) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119311307530389) (lf 1103464382010146836) (lf 119311307530389) (lf 119311307530389)) (node (lf 1108019663920054450) (lf 101166210334758) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1187857) (lf 1117018059967332363) (lf 1187857) (lf 1187857)) (node (lf 106114751783085) (lf 981901273039798324) (lf 106114751783085) (lf 106114751783085)) (node (lf 121510733373595) (lf 1103512765085892696) (lf 121510733373595) (lf 121510733373595)) (lf 3195149)) (node (node (lf 10805764233) (lf 8633941003393546321948) (lf 10805764233) (lf 10805764233)) (node (lf 4362592289) (lf 8486457142587358347328) (lf 4362592289) (lf 4362592289)) (node (lf 6913040483) (lf 7453376393276635529224) (lf 6913040483) (lf 6913040483)) (lf 3424597)) (node (node (lf 10671579287) (lf 864791188308672552) (lf 10671579287) (lf 10671579287)) (node (lf 99740291233317385788735498) (lf 9150639020528540401750) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1630363545429098570) (lf 8781370836397368541204) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 954848891969896476))) (node (node (node (lf 1368199) (lf 1116992771199516683) (lf 1368199) (lf 1368199)) (node (lf 11745468587) (lf 8043735273822407524396) (lf 11745468587) (lf 11745468587)) (node (lf 65426780905495) (lf 1103490770423824406) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130791) (lf 936849889374634032) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456905) (lf 819740897712603164) (lf 11879456905) (lf 11879456905)) (node (lf 12282388627) (lf 1026940568519524404) (lf 12282388627) (lf 12282388627)) (node (lf 1810645) (lf 7453151213295266594824) (lf 1810645) (lf 1810645)) (lf 3227927)) (node (node (lf 972865490509791368) (lf 9150548916650155622428) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 14161633475) (lf 8634103152771341254720) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 828743704692031500) (lf 125909316706469) (lf 125909316706469)) (lf 3440993)) (node (node (lf 12953329821) (lf 1116998268757737512) (lf 12953329821) (lf 12953329821)) (node (lf 120960239354052) (lf 8855491120846208843872) (lf 120960239354052) (lf 120960239354052)) (node (lf 69826572574823) (lf 8191291198819703324692) (lf 69826572574823) (lf 69826572574823)) (lf 1144000076319801372)))) (node (node (node (node (lf 286739) (lf 94561490010123) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 1053967664244621352) (lf 15235080355) (lf 15235080355)) (node (lf 6510223377) (lf 1103463281693196296) (lf 6510223377) (lf 6510223377)) (node (lf 1144045712696983726) (lf 828753601236353050) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9731940485) (lf 981902372551442443) (lf 9731940485) (lf 9731940485)) (node (lf 96768634470540) (lf 8634103141776224976940) (lf 96768634470540) (lf 96768634470540)) (node (lf 5973401685) (lf 1103503965637296166) (lf 5973401685) (lf 5973401685)) (node (lf 69826438225983) (lf 999917876880851032) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1220629) (lf 8855211860285916020764) (lf 1220629) (lf 1220629)) (node (lf 828762948696850582) (lf 1117021358502264884) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 140202699612375) (lf 828752500516749320) (lf 140202699612375) (lf 140202699612375)) (lf 3326247)) (node (node (lf 18143888236557) (lf 8855473069064303984668) (lf 18143888236557) (lf 18143888236557)) (node (lf 117661100425350) (lf 9150566961834990714964) (lf 117661100425350) (lf 117661100425350)) (node (lf 1071983720075411622) (lf 7969714092754625363980) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3252619))) (node (node (node (lf 1597603) (lf 117656804573236) (lf 1597603) (lf 1597603)) (node (lf 125355869642884) (lf 954857684640104492) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698602707) (lf 1103464381473275916) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 7969876233336327274528) (lf 811091) (lf 811091))) (node (node (lf 647215) (lf 1026943869403299936) (lf 647215) (lf 647215)) (node (lf 16040468655) (lf 1116992771199516724) (lf 16040468655) (lf 16040468655)) (node (lf 15101272277) (lf 134704670638142) (lf 15101272277) (lf 15101272277)) (node (lf 3350935) (lf 8781650087062056714310) (lf 3350935) (lf 3350935))) (node (node (lf 10256777044239291965446) (lf 7896026204447548293148) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11946770586) (lf 8412697182392592056374) (lf 11946770586) (lf 11946770586)) (node (lf 123710025212121) (lf 972878683709308936) (lf 123710025212121) (lf 123710025212121)) (lf 3309887)) (node (node (lf 2214846487) (lf 100059182432296) (lf 2214846487) (lf 2214846487)) (node (lf 5436383241) (lf 8265123247394833252438) (lf 5436383241) (lf 5436383241)) (node (lf 7584129065) (lf 8191029990041315360788) (lf 7584129065) (lf 7584129065)) (lf 9060024331))) (node (node (node (lf 11074117765) (lf 136347495333899) (lf 11074117765) (lf 11074117765)) (node (lf 2751782949) (lf 8486322023603420708908) (lf 2751782949) (lf 2751782949)) (node (lf 121510330671253) (lf 134702523645972) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023543) (lf 936849888703545382) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 1117019160485757030) (lf 5435957261) (lf 5435957261)) (node (lf 132504104607917) (lf 1053958868151468084) (lf 132504104607917) (lf 132504104607917)) (node (lf 120410684874907) (lf 5682227753418909384712) (lf 120410684874907) (lf 120410684874907)) (lf 3162383)) (node (node (lf 14563860617) (lf 7896161312436369653788) (lf 14563860617) (lf 14563860617)) (node (lf 12953518256) (lf 9371900858127027437632) (lf 12953518256) (lf 12953518256)) (node (lf 15504023779) (lf 7969903241739952013320) (lf 15504023779) (lf 15504023779)) (lf 3424599)) (node (node (lf 1318945) (lf 1026920777309929512) (lf 1318945) (lf 1318945)) (node (lf 129207314768067) (lf 9150593986731289870426) (lf 129207314768067) (lf 129207314768067)) (node (lf 13355938164155175485482) (lf 8191120062033862934548) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 1008892087498440732))) (node (node (node (lf 9731907717) (lf 1026926274868150283) (lf 9731907717) (lf 9731907717)) (node (lf 15772016811) (lf 8634031084182186917932) (lf 15772016811) (lf 15772016811)) (node (lf 122610110881991) (lf 134702523744288) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783959) (lf 7969885249331675054128) (lf 17114783959) (lf 17114783959))) (node (node (lf 14027202705) (lf 981870486713860124) (lf 14027202705) (lf 14027202705)) (node (lf 1387137825643986964) (lf 1117012562409111604) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332690034775) (lf 8781316786604770230280) (lf 53332690034775) (lf 53332690034775)) (lf 3162395)) (node (node (lf 972878685320413320) (lf 8486484144393913319452) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 55531042021443) (lf 8634112159970596012096) (lf 55531042021443) (lf 55531042021443)) (node (lf 134155788124324) (lf 7453151215494289850380) (lf 134155788124324) (lf 134155788124324)) (lf 3506533)) (node (node (lf 123708011454621) (lf 1008922871206674472) (lf 123708011454621) (lf 123708011454621)) (node (lf 120959836651660) (lf 8855473108646722584676) (lf 120959836651660) (lf 120959836651660)) (node (lf 110621361578709332299202606) (lf 7969732112650693017622) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 100064618266664)))) (node (node (node (node (lf 1138821) (lf 981879282806915083) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 1053968763756265512) (lf 1351717) (lf 1351717)) (node (lf 16174948497) (lf 1103473177297993736) (lf 16174948497) (lf 16174948497)) (node (lf 62129856716849) (lf 7969876230037792391194) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10537246853) (lf 1035945571099918422) (lf 10537246853) (lf 10537246853)) (node (lf 3288719403) (lf 9150620983040286703660) (lf 3288719403) (lf 3288719403)) (node (lf 8120901719) (lf 1103489672657010736) (lf 8120901719) (lf 8120901719)) (node (lf 1720444884026638398) (lf 972886377069330494) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 10182981046450943836164) (lf 864776894657495068) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107986675685179542) (lf 1144050653250650164) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1008928926708973726) (lf 7231871349203642138632) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3309867)) (node (node (lf 1946329101) (lf 9150638988642703196188) (lf 1946329101) (lf 1946329101)) (node (lf 5436399685) (lf 8855446078252865290324) (lf 5436399685) (lf 5436399685)) (node (lf 7584145509) (lf 7969759128750899150860) (lf 7584145509) (lf 7584145509)) (lf 3449251))) (node (node (node (lf 1409359877) (lf 119852807651339) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 1026915279751774252) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698569875) (lf 134702523580428) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 828759099465662500) (lf 2007251) (lf 2007251))) (node (node (lf 1302673) (lf 1053965465221333003) (lf 1302673) (lf 1302673)) (node (lf 35737416605737) (lf 1008911876090232884) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794139) (lf 1103500669115629636) (lf 1794139) (lf 1794139)) (lf 3547567)) (node (node (lf 14429708439) (lf 9150404801462079504412) (lf 14429708439) (lf 14429708439)) (node (lf 434221) (lf 8855473083357955145782) (lf 434221) (lf 434221)) (node (lf 123710025113761) (lf 891787497708175368) (lf 123710025113761) (lf 123710025113761)) (lf 3293511)) (node (node (lf 4228112411) (lf 119852807651368) (lf 4228112411) (lf 4228112411)) (node (lf 729169) (lf 8412724221582542372950) (lf 729169) (lf 729169)) (node (lf 991345) (lf 7305604288900155785236) (lf 991345) (lf 991345)) (lf 85764591550471))) (node (node (node (lf 13221798021) (lf 954863185621057590) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 7896071249239915102252) (lf 26940786647049) (lf 26940786647049)) (node (lf 9003002017000365523092) (lf 1103496267847827476) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147447) (lf 7674737338654227218470) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288604689) (lf 1117021359509012586) (lf 3288604689) (lf 3288604689)) (node (lf 1080961229026328720) (lf 981902372551442484) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 990912328639266970) (lf 7674476113383164837896) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293455)) (node (node (lf 12416360585) (lf 8634031075386093895708) (lf 12416360585) (lf 12416360585)) (node (lf 5033746499) (lf 8412697187890150195264) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 8781623031379431981064) (lf 15772475619) (lf 15772475619)) (lf 3440987)) (node (node (lf 10625756967207516225552) (lf 1144014369366392872) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14027415693) (lf 8855491117547673960538) (lf 14027415693) (lf 14027415693)) (node (lf 129207851638955) (lf 1071957876316946452) (lf 129207851638955) (lf 129207851638955)) (lf 1035913683047514123))) (node (node (node (lf 221195) (lf 1144019866924613643) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 8265105209906579554348) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311441649815) (lf 1103500666699710496) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577650871) (lf 891820490707484740) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812111379) (lf 1080949679992406044) (lf 1812111379) (lf 1812111379)) (node (lf 34638307581975) (lf 1080987063388209204) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909938767) (lf 7674521149379438624776) (lf 52232909938767) (lf 52232909938767)) (lf 3293467)) (node (node (lf 10404368998033136959498) (lf 9371927859933582409756) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 15369543875) (lf 9371999937318829768768) (lf 15369543875) (lf 15369543875)) (node (lf 7449927719) (lf 8781316788803793485836) (lf 7449927719) (lf 7449927719)) (lf 3506539)) (node (node (lf 123708011454609) (lf 1144030862041055272) (lf 123708011454609) (lf 123708011454609)) (node (lf 6376005711) (lf 9150639028225121796196) (lf 6376005711) (lf 6376005711)) (node (lf 132507192090799) (lf 999900282413105174) (lf 132507192090799) (lf 132507192090799)) (lf 117656804573224)))) (node (node (node (node (lf 1204359) (lf 1116987274648551468) (lf 1204359) (lf 1204359)) (node (lf 55528894341157) (lf 1080992560946429992) (lf 55528894341157) (lf 55528894341157)) (node (lf 5839167571) (lf 1103489669972656136) (lf 5839167571) (lf 5839167571)) (node (lf 16175186128) (lf 7305658338692754096160) (lf 16175186128) (lf 16175186128))) (node (node (lf 253969) (lf 1144031962157006934) (lf 253969) (lf 253969)) (node (lf 3154468903) (lf 9372062976718496792620) (lf 3154468903) (lf 3154468903)) (node (lf 8120967257) (lf 16443179070) (lf 8120967257) (lf 8120967257)) (node (lf 17114775774) (lf 7969885260326791331908) (lf 17114775774) (lf 17114775774))) (node (node (lf 14295474325) (lf 1008892084880834588) (lf 14295474325) (lf 14295474325)) (node (lf 16711622839) (lf 9150449851752004452406) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 7305676339897124077576) (lf 1843297) (lf 1843297)) (lf 3244337)) (node (node (lf 121506572230797) (lf 9372062967922403770396) (lf 121506572230797) (lf 121506572230797)) (node (lf 5973352519) (lf 8855464092651374805076) (lf 5973352519) (lf 5973352519)) (node (lf 8121098343) (lf 972854491232059404) (lf 8121098343) (lf 8121098343)) (lf 3219847))) (node (node (node (lf 2483134469) (lf 125351036878859) (lf 2483134469) (lf 2483134469)) (node (lf 127005875364007) (lf 1116987273641361452) (lf 127005875364007) (lf 127005875364007)) (node (lf 1531272257522516036) (lf 1103496267310956556) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023603) (lf 828755801064947750) (lf 2023603) (lf 2023603))) (node (node (lf 1302663) (lf 1144037459110920203) (lf 1302663) (lf 1302663)) (node (lf 62125695639569) (lf 1080969471201902644) (lf 62125695639569) (lf 62125695639569)) (node (lf 1558297154224209946) (lf 1103500669249847366) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227913)) (node (node (lf 7896026205551422750854) (lf 8043645193033766928412) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11732417495893667069982) (lf 7896161332227578953792) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1013431976714764448) (lf 7453367386077380771848) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3342667)) (node (node (lf 6375858207) (lf 128649974415400) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 8486529212276024311894) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 7231844334202947633172) (lf 1925227) (lf 1925227)) (lf 85765396856843))) (node (node (node (lf 319495) (lf 1008906378532012043) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 8633941012189639344172) (lf 1400875) (lf 1400875)) (node (lf 52232775720983) (lf 1103472078725873686) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 8191327237512327004198) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715085) (lf 1117024658312331376) (lf 10805715085) (lf 10805715085)) (node (lf 3557187619) (lf 1053959967663112244) (lf 3557187619) (lf 3557187619)) (node (lf 14832853149) (lf 6124985639985762959368) (lf 14832853149) (lf 14832853149)) (lf 3227925)) (node (node (lf 14563942537) (lf 8043744272225569259548) (lf 14563942537) (lf 14563942537)) (node (lf 15235326147) (lf 8412724209487914467392) (lf 15235326147) (lf 15235326147)) (node (lf 8634112179769926238370) (lf 6051198665889813790732) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3277151)) (node (node (lf 12953329823) (lf 1026926274868150312) (lf 12953329823) (lf 12953329823)) (node (lf 14832771269) (lf 9372063002007264231514) (lf 14832771269) (lf 14832771269)) (node (lf 129207784521898) (lf 7674737328758622568468) (lf 129207784521898) (lf 129207784521898)) (lf 1080949679992307723))) (node (node (node (lf 1269899) (lf 1008922873824018516) (lf 1269899) (lf 1269899)) (node (lf 26941055082509) (lf 8265123224305089069100) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798002144061571270) (lf 1103489671851704356) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905708437720) (lf 909835988728627270) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12013707411) (lf 7084324429206577840156) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503480342) (lf 1080989262411497524) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 105784551419033653416149022) (lf 828747002958528520) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244321)) (node (node (lf 120407060603027) (lf 8855446047466539712540) (lf 120407060603027) (lf 120407060603027)) (node (lf 15369543813) (lf 8265105231896812109908) (lf 15369543813) (lf 15369543813)) (node (lf 131407143526567) (lf 7231817308207136849932) (lf 131407143526567) (lf 131407143526567)) (lf 3309935)) (node (node (lf 2885984291) (lf 1053962166686400552) (lf 2885984291) (lf 2885984291)) (node (lf 7449731147) (lf 9150639029324633423974) (lf 7449731147) (lf 7449731147)) (node (lf 140203773485287) (lf 7674737329858134196246) (lf 140203773485287) (lf 140203773485287)) (lf 125353386082344))))) (node (node (node (node (node (lf 155659) (lf 136347495235595) (lf 155659) (lf 155659)) (node (lf 15235063971) (lf 1053965465221333032) (lf 15235063971) (lf 15235063971)) (node (lf 6510223439) (lf 9372063010803357253738) (lf 6510223439) (lf 6510223439)) (node (lf 1080995317913796782) (lf 7231844337501482516506) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 9887580933094851559428) (lf 1117009264881107028) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 97318390243469) (lf 8412724198492798189612) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076798001593970114710) (lf 134702523793446) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007261) (lf 936859785516154954) (lf 2007261) (lf 2007261))) (node (node (lf 12013756563) (lf 8412490002516081475612) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 1117019159478976564) (lf 135802102669463) (lf 135802102669463)) (node (lf 140202833862871) (lf 7674566185375712411656) (lf 140202833862871) (lf 140202833862871)) (lf 3227943)) (node (node (lf 8043492070650799079562) (lf 8855464061865049227292) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 6912925767) (lf 8265123246295321624660) (lf 6912925767) (lf 6912925767)) (node (lf 135805189808295) (lf 7231844329804901122060) (lf 135805189808295) (lf 135805189808295)) (lf 3391859))) (node (node (node (lf 1597579) (lf 105557411659787) (lf 1597579) (lf 1597579)) (node (lf 125355869642914) (lf 1144050653250650152) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698586323) (lf 1103503963624030216) (lf 14698586323) (lf 14698586323)) (node (lf 974947) (lf 891800691847708704) (lf 974947) (lf 974947))) (node (node (lf 647179) (lf 1053962166686400523) (lf 647179) (lf 647179)) (node (lf 7449600047) (lf 1026920777309929524) (lf 7449600047) (lf 7449600047)) (node (lf 15101272279) (lf 134704671424600) (lf 15101272279) (lf 15101272279)) (node (lf 3285391) (lf 8781623064364780814404) (lf 3285391) (lf 3285391))) (node (node (lf 10256632915856606773254) (lf 1116978477548339228) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1458330) (lf 8412679167994082541622) (lf 1458330) (lf 1458330)) (node (lf 1585320401457315920) (lf 891813890416492552) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3522871)) (node (node (lf 990879889489035404) (lf 1026915279751708712) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 581641) (lf 9150639019429028773972) (lf 581641) (lf 581641)) (node (lf 843817) (lf 7674737324360576057356) (lf 843817) (lf 843817)) (lf 3441023))) (node (node (node (lf 11074084997) (lf 131948911951883) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 8043600165833586163756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510330785989) (lf 1103469879568367636) (lf 121510330785989) (lf 121510330785989)) (node (lf 2040053) (lf 882806693175001126) (lf 2040053) (lf 2040053))) (node (node (lf 1140957193) (lf 1144039658134208523) (lf 1140957193) (lf 1140957193)) (node (lf 132503030849709) (lf 1008922871206674484) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610245066955) (lf 1103512765488545886) (lf 122610245066955) (lf 122610245066955)) (lf 3244301)) (node (node (lf 12416458903) (lf 8855301932278463594524) (lf 12416458903) (lf 12416458903)) (node (lf 35738356162593) (lf 8634031095177303195712) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 7674737322161552801800) (lf 7181475939) (lf 7181475939)) (lf 3490133)) (node (node (lf 14966579355) (lf 954863182198259752) (lf 14966579355) (lf 14966579355)) (node (lf 14698504387) (lf 9150666042126304673878) (lf 14698504387) (lf 14698504387)) (node (lf 1630363545429098538) (lf 828752501322055700) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 963856091224653852))) (node (node (node (lf 1630343) (lf 1144014369970962486) (lf 1630343) (lf 1630343)) (node (lf 11611234467) (lf 8265096202707324796972) (lf 11611234467) (lf 11611234467)) (node (lf 103367511432038939215151174) (lf 1103496267982045206) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16712130775) (lf 1071957878195994672) (lf 16712130775) (lf 16712130775))) (node (node (lf 14026940553) (lf 864776894657396764) (lf 14026940553) (lf 14026940553)) (node (lf 1466531) (lf 1035947767908483124) (lf 1466531) (lf 1466531)) (node (lf 14832803997) (lf 7674512142180183867400) (lf 14832803997) (lf 14832803997)) (lf 3277079)) (node (node (lf 972878685320429716) (lf 9371909845535072895004) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 15235375299) (lf 8855464081656258527296) (lf 15235375299) (lf 15235375299)) (node (lf 134155788370116) (lf 666609714825691148) (lf 134155788370116) (lf 134155788370116)) (lf 3490145)) (node (node (lf 15100813469) (lf 1144019866924613672) (lf 15100813469) (lf 15100813469)) (node (lf 990906280788394124) (lf 9150639026026098540640) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 69826438324327) (lf 7231844335302459260950) (lf 69826438324327) (lf 69826438324327)) (lf 1144000075715018763)))) (node (node (node (node (lf 548899) (lf 954857688062918700) (lf 548899) (lf 548899)) (node (lf 12013887651) (lf 1080989262411497512) (lf 12013887651) (lf 12013887651)) (node (lf 12396716473473078771728) (lf 1103464381204840456) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1974385) (lf 891813891624452122) (lf 1974385) (lf 1974385))) (node (node (lf 95118293082253) (lf 1008923973335646294) (lf 95118293082253) (lf 95118293082253)) (node (lf 95119165653132) (lf 8855464070661142249516) (lf 95119165653132) (lf 95119165653132)) (node (lf 66526426882133) (lf 1103489672254357546) (lf 66526426882133) (lf 66526426882133)) (node (lf 1720444884563640414) (lf 1071975470918910040) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 46732801122323) (lf 9150359765465805717532) (lf 46732801122323) (lf 46732801122323)) (node (lf 1107986675685277862) (lf 1144042956669141044) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 140202699612319) (lf 7305649318299359805448) (lf 140202699612319) (lf 140202699612319)) (lf 3162411)) (node (node (lf 15944730714125) (lf 9150620974244193681436) (lf 15944730714125) (lf 15944730714125)) (node (lf 126457193447558) (lf 8412724220483030745172) (lf 126457193447558) (lf 126457193447558)) (node (lf 1108012517094375590) (lf 7969732107153134878732) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375481))) (node (node (node (lf 7158066364012550996100) (lf 117653515960331) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 963864884029063212) (lf 56628540153895) (lf 56628540153895)) (node (lf 14430134467) (lf 1103469879031496716) (lf 14430134467) (lf 14430134467)) (node (lf 1666396739890462770) (lf 8191237162221244547104) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 81605370723245044590002182) (lf 1026943867054456843) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 954868679756480564) (lf 11745452199) (lf 11745452199)) (node (lf 16711885013) (lf 1103490773510832196) (lf 16711885013) (lf 16711885013)) (lf 3449251)) (node (node (lf 84023517546408279781031942) (lf 8043600157037493141532) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 532533) (lf 9150566945342316298294) (lf 532533) (lf 532533)) (node (lf 123710025212113) (lf 999900281473581064) (lf 123710025212113) (lf 123710025212113)) (lf 3350935)) (node (node (lf 4228128799) (lf 105557411659816) (lf 4228128799) (lf 4228128799)) (node (lf 729157) (lf 8412697199984778100822) (lf 729157) (lf 729157)) (node (lf 991333) (lf 8781325800401094754324) (lf 991333) (lf 991333)) (lf 9060122635))) (node (node (node (lf 13221601413) (lf 136348770959412) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 8855256905078282829868) (lf 26940786663433) (lf 26940786663433)) (node (lf 9003002018649834406084) (lf 134700107022356) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523817079) (lf 972878685722574886) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731785) (lf 1117019159478976523) (lf 2214731785) (lf 2214731785)) (node (lf 132503030833297) (lf 1080980466318344244) (lf 132503030833297) (lf 132503030833297)) (node (lf 999920078253867210) (lf 5903588682303826657288) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211535)) (node (node (lf 14564139159) (lf 8043735265026314502172) (lf 14564139159) (lf 14564139159)) (node (lf 12953518240) (lf 8043744292016778559552) (lf 12953518240) (lf 12953518240)) (node (lf 15772459235) (lf 7969930263337716285448) (lf 15772459235) (lf 15772459235)) (lf 3490135)) (node (node (lf 53330676293661) (lf 1035927976698888232) (lf 53330676293661) (lf 53330676293661)) (node (lf 1053962173196812426) (lf 8855464095949909688410) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 131407411962059) (lf 828759098391920660) (lf 131407411962059) (lf 131407411962059)) (lf 1026906486007955484))) (node (node (node (lf 79174032212100) (lf 1035933476472012864) (lf 79174032212100) (lf 79174032212100)) (node (lf 15771984035) (lf 8855392013067104190508) (lf 15771984035) (lf 15771984035)) (node (lf 135804653084887) (lf 134700912328736) (lf 135804653084887) (lf 135804653084887)) (node (lf 17114783927) (lf 108863999754302) (lf 17114783927) (lf 17114783927))) (node (node (lf 7674638256168252833928) (lf 1008892084880736284) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1499191) (lf 1026943867054456884) (lf 1499191) (lf 1499191)) (node (lf 69825498701915) (lf 5903633718300100444168) (lf 69825498701915) (lf 69825498701915)) (lf 3195163)) (node (node (lf 1269787) (lf 8634058096983858167836) (lf 1269787) (lf 1269787)) (node (lf 6778691653) (lf 9150620994035402981440) (lf 6778691653) (lf 6778691653)) (node (lf 1892455) (lf 7674512144379207122956) (lf 1892455) (lf 1892455)) (lf 3391851)) (node (node (lf 12953329809) (lf 1026937269984591912) (lf 12953329809) (lf 12953329809)) (node (lf 120960239304844) (lf 9150621013826612281444) (lf 120960239304844) (lf 120960239304844)) (node (lf 110621361574202983892762670) (lf 828753600967917590) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 100059182333963)))) (node (node (node (node (lf 1204357) (lf 1026915279751708683) (lf 1204357) (lf 1204357)) (node (lf 29140078370853) (lf 1080990361923141672) (lf 29140078370853) (lf 29140078370853)) (node (lf 132506252353681) (lf 1103475376321282056) (lf 132506252353681) (lf 132506252353681)) (node (lf 7583965233) (lf 7305649331493499338784) (lf 7583965233) (lf 7583965233))) (node (node (lf 11610988677) (lf 1035945568885194763) (lf 11610988677) (lf 11610988677)) (node (lf 3288719399) (lf 9150638997438796218412) (lf 3288719399) (lf 3288719399)) (node (lf 6510288981) (lf 1103490772168654896) (lf 6510288981) (lf 6510288981)) (node (lf 140204310388959) (lf 999907975236206654) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10537312403) (lf 954848888547082268) (lf 10537312403) (lf 10537312403)) (node (lf 1107986125593821334) (lf 7896071254737473241142) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1144037465621479582) (lf 7305658325498614562824) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3326251)) (node (node (lf 10477894764999764770828) (lf 9371999917527620468764) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 5973270597) (lf 9150593983432754987092) (lf 5973270597) (lf 5973270597)) (node (lf 8121016421) (lf 792710504392294412) (lf 8121016421) (lf 8121016421)) (lf 3506553))) (node (node (node (lf 2483101701) (lf 119856096297012) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952419553286) (lf 1035922479140732972) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 8043744303020015894674) (lf 134699570151436) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007219) (lf 7674638258362913259556) (lf 2007219) (lf 2007219))) (node (node (lf 1433745) (lf 1080987064931844192) (lf 1433745) (lf 1433745)) (node (lf 26941055115281) (lf 1026926274868150324) (lf 26941055115281) (lf 26941055115281)) (node (lf 52232909840411) (lf 1103503967650562116) (lf 52232909840411) (lf 52232909840411)) (lf 3383707)) (node (node (lf 14429905047) (lf 9371765730346996776988) (lf 14429905047) (lf 14429905047)) (node (lf 434205) (lf 9150620988537844842550) (lf 434205) (lf 434205)) (node (lf 123709890961617) (lf 936823494652968968) (lf 123709890961617) (lf 123709890961617)) (lf 3342663)) (node (node (lf 6375596059) (lf 123151745187880) (lf 6375596059) (lf 6375596059)) (node (lf 5973352457) (lf 8634085150467459645526) (lf 5973352457) (lf 5973352457)) (node (lf 8121098281) (lf 7674539170375017906196) (lf 8121098281) (lf 8121098281)) (lf 774704906874748956))) (node (node (node (lf 1105927) (lf 963870384875814966) (lf 1105927) (lf 1105927)) (node (lf 3288670245) (lf 8043645201829859950636) (lf 3288670245) (lf 3288670245)) (node (lf 9003002018649834291348) (lf 1103500665894404116) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800679) (lf 7969885243834116915238) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436088337) (lf 1117021358502264843) (lf 5436088337) (lf 5436088337)) (node (lf 1080969475564880016) (lf 1008923970718318644) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 15101305051) (lf 5534689829625983565832) (lf 15101305051) (lf 15101305051)) (lf 3326223)) (node (node (lf 14563844233) (lf 8855392004271011168284) (lf 14563844233) (lf 14563844233)) (node (lf 13356277955) (lf 8634058116775067467840) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 5534689831825006821388) (lf 15504007363) (lf 15504007363)) (lf 3473755)) (node (node (lf 10805829789) (lf 954868679756480552) (lf 10805829789) (lf 10805829789)) (node (lf 14832722117) (lf 9150639022727563657306) (lf 14832722117) (lf 14832722117)) (node (lf 130857656139978) (lf 7305793440084505690132) (lf 130857656139978) (lf 130857656139978)) (lf 1053928083772227612))) (node (node (node (lf 352267) (lf 963886877550231636) (lf 352267) (lf 352267)) (node (lf 3288703019) (lf 8412679162496524402732) (lf 3288703019) (lf 3288703019)) (node (lf 122609976631495) (lf 1103503965234642976) (lf 122609976631495) (lf 122609976631495)) (node (lf 2039929) (lf 936856486981271620) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 1116978477548240924) (lf 3422724115) (lf 3422724115)) (node (lf 11437260579116744491030) (lf 1117015860944044084) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 69825364451415) (lf 7969669054559328321544) (lf 69825364451415) (lf 69825364451415)) (lf 3391773)) (node (node (lf 10671595675) (lf 8412724189696705167388) (lf 10671595675) (lf 10671595675)) (node (lf 125908377182403) (lf 9150666030031676768320) (lf 125908377182403) (lf 125908377182403)) (node (lf 6912794663) (lf 7969669056758351577100) (lf 6912794663) (lf 6912794663)) (lf 3162479)) (node (node (lf 8265006124671624773776) (lf 1008923970718318632) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7449747535) (lf 9150666049822886068324) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735783) (lf 7305793441184017317910) (lf 140203907735783) (lf 140203907735783)) (lf 119855827861544)))) (node (node (node (node (lf 1335431) (lf 1116987273641295883) (lf 1335431) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 1117021358502264872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107603027) (lf 1103490769484300296) (lf 6107603027) (lf 6107603027)) (node (lf 16175186096) (lf 7305676353091263610912) (lf 16175186096) (lf 16175186096))) (node (node (lf 385041) (lf 1008926172358901850) (lf 385041) (lf 385041)) (node (lf 4228243499) (lf 954863182198259764) (lf 4228243499) (lf 4228243499)) (node (lf 123709622509781) (lf 134703329247300) (lf 123709622509781) (lf 123709622509781)) (node (lf 17114710238) (lf 7969903274725300846660) (lf 17114710238) (lf 17114710238))) (node (node (lf 14295408773) (lf 1026906483658752028) (lf 14295408773) (lf 14295408773)) (node (lf 16711688377) (lf 8265096208204882935862) (lf 16711688377) (lf 16711688377)) (node (lf 53332690018385) (lf 828759097586614280) (lf 53332690018385) (lf 53332690018385)) (lf 3309873)) (node (node (lf 720662262378037388) (lf 94561490010152) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 663623) (lf 9150611997831264501844) (lf 663623) (lf 663623)) (node (lf 925799) (lf 7305793435686459179020) (lf 925799) (lf 925799)) (lf 3416479))) (node (node (node (lf 4630618117) (lf 126452897726516) (lf 4630618117) (lf 4630618117)) (node (lf 819750800901554310) (lf 1144008871808237612) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1531272257522515988) (lf 1103500665357533196) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1859795) (lf 828759099599880230) (lf 1859795) (lf 1859795))) (node (node (lf 1433735) (lf 1035953267681312868) (lf 1433735) (lf 1433735)) (node (lf 91880723694654925561987088) (lf 1116998268757737524) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1558295504352788506) (lf 1103503967784779846) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260681)) (node (node (lf 10805764245) (lf 8265006121918684200988) (lf 10805764245) (lf 10805764245)) (node (lf 96114251527134608588390430) (lf 8043735284817523802176) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1013431976714698912) (lf 7674728314962298044424) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3342673)) (node (node (lf 10805829787) (lf 131948911951912) (lf 10805829787) (lf 10805829787)) (node (lf 58829979639883) (lf 9150611998930776129622) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030076801099) (lf 7305631310497920057364) (lf 61030076801099) (lf 61030076801099)) (lf 819740903148535836))) (node (node (node (lf 581639) (lf 1035927978913873974) (lf 581639) (lf 581639)) (node (lf 10994466657705893576714) (lf 8855301941074556616748) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 48934106488855) (lf 1103473178237517846) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 7969876238833885413418) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456909) (lf 1144050653250650123) (lf 11879456909) (lf 11879456909)) (node (lf 3691405347) (lf 1080981565829988404) (lf 3691405347) (lf 3691405347)) (node (lf 15101305045) (lf 828743704423596040) (lf 15101305045) (lf 15101305045)) (lf 3277077)) (node (node (lf 14564139169) (lf 8265105201110486532124) (lf 14564139169) (lf 14564139169)) (node (lf 13624729795) (lf 8486511185782886891584) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 6124985642184786214924) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 15100813471) (lf 1035933474257109032) (lf 15100813471) (lf 15100813471)) (node (lf 14027366541) (lf 8855464099248444571744) (lf 14027366541) (lf 14027366541)) (node (lf 1957999) (lf 7969885233938512265236) (lf 1957999) (lf 1957999)) (lf 1116978478555529244))) (node (node (node (lf 1400971) (lf 1026937269984591883) (lf 1400971) (lf 1400971)) (node (lf 3288702989) (lf 8412697176895033917484) (lf 3288702989) (lf 3288702989)) (node (lf 8191327264458147414166) (lf 1103490771363348516) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905708437688) (lf 936857586492899398) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14161191059) (lf 7822194192156302082076) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957927) (lf 1117018059967332404) (lf 101717107957927) (lf 101717107957927)) (node (lf 105785658228184424395685918) (lf 7305604282303086018568) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3277089)) (node (node (lf 14698127515) (lf 9150593952646429409308) (lf 14698127515) (lf 14698127515)) (node (lf 125908377182341) (lf 8412679184486756958292) (lf 125908377182341) (lf 125908377182341)) (node (lf 127008828350631) (lf 7305604284502109274124) (lf 127008828350631) (lf 127008828350631)) (lf 3342703)) (node (node (lf 2886000675) (lf 1080983764853276712) (lf 2886000675) (lf 2886000675)) (node (lf 6375989319) (lf 9150666050922397696102) (lf 6375989319) (lf 6375989319)) (node (lf 131407411994799) (lf 7969885235038023893014) (lf 131407411994799) (lf 131407411994799)) (lf 125351036780555))))))
set_option maxRecDepth 524288 in
private def p27451 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e8c355472f8e5e1dfa3afc75f0ef91d763bd875c8dff1dec37f46a18f3a1a82380c79d0e0118be3c5862e8d571e1431740118d560042352c6a500211a8e35180108d431a8400841d1819e01640e84fcb836a0a7c19e4f4180ba3d027a8c0f900b63d427c5c1ab1f153dd60328f749dfb01fc77e4efb80fe3bea341c6470d053b460758ed08ad319242b44eb780ca3ada11fc065047d091e032824684870194121424180ca0902122c065048909c603f827088a3192c228413d80c604f204dc07b0135159e32485668adb19242b6456b8c9215aa22bc64b08ad114e3258452889f192c22744558c961152037c06100dd19fe323867e8d03191c3404bb980fa2ee20c3c07d030d0e4603383909f93199433e4fc786be3b8a766c0471d993ac60328eb083a307440354f8b80ea03d40c581709ed303447b444f9853203541a382be89eb13d438d812f09f21ba4396834089eb13dc27a8f8b06810e4e03383929f8b3d4c3944fc38a2e14647e0c42d09a93efe2f9869e9f7b3d64396c75f0e591cf6397873c8ddb1e6c3764fbb81e6049a7dcc07d038e3d827dbc20104513ed6158860c9f670184023806e8da714740ea40af8da602ba7cac4a70a853d8607680c28dcb3d8404446df8ef61b7a368c059015e0164368878d0dca3e540934fb183723e8a7d7c0770e353eb617a86a69f57030c06f80e9034d0f161aa83c49e830a747a047318e621cee3ce873a9f5301fc15480c29f4f0b3c061471f815e1c7c0944a2581be3e9250eca17143a179c5124fa580ca0aac0614fa1836a01d47d04fa385ea1c2a7d0c0f905ea1c6a7cfc03301113e7635e87129f370ac42c7860c8daf1b5c0574f998d1a0d027cbc05902510f162e083c49f2b0bbc11f46cd8d9a02ba116c22d04693e2e7c580ae8f0f1e7c3c3862e9f270164125803700d53e4635e871c9f1f033c12782970e153e361a382c29e9306a405a80c10d1a17b419f860f06860b5a385c0591eb21d7c3858233001a00147a44f5980b21b043748f589f171b4c395c77b0e553e267a986f08e2b1d7c38a4f87855a18327c2c20305191cde39787369ec33d840574f8384060892367c6cf015d3e06156861c9eff037c16941d19ed607427bec6bd0d8d3dee21084ed09751e0603287809ef3107c21e425f80ee097a7bbc059019e06b40e881271ea61bf27b3c31906211b2e38a875f0d951cfe03d80df050e3d9a356c6ad0e7d3dd6155823e8f030aac3c04f738f4a1d4e3cf87529ee33d4c38947938f2a1e4a36ac6d5015d1d0e3cf87429e5b129c29e47a18f461e847964f3b816a02e479d470f8f361c3a7b7c53109053db60ff857904711c1e3c687069ed71bf435ec78d0d793da602e824f1ed11c6e02d80af0e3e04ba388c7110e360b027b4c03500d51b163ce86c49e7f3cfc1604f67809a026a7adc07700ba07fc7ad82610e0a3d963ce87109ec701747ad4f618d9a1e6c3614f5f819609f416046ad815e1ab436b4f5d8da202ba399c78d0e653d6e0ff82349eb301ac00181269eaf1b1438dc79d0e353d5604080c28d4f1a9c0574f538f1a1b9238fc6e50f1a1b42353c6a70da51aa6354871e8dc31e6c3704f3d80b600dc06786f380d602bc79e86b88dcf1dec37946a78d4e1b9c0934f518366049a381c79b0e051bbe3ce86ee9e9f1be40e94f4d816a0b4a7a5c6e70ef61c227a4c12700d63d1e370879b0d711b6e3ce86da879f02041e74f458d521c2a7a1c7a50edf1e7c3b7422d8e1602bc35486d4844f089c00c822c9e8307fc1194f3f815e1c6479ec79b0d993cee025809a8f03080411f46b18d621e0279cc01b005a089279bc0491d893cd620283e48e4f17dc34d46b58d6a1c9a799c20b041a1912359c43f0e8e19e435987968d6f1adc3d04f31826e0c4a797c10d02c93cb632786928d6f1adc3c786789e571974794c38708cd3c9e32786789e4b081c0174f238e8a10fa790c65b0d253c7e29387430f3e1d8a78ec64b084a128c273811d08a13c6e52d8f19865e28d278bc4050c393c5620f843e9e27136c3444f118cce12a433e47898f1218ba3a2c7950e893c3e331869a9e1b1d043a8c7a30ea13c2e07482d28cfb191c33e46af8d5e1c9417d4f0989763c1e31787550f2a1e22782c4670e821d263d187489e070c9c19482e704e13c062ae86449dff0b4416480c28abb00a4015855c9dfb084415882709df70abc1384ef989ca0de41f24ef789b60f2c1f24ef58a4e1e4c3ca876485f3196c19d82f89de71234778c41d08793bbe102820306553bb623d847702153bae040835f079d3ba67748d4f073e3522774c3b50746351a1c7c1c908f614521c6c067071e19c41c64ee78ef61b9a103c205040e191223fc67108fe3b96033838e9dc7019c1c64ee18cc6199c2894edf8c3a189476ec2ad01853b6e27083ea9db318e431f84809daf070c28a46838cca1a0a76ac4e107dd3b4e05980bd03ed1a1632386849da314d420c4ecf818207da766c06101ca01ba765c2ad0c151216242863b08fd14e629c86889d9314bc3444ec780ce0d5c1c74ec580c2039c0374ec3838614d428b4ec180c20e3a75fc6351d7b13a43444ebb8c6a3ae627086889d6f16147584eb58f461e825dcc109030d2e0e5c18b95091e2ee25c1c49309322e0a759c6550cf110ae214842b005d3ac610482af048d3abe27684210971) (q (ReplayFast.packedGroup 6 0x19e26c6c7730b952106025848909361254441889709be200e21284508fab16c440146118cea04dc188404ba06a1844452804b1166043427186890c96220c24d90648c23012c4598841066e18443ea4d7784d20caa464c5e30b9121862a785d68c23135c0bf8445864e066e31b86888097066c4418499021a4164086804b0336220c24c844520ca229403c80770a4e13ac30887910e861dbc21f862d0b9623243d9c4db0796133a308d02311a6066c441844f89323c9a222d065114a408c469841b085a10fc44b874309e608463b185268337047481a41978cea04dc25184808097065c441804b0926225c78e90348097065c441864b2046234c3d9807100e601dc1d5844f114a184427584f30a46225c02584d9084e1344267805308960d6407d802f07b236546c6820f042208243228d930cea3674430813f05ea35da025c4050f6601c403a807900e601dc272819b088a134426780fb0b5e23041f783c70ace012c465c553005d1846202902311a6193c3088678889f408c469864f00ea01e427790250979066e72f8e9f1b423854227804b033613342158bb904ce3cea308c78f1d6a1a3c2ef86110c3a232a827c4ef09793bde03a80790836109c8274197880a043403c80770932419445281970ec61d0c3b7843f088618b41b58ef6832f043424c9065114a065c8319034a0cb01d403c8735083e3c8e79187549def3bdc830506389ba073424c902311a6193c0bf81a3009619e408687b300e201e403b87910e861dbc21f841b0c5a135419380fd05ce00bc1e690618b9623220cbc4990a52408c46984f3112e13bc45284990c9e065c82fc7910cf11bde3248688832f10b4275810d00ea01cc37b81970faa417626e905b82fe134282cc7630eca1d0c3c9843f0c5219e282bc5530aa200ba82ac4050a4d410e24c843f087a04341b5903b834e0fbc0e684050a5540be21384cea047410c3ab8773204640ec34488c90c9240ba811d02320a722cc2719034a0a301e403b85c89f4f0b1c7d3504f897e2292826c4170a7d412e2fd80c283d707ac0ed80c2a08f04742285043a04622cc81f9043114a3fbc44190231166140c81d807900ee232482385df0b921dc43c9869d0c9a19b43318897119e123c33c5047a08e1a62824c69d208f18c434450458c6a1a22821d023116640fc03a80790e6a12f425f888309d6106c21088970cda127c23e8ec7089d40fe03a807909ae137c4528735110540de1668350a05b09a42ec502380ea01e481b88c920461a2432586370c92210444188c1066e40b43ea8775064e1d640bf87351149408e811807500f240fc3ba875909b6229425e84eb0d3941061668624a07f40dc464902300f201dc2e485df0d3540f62a78568a06f40dc81dc6890c6e210419a8819207309a4192503789d240d63ea8337108140ce1668620a063080c138502f918240b603c8077203940ae19a8840a0531e4c3b850238cda225c33188cf09261934318863d00ea408c45290279ef640968108754a047225c193868902fe13643ea8883083a19e43c88743087e044442050218f2619e280fc417018540762a385ca8e6b107c25f473380ba1cd43998f451eba002411a501b80f20ff4366501980f603740615017802e089280ac4db09a9404e1ab8ee2a0230f3c1ac8ed49fbf03ac7ef4d9785360a9c6cb500f8386403607580c2a01700ec02d80c9200e1e24804c6e10d85401e0c98084a00b0a641a3833ca007192411450018aaa175a7ffc299068e1b54396833c9ffb13245dc4ffb898614bc28b85151ff319b434d46fb810a1bec0e94ff783720bd40934ff586ae11ec771471184ea07f43884315853a07fc17a831489ff116427f4ff38a6e1a227f8c4e51fdf192c3444fed80f606927f5c4e70d113fa61b183610c893f9e27083e49fcb11740944f719ee2098a18ac31504c53f8e156869a9fc3153c2b345db8be6176a7efc53503ed3f76170832a9fb7074c04386fb8d8a1bea7ecc35b07013f5e2a785dc9fab1b743634f6b9ed6074a7e9c03300d53f4601682289f9f04a47a582389f9b191c3444fbb82523e8637086d89f3f118c0974f4f8d9a3d3a7cbc43b02293e3e77782248dbf1b7c3524f8d86ae0e4a7b6c4590ade0e4a18ac3150e251c4614a871104c11d3e3a7862e9eb703e40d586ed8d861bb40b847a3810a1e8c3634f4986ae0e021aec4e103ed0d6e1ae835b0c893cf60358f471ea11e8e35e806a8f3f1d9c29343158e0e3d02186c30d0c7a0c52368c0650da113d60de84f48f3b100c7a446e580e61b92116c05d04591e6e0d68f3c88ff11fc240479585323e321e2c07907891e361518fa08f17017c7b64789835a3eea3c2c0671ec11e0e0d68f968eff06b47c7477d80e63e7a3bdc29d1eb501ae02c806a82e301d40b8423380ba08ca044c0730111022e039808a84c301dc130417380ea05ca0bac07502e902160398084878701e41e1438980be0e2211cc05d047108d602e8234846f017411b412f80b604ba094c05b025104ae02d812a825b016c096412780b6049a1e0c0790781021e039808684c701dc13147778f2a1e223a6c7950e991c963ca87248ed71e543b546f78f3e1bda351c78d0d451b763c686dc8d9b1e6c36647698f361dda39cc79b0e711d9e3b487668eb31da43ac474f8ed21d3a3a3c7690e8d1dce3c187728d57) (ReplayFast.packedGroup 6 0x2f4333885e8d0320fc43980651cba018c701886710de1a0418e82530fda0bd474c4873907e219c439806300ce38040328df110de15dc1298fc9100121ce032806710ce117c72c883f10de1a0418e88730fda0bd474b48958cc619f2439c06500ce094c72c486f80ce018c0308d5319f2117c6a548678d020c7c031883f00ce1214434832f10591a0641f886700c6019c24280651d1a3a0c6fa8e5108be1a04332866910af225442b822f0fe921ae216848290cf02f4340909d10bf198c28c485b8aee15d4756483f9a2212240338065095e12a441f831f0cf60c74876886f10b643c42c8885f0bbe2274447865b21f9217e330806700ca16442ef885f10e60cbc428485fa1fa21ac197883890b7019c032885b10ae219c42f86590b22149c2ef8ef70ec121be2b790f2907f12a42578489114a42ec41f8e3710bd20fe68890bb017a12a428c848921fe20fc739886f0cbe0e1c880486f90de0cec468483f817a3444254851921fe12bc244867f0c9a19948808387116222042938763069e1d0c0f288d30fa6044441f5101913a223c44a85270ec23ad42b9868ea1ff019c74150fd8d1e43ee3cf87a8a1f313740bf81a0a1ef019c03285f70b2143d61ee86889c8713743444e35849e092c71a4d118cc619fc25484af0cc6122405f80b300ce0194030831f063a43b468890f30b2217dc20c82d71a32096c72150f38b4e22c4440889510be107433085270ec61d943a1874d087a0e642334d11a1da3444878822f1c6f216c42b90e910a9344605f80b300ce01940308013003e164487785f70452106416b824d1c6e096c68850f190de0cbc41f50ef80ce019487550ed80ce01943fc87f50fe6107429387630eca1d0c3a68ef31e560dbc40087fd21d715342c7474f8cba1d3c79550e9883a3cac29387490ec140160d79004a1cf0b8419350e583f60a9411a50e381ea063c0b950e18cde1a6a86fcf33047d437675e809aa1b712dc0ba4f99837a0a9c7cc50ad836603e4097477b80b606ec36a471781ba066404d42bd86ce191215dc29d04710ae60dc812e856f036c037426180f217040ff8261045a08d43bd870d05761cbc2f54261856e098438b8f650e5e1b3c15e85ea856f0ae415b90ad0bd543660fa84130a7d406680c9010a1af1dcc3ab50d586320d3a869c06300c207cc0b250d18bee19ac34c50cf89c614fa866c66f0d39432627790c90c5a18a4865c5c51e861a3a864c4ef207e430a863c54d0acd431633a847ca18713bc25c50c18bc215242e250bf81320a3285ecd131c8e0e6c72447278cd61c9a85dc6650cfd42ae27090aaa17318bc3a3843ca16f13a41f54db98be2187a6d8cdb91b6206346b250b580f6005403f802504520a3a859c07b00fe0a32858c07b00fe0b3414650a980f601f4854449f89be127c40150af87fa17b4856c75f0da942ae040807b08220faa854c4e303da068a853c6670cf94296040807d09b2109c26a50a3802a00941124799a0060a3a35ac08100fe176a17dc65505f51abe35787a685f70bec33c86b50f31428627784ba9f83020403e8fc0a13f07941a7509d8cce1a0284dc1930316360284cc7770f4d425e33384a90d01425615782090481424e155908ca1233abc24984ed0ea61d8c294508f80ee0a5436a508d84020902845c0e906920b4a844c0f90e3d225e1e784db112d421e03c83fb0d99421615181bd1eb9354629085251aa1420e841851f0a4a38ba841cea50a4638b2840c0e90386030a83fc2a90bae09c23d0c7a10f1d41f620f84ba8c57018c315505b885a416a83dc5470ac541e67b984ba8c57019c24242fd81d603746b742f785ee18ac17e46cb83fe0214365825ea0ef161412350758dce1b240434f9780823e5a839c5d91dd541c607980f91ab11c7e02d871e9f3b3e7412f506f83fe097a836c055005d41ae2ab90698ce61912833c1c5020204f2831c46d0721418629387630e860e6422150598b8e414e12e8324a07f1d643d487570ee6178c2e2903b8c4e1a3a81ac2e1064940ae2748099034d3cee79d9023a04627042d68afea04716dc2d489b89e772c444df85b115f93bde75a868e9c2b0c7c70a4e9f863e12bc3424e1589621a12469c41d091610fa467c52911831d9c3d448b38962138c29e48a58cd219fa44bc42d09a1012e81a804b1181220e31f856680973854452804b119e220c25888b29107408c46984890096233c03a807909de413c3aa87530e8a1d343b18527095e12a44418897083e3bcc32c839508cd385602588cf09ba3f326c9c35f1dc923066c988c109ca220a6c9c04b1f9a233a460d05300ea01e446087351b2523064608d9389b62292460c7550e8a125c02588cf083e10f41b5836f1182159c31c867c908313bc29447d589b2109c228404b80961f5446044c189ee130240cc41d0e8610f2025c8410f221d4c02588b3207e1bda025cd9306d601e442087910ea601d40258e1511061cd445284990f2e1d9c26d902b103240d404c903a9b2701e442087910ea601d40258e1511061cd445284990f1e3ad43b787432046234c03b843d083618b483084db0c9e153c1e584cf1b26175a72fc5df0d1d385681188d300ea01e477b904f114a13641bc84549083408c469864f108222cc6cec49d0cf1365609b8675090d114e21284529b27177c275868e9083408c469864f1082))) (q (q (ReplayFast.packedGroup 6 0x19c344886719ae0e9c65e83b1195d16462c88731874e019c0308ee88b23217c275862b00ce018c0308d051a923544679845d111d047639883a7023914ce0ff822c823b14cc08e85910e62019c6758cfb076e339473f4cfb80ce33947404ceb823a16443988ceb00ce14bc67d8cbd0d11353614e8f6299f70eec3984ced892a12344434ceb80ce0eec75547318b220474299873119b6339627081510a85336e03380611a4e34b41ce8d2a90d730943444731823a1644398886b1d92335e0338061184a307c1cb8c1c90df336c6a4486b823a16443988ec910cf0084009864b0c920e02398c06100ce352c1d18d528b23164429980610e62056469747318a6604742c880610a5a056460d86888b230474299859107360eb41b580670e6214c4435473180ce1cc22c8c11d0a66019c01080130b2214c42968159095a219c4378e76910338941d08e228b23019c2c8886b82b23a0a2c8c3a10b2214dc256886b02b239ea435c0210026219e37b83808b230564745411d8b221a0445c8cd7023a219c2c8853311021a04030886b02b233761cc8d2490d722e4225886b0965220634080670042004c0ac90ed089612cc74c83808e63056484e411d823a219c2c886811172018443e849b11021cc466dc3991a811cc62c88681117221f424d80611102354c43380671dd20184059841907a2353403280611a361cc42bb88b091030e9c433486b8b4621aa433c5910a66219c08e84050d0222e4033806110fa126c440806700c2056484448678b221a0445c853300ce018408e887d0936219c0ac84b302a6366469348678d0222e44338cd78b4622c208ec5910a660474629c7cd066e20e245fc2f51d2522066a4885f87720eec754453380ce01842998ce310be0ee46ee485f8b2214cc030806719c6378405e80b30776377c2988681117210642d185af116222b472c8e990a3114ce1d3885f0a661a04252c667094a19f2299c85f00c2019466e8ceb0b2214cc45c857710d716bc4588e99115914ce03180610a66129c0b245338a6614d4431cce9073a339a42fc06119d6018c66b8cdf0b22217c66d815f19d20e7422f8ce70a6a223a42fc06119d6018c0e6816510be14c4431485f80c233ac2c880bd0d021ec444785190a2a12cc1c3842709b222c422a885f10c721ac673485f8d16018c0308cd7035a019466e80b300ae106430785f707a20f7c6768ce519920a9406490ae8b2302f405980610a3a101c2c8868110be218c6738ceb19d2106445f84b30a2a1394213845507a20de44408ce4917f0184674806519ba33ac0338ce30042004c251846f073215dc670838121de43fa440c06100ca33740338ce30e6215dc45f88cc90c7217c28e859100ce01844408d2702b2352242fc51d0d02164405e806700ca018c0308489093a125c2488c53110e2264466848519f6217c28b86750faa218c4408d17045e2012440c6811be62202830c3991a7d350e1cc8d42910344042c884070d0202cc032806102b2353c6a98d1b08320e642bb8d4107a2353439888cd20c222fc1bc8880a20301842c884071a5a019468986810042004c1cc85771a4a112c25983811d3243fe8308880a1fb15342b448bf8b4616bc45f50f7803a004c27284e9024143ce31f863909051cee39d8704a1e30a8c7d14df3893a125c443811d10960cdc3ef4c53893a125c2488899110e19c442f4867817a02cc0338eab1d52106472c85190ce2219a2c8c5911be6101c03383a707760ecc0ac8cbd1d3a43d4754444d889a1a222c8c3a70b211cc61aa83f9017a15bc72c85190a2e116425a87310711164620380671bba314c1d990f51bad16362c886390b19200e27288029be7019c6f983a71ba137ce6f98153080e019c8788ca71d023a241cd90f51cf143c60338407074a0ec473f8ca121ea39d26f9c06300c205ac6f9868100ce12cc22590ed87660e9c73a509d9cfe0e6c73b4df3880e0e9c6ccc45900ce018c73f8df31c46033c84e8e0f01f21e0c77386bf21da01ac01980391b320f7c73a50ed80ce01941298e48a13b019c6508e0100ce3284789440780ce01841cf840721130ee46934d1183263442704d0891c12063c6c450898326062c6bf4fd58dc2049a756c3e30d113a6633890ee9d2f193c347440d8796175a203c3b9073e1a040338061080e122424e84970a4a124444c88871a0a13940a88802880f0e7c03080671a963a5c0328d1700c633cc203840d00ae35240ac815f19c6341407981ad1d321a9c17a8d349d33019403380611a2e0a8c69a4e9780c2019c60f807900ea351467f84cb1c01397604c83ee9cb319ac87b47318e620f0271bc3550781380e0d990889c0302f400e8df19d7a061a67dc66d10bd336626c8688999f333466d8cc9031a3362666cccd199e063c67d4ccd8326062c6664d11810e3f5408a4d0b80ce01841cf8d2690d7019c030839f19c51fb6033806300c20e7c67946818d0221ac05e87ed0952229428a4cf98ff2169c45848a58c8e3c4a3a7c5490e9d2276331867e90e71074795486f87420eb473a431b8cd20c6c33f486b80ce01841cf83b91a951fb63f6886b0d02019c0308d5307423aaa435c3b50d0120fe10d8d0a8d0320fc34087ed8fda19f23fac497091a223a3f9c491092e1fd442f87f290cf02f403380630a3221ac28b485f80ce018c21284828fdb) (ReplayFast.packedGroup 6 0x219c1a9429d8082047403384090b22388414e806709e10a760338d89018e018c6f480f300ca387401a80bf0166389c0dc82a305ea3fdc7d186e904961cb470b833d06860b4c13982811c3e01940338e1d03fe0a74063825f0e261af4129806a8b2304740338063081237a407980651c3a01047b486b90dc23fdc71344f187720ecc71883df1c511026020806700c6102435086cb09e206b41dc8dfc89e3010408e80cf006a019c03280630d5a39546fe8e6b01e63da412782970d723494370851d0f06164475487ad09e11b2e35686cb0d421024020811d00ce01940318e551bfa03cc36c8343117e3dda36cc10d017e02cc81582d28d971a84204811d021a018c0308165008204741dc87ab00ce019472a86cb05463a4a365c06300ce37f40328e55019e00d4009801f09e23e4c71d822504e60a1c1408da70d963982278c1ad01e6033c01a80570d721aec35f86e10d9a1b6c37f8783022a074c22c84390a3a13c434084b28d431024020811d019e02cc033806500c6004c0c481930d5a39546fe8da7035a026c13986a10e7e0a0c71d8e611f2607ec14e8f9c8d43018c0338dfd00ca395473586a1049e3e8c74946ad87720102352c4db07d51a860338297054639a2203c4070f991026020811d019e00d405e8067003a1024350868909d2136c1ee81871c120ecc03380631b3e37dc7098f5b110d1a86086806700c61924343886718ca32bc61d81a701e6064c688836f0f9d102603383df07c21a241a9c3b3195d0106400806100ce018c679811d1a4e1ab436c8d05035a03cc0948f530dfa1ba43548ee70dc601046a380d7080e074c0c4819306a6334a203c523080d0d4e06b806100ce018c67981ad01e604a437486a91dce019468b80b300ae004c04d827306a6347446882830816102469187b1052e02ba1a9c06100ce018c67981ad01e604a43718f6500ca345c14e906e808301840338d050166106430786a506a600ec0208cd307be34ea1a9c6c500c2019c0318cf301e6019468b8057110e334c1ef8d3b07aa23446a28d1d06a61a82468c0b30026026c139806500ce018468b88d10506343c6918249052e035416048878326221a468c0b300260a1404d46a58d8a0184033806319e6341407980651a2e043405f80570026007c0c4902b119a334c1ef83d51a76351402083530d4201e43528d1d03f609c46878fe104551a8603b81ff0d41233601d88878192021a36cc06700c21b640af8d488fab19d418b46d9817a02cc36c84970936221c46687d509c207dc18f88b8919b018403184891e5d221e27487d580ce018460f86888db30184033810d0faa1b646698c1f0d12019c03083e107c6351c1d48d3a8db30184033806319e603cc36c8cff03663eec45b46d980760184033806319e603cc0328d17017a00740c38189022a1b643708ff71a691f56244806700c61f5443b848509d61404340887d90fa127444348b78076063c08a48ad8dba1bc2356c6ad100301840338c1f1d711ff60c98fda8ff300ec0648d108fef018403181648d5b1fe435680b3083201840338d2700c633cc2c88d4908b21fdc25988ad100a16bc2d187fd100222c61bc90c6915b019c03080651a2e16ec2d38251119a348c30d858c8fef019c03080b30832018c67985911a92019468b8c1f0d0219ec25784eb09da13cc45690ef0fee169c12888d11a46186c34c47f79e261fda456c06500ce018468b80210026007c1c082291a76343c12685610ff91fe608e806100ce349c08688b1115a16cc3fc48b180ce01840318cf30b22352422c88b10966220e272837911061152458c67b116d1ab603080671a4e018c67985911a92057c68280210026351c3568523116219ec2578dd1070222de8778cf8916301840338d471a4e018c67985911a92057c68286ad0a4622e42dd87f88d5b019c0308459017a352c34084070a3222e42da88b70b463964458459188ba124424a86811171047603380610b2204743568d5119c205646714ce180c20e646704d518d5a047403380611aa1374603380611b3334b469d83ab1a8d33860ac8ce09aa333746934d2d873e4182678c39919e11dfe17a877e9a4b3dac0354ced8ce2121a356c3b30d59339e13e80888d5b0e9c08e859100ce39d40ac8dd6823b04742c881590d5a33b41d3806110ce43d467346ad873e33b2207c6ad081d33b60338cd719da377403380610772338a676c11d02b2164266bc3dd113d047608e889f90ce1a2208ec8670b22047403384e107ba136c1eb8e0119da335c6e88e7f1cfa383c25b8153113e148c7114ced80c2219c26d8e0107ae0f742708d2b19be34a467e84b702a6227c2918d0099af004c2c8844909d20f7400e83a10242374a431c63d090d164666b859110c633b41ee806700c2349469383b11ce934961d283971a4933b6431859119ae019c0308d2d1d020f741cd8e7890c7335c270886299b7194c33c48638b22335c08e84eb0c56018c03083dd09ca13a466d8ced10c6059418f8ed299db019c0308ce91bbe0e6c6ec4cdba1ee335a431c7f519da21da2c8c11d09d6019c66d88631aa205442c84d5182a2150267dc6b900d533ae1d183af1a75218e033886319d6377c1db8ddc99d70e941d08de290c7019c030886319c5336e0338cdb19d60e941d08e8899d73a041db8e7e99cb0ecc1dd8e9c99af)) (q (ReplayFast.packedGroup 6 0xef41398d9f18a6346c01780c501da039c20a82911a4a08540288c4f18aa3cea6cfc6490c8e099c0c281bd0e62136c1e3825d01020ef41f78c531a3600bc02a8291059e3cec4bd833712ee23bc10d8c589b2f0cdc4aa4d8985520b5a6a8c62d0b95352e11482909273352c19b832f1271352e48b8333155d35266a48333123e16ac4924d49957a16ac55b482592460ccc55d47c18f8220926a1cab70b5e2afa69ec2b10c3d215634f869d0cd6215262dc6630d3903ee07d8120988f06fc0fb41bd8e62136c1e3825d01020ef4139818504ce1a2432386310c921a740098d1b005e031462380ed01d60f4407384150522349410a80511e76313c62a81bd18b6064c6a54c5b98e20ecc60841bd986e302c6208c431866365c0de805904b6350a62ac11118aa34f462cc5470b961dc43b5836f0ac5313e62c8c4f181a316c62581bd00b2096c1538d438806184c79f4c478c92191c1f7805300aa012414880e9059e3cec6968c471a8635246a5c8e912b216dc4ab4d49832631cc1dc8c109a87191c0888d331a7b192432387ed130d34ce2d785ab133131563248647130a16bc4ca4c4798b231542918c469a5b30f46208523185d1cc626d83c701020f641ea809701261cc46298d1a92f70cdc4bd4d1b84ca060c06147318e6202040c28267005e1f163e2833710511cc6141818502421cc23e0c337065e1f02398c0810d12346c3984d27865e0cdc4a2473181021cc2692c2b10c11346e1a881bf04ca343e00980c28e63191c1338183005e07dc398851f1a36330228fc4891a1e147c29290830876370a687cd0f1d4614847154d1d8932122c5704d1b98ea148c6614d118b6226ba687c43b1bca14846e048258f760ccc41246fb81921bea02bc0c900ad342e02e90849a07071c7fd486b81d221aa45bc0f5116d339e01e8ce699f30e9c6964ce5874e3392678c5e3219133be0db90da9167079c4594ce38076401a260c4210981338614f825e8f2b03543ca43c587f20f123c5c2a10f1521de10588768f5b071c3d6462b838e18aa443c03b110d33762748e5c99af0acc83b4cd586763c82669c4dd20b51e260e18fde8efb016c3c442b7818e1df2021c043056d334618f9096999b071c7fe45d18ba23bf2665c2b101853196236901291a318f419248b9866e22e2466c1f30a7922fe19b87d891730cd43dc489f840208fa44cc2e1061d224e8128eae911f19ac34d487d8556091243bc2ff048521ae1a481f690d30804121485fa05219e242bc6410b1d13e613a84f890ab0ac42e98606857707fc15d483f80a20482400c337067228f23fecdd91c5a37e48058da08fef16ac3f647f58ce615342c447f39dd20e9c42f47ed8b7216d450847a380661e8a3e9cf4b02591f362ac802e8f63082477d47a3818e1e8a3d6c4cb0a2d1b2e36587ad11f6086c48347ad842e086448f46cb91c223c410e88e28813138c34444078402091a14ec26905150476155824081373e240ba4041809e026a009c041002604741d3806300c20e8c67b411d80c601840098409008204741d3815f19dd047602083a7023a004c03180610d96332c0c981cd053a010408686d9080e33d43d683dd19e11eb60308063181e1a2236cc4e9034d1b2e030801300c60104365806100c60f7c678429d80820e9c14e806300c2004c6078ff2853b018c0098061053a1b2e3f68cf48d6f139422a44f18c6a18c424343838c923ae2118c6b70d1d015e01d87fc8027010408e840900260a74278839f02be019403080570706335c68c8d07007601cc07981ad019208c4443438399ae0e0a340c531070b12d428a438380c233541f1889e84631b1c3628f53070a04a40568383046118ae265818689e30a74009840902be0474079804100ca018402b84f10c561a0436586d9035a0f541cc8d151a42334414b80d50326233436283848e63019c03186350c9618c437ec48709651b6603083991a051b2e0208013053a18ac34084f10812057c08e80f300ca018402b86cb07f20e6468a8d031a4234cc14b81ad01aa3eb2365c061073234f2356c1ad01aa1c7a350c2250ad51a06340807900c20f841ea8c210d111a060398061073233421c2c6e3070a1b3a315c29d1ba10e161c2812889e30a740098409008204746e8815f00ce019403084f10c56186c2c68d430d023c4c70084e907c233342b987d28d03018427886888c5702cc7f9841889e30e6460e435d88b21e0a009c041074e0104398811d06ba010422f8409021a13c4009853521a6079c315886906661f1a009c06500c2004c00f86810fea223c43b849d09ca114444c84570c760c747e48379105a08a43f98857107e224a340c06700c6121440184eb0d0221f424b849b117113c608687f686bb0474086806300c205940308c2500ca346c204811d06ba34e434482f50632079427288550f7e0444411435d80c20d74435440980c20a742048d0b1a551026020806108120a7466e440980c20a7460d90f4846300ec03980f3035a221c06486c70d863d4c35186cd0462049a14ec3a70083019c020829d21da0104033829d19420ee487a8e7e853b0a74020806708121a8427883bb1cd913c63508041077613c2350c15f053913c6068806700ca018c6ff8e571d2a093c14b8fb088131024278459187660ee474d44f186921a241aec0bd016613a41ae440980ce) (ReplayFast.packedGroup 6 0x254a175c2eb066e126c4c588c90c9e217a175c631066e25cc4c4899d083e23242f18771198e1d1427b896508fa122421f82eb18b124ce4c28933066e255a499c25d066e266c4c389710c9e151c20f85cb0ee21dd43bb875905b61cd4499816f21cd261619b89988d67365c75d89850d65264e19b89948d6730145ea89931806193c20f86b30912123c23e8bc2832324fc6f2819112f72b3c56885a91591064675d8df71bc63aec0c8897b1c4e23243ba87591a921cd2713c5a9160125ee2d48ae483232bb458a841f11921dc43ba87450eb21cd425c819109ee10fc4bd8ae09bef2bac589892515fa107c2a385cb0ee21dd43a287590e6a12e40c884f7087e2b7c4bdc48908f924fe6fb897b127e0cdc70fce1f12a124fe49f833712fe25dc2d4897c927f24fc19b8e251c4e33c44c5c5a91315389e2d4896a9c4b25cc678899c927f0cdc4cd893f130d25ee6cb897b1c4a261619b89950b522612712cc0517aa264c6018e23989e107c24c8f229bef37946fb8ac517432e845694df79bee2bbc57b85a915e937de6fb8e010b522b946788b009c431cd40c8843e9c032bb46788b149bef2bac5898afd1b1b36346274de5961a2bec2d48b0a9bc7249c6ecc5a9123d352e4a587c69a9305bc1934bcf8a9a2fca5c4c337130d2b9e16b8d4a955716845734991865e2d1a4b7c16f0eee256e16c8326926f0c7c33f485b8cae179434745c98c8e1a242708c5b04ce0994775825d077a216c18d8aab0b9225bc19b895b1316266c4c88975126e151c860841f05b6197c6e84aab863635222e4caab1bca17243ba875917122b145d0cacf19e22b1a5c4cb8915e216645774b89989e2b94573859515d52aae5898b010b2a2c224cbc337131525be4cb896f066e38044a74997866e25dc47785ad12f925be4b78cf1066e25ac2ca896c92df24fc5e78bed189e435c2e6493f8a8e172c19b87751bb225c242dc6470d120f5c2708c5b04ce099477583bd0636352418d8aab048e25ec4cb893f174a2e245d084ef0816216c72d493f927e0c7c3428153069d24fe4cb893f066e25bc4c284ef08160dbc7514aab95e62c2c5878acd15d2107c27790c30eb21ea418d8aab0cb61a3c2f28b031a9308fc2c64d2781da0b5a28fc1bd05f6191c34484e107b6147a5f9c6650b1124fe5f98ba517aa264c6fb451f9bc60f3c00d835906ce099c1328eeb04ba0ef42b3822905220b5c05a851f104a24fc6a448259a4e209249ec3371279251e19b832f128d264e4c98111174924f6197893c92970cdc197894a9bc70f3c0108de305963ea418f81dd069d265e19b89969c3f253c4ad8e0199e2255a5bdc4ef09e62dea6f2c5e30bce2c126f1c31f069937663ac8c4f883e430a28fc4a90a3d24ae01782e910c710c4322451f8cce11f43218bb9064d0bee0de8dd301020f3c010836706b2378c6278283059e0a047d38de50ad611141e98dd905f60ef419390e70c7a1a74693832f12550bee1e7802b003604841ac836500423bac04083bd064e439c16c863d0d3a0bec0e688630a3d0bee0e5812305f524fe197893f1c02151c2e583370eea24f449d87591d5d380619b89409bb30f3c1b38c5b1dd6099c132832721ce18f411f8f9b0c39313e0de83cf06b20d9c2b38267037a0f3c00d8229189d218e13280c30382218c1934d438c7a0c9a627cde31bb20a42495cc4f05b60cdc4954c4f989e24e419b893d1292252c4a0841f0c9e151c78390c28a3f1cc46a183331236249c848891885f724e46a182fb0a3e0ccc48e42fb8f8e0ccc493891306760bea6f1c1bd079e0d641b38dd304ba05bc1918de3050215ac7098de99bd215ac1978e009c2f0a9c3724de9877a385c6f48333124e387648f85b111c5385e4de8afb0b622c32709c3cf06ce0d943238c5b1f9a19141e986651f6a187249fc337127d378e0de83cf06b20d9c1338de30522159c6fc4e01866e25246ffc5af128137e66f983ce8ec31d443b04df789de0dbc6ed4df3803608a26f4cddf155d379620890109bc706f41e7802b030e06fc0b7835906ce374c12e83bd050a0f541ed856b1bba412429f8d271bc30cdc1978c4f127a252c4a08d8d209d377612e88251272377c199891b1bba247a6efcab3156e377639a8d8d8a8e36343ab4dd3859a0f3c0158dd3088a0f4c3124dd987b611126ebc637064d374e0c381bf06a106f656081bc98ab07948154ac189b620ee0bf8ebf09a11e863d086788b9b15242f385cc905b193c35947e5840615aa3efc11111a51f6e1b78ef2837b06f43ebc4db208a13423e7c92506662af23e3c92906662b023e2c37d044615aa0dec4cd03791efe4cc8111175113361e38081099a1f04133818509b620ea266c4db0d1218c434e8323105a133412e8081077a436468d806300ca019c18b848718aa192432387c5066e1f5c3e787e50fb61f7c3e387bf0a8e2324327841d05b637463bb877098ab10440f9853e90a306fc061482d899a136c1e3825d01020ef40c282670d1218c434e882d1077346c0178413012614fc1f780e918a920b632486310c8e018c033883b1086212c4148851090e151c327882d0b96123c42f4da7882a0b3c6cfc3ef18ab01541484c538e62313e19b832f127d1cc648e8333156906f60de84db0d1218c434e8731158e0cdc4a847318c92191c1338185037a1cc41e3825d0102)))) (q (q (q (ReplayFast.packedGroup 6 0x2eda266c0210999172604b828c899b136c220c689032318dc1924021804226142668191004225ec2e686270882266a266c191174200820c8cac10043064412e8081077a09942e484e11f9a133401087d70f560f5420884130186215430487c709c201cc75c81e1188230dc621853d0d1a122442987af11151f5e1c185c88f571eac2e484e108891eae2e484cd00421384132853f037e4062266c4cd0fad17262e486490f560f4c34447af91561f9c08890648f571ebc1eb87ab0b921f661e783670acd1ebe2e487ab079e0d9c1ac8b548b9317243d783d308891ebe3d585c9079e1ebc00d83d507a60f440c880730d1201bc61c876d8766302a2e4c5c90f563bac0c887d900ea01cc1ed83d71afe36041ca8d7c8b9317243d5826704ca1db43d78875110a0f6c573488584ba0ef434488550c8e24fa43ac7ab13fa21d41ed85c90f561db4191802104ce064403a8081005e22141408e1306ce0f5c12e8de8910b099c6fc829090eb1eac3ecc5c9032201d412e83bd1f9a41246ee8de1116a229c46c87d9110a235c0888e228f5f02d450345c98f560ef412e8dd310aa24fc13286090b911eae3eb818509b60f1c133819100e602043d783d50d1218c46208c370d3a1eac3e0802f1a36369c07580ed1a4a30bc6198c43068e1a3443a47ab81021eac68d80eb01da0d423d7c7d7030a136c1e38267032202043d787c1005e346c04b83ef00aa0a44074868900e634b462947af8fae061426d83c704ce064404087ab005e346c04b82cb1b3d1eae3d783370f552d5e2dd85a31415217e33885928d67217c3594b558ad60a141f74a07830e27f601583ce93b313cc5d7476d80360f3a108c753042106f60f28350832306440de897b1aa2173431384410b6a1db24cdc76d065e16a45a1476d865e2d22220c6270b9a1db44bd826504ba21544c2809900420ef44fe8441203a266c4648b5693370ef480e84e9140e2764327899b0912079c5b949fd93160cbc2d48b5493d70cbc5aa498b865e2d62313c5cd0eda099404c802104ba0ef442a8de50c4e262c4f589fd19e216dc4f649fd8b6e27d24f5c5bb13e1262e5c585b713d5189e04c80211bca0ef44c584410b96189c24d809909d2266a4c5c5b501320ef45ed8bcb0c9e12644c5867893b32f7c4b78bf88b9b1db44bd8265013213a401085cd13b20cbc7e68b4a93b313a41de88551f9a37945d58ba9171a33c45cb45cd930a17343b6897b04ca09741de89fd13b211046ef88c9065e40745b34b57865e2daa503c32f16f127661978b5916aa16b44ec49fd84ca09741de8c5b16b611042e5854713230cbc5b445cd8eda099404c84e9004209741de88551f9a37944c889fd0882281c4648be90b9a043462a4a07877a2fac24b81e5083e0264274902b034604340b7843f1e1a1cd24fecbd90b7228024c8c4e91f9a0ef44c884410b96151c5fb88c917f526462748fcd17a223565ec85ad14010bb616d82ec8edb25ec46a89fd132225ec46a89fd04ca0264274802101020ef4503885516ae2d840f381a30eda433a5abc96f16e9281e4bd88d516ae27f6132885513fa16d45d249fd813200846f283bd13fa2f545f285b7140d2f564b78c050b6e28824fecbd50b6e27f25b9c4e90102068c3b6854091ab25ec274885517ae23547e68ba691ab099427488d51f9a2dca5b0c32f16c12dd61978b7491ab107c04c84e9077a3f3446a8c071bca2f9c2778c4f0eaa1d4c3a28763092e331a5ebc4e91f9a2f5a5b9c32f16e5378e1978b428a77104429d499b883e266a6efc32f0b96151c5b5402180420f3a5adc32f16b535460de8ba10321331e294843f039a04348154b57865e2d5a3b6c4130ed925ee4c2897a93171e444c5876f1aa125ee132825d077a2e846f18cc71b2e377c700844112f538062e585471602232457e4d9789d23f32220c41f013213a404083bd0ee21dd43a287590e6a05bc0d2810d08820dac66e83cf0042365a6fbc65b06761a42663c4e915f62c2c7e68cc69bcb13a404081ed21b21db40d14de3974221526efcae515da37662d48aea9b2f068c0758d8d83ae030a663c5a916192e861328ba098b32bfc58a8d8d15ed2f0e2d889b4974313a404083cf00420d6466e841501861a240bb8dd6933719e43c887430ea610fc39a810d02de06924c5c4e90f221e5c3a187672085261627486f692df107c2748c4f0eaa1d4c3a287632085255662784ef12a71d643d4868e8edb05dc061451f8e8e1db217dc66b0b2506460de83bd05f6147c0c8864910aa254c75c896f066e387c4aa496f958a2e84566495392a619242da896e92fb24841998ab892df25bc19b89951c4a3ae44bf496f961a380475c8af692a719244b78953066e266c4b8864f093640843aa8c4f1d7225f24a9ceb912a525be4c28b1092af18fc31c847c8b9b107c62787550eae1d143b984410b9a0dac8638bfe92a72c4c57a8aeb128f12642778c4f083e1d543a987450ec610f41d585269273071408081869267107c3b887750e8a1d6471041918a3e0bec13281bd1dd60ef442a860903211f1e41282eb0f8e217c19b832f0b52250242fc337065e25223e3c9390f8e23243b886b30c9e217c1998dd890bf2adc5598ddf0a8e107c4b746b3924e0ccc55f42eb928e1f3a0c8c25d127e138475d86890c6e18c40c886b312660bac19b89590b52) (ReplayFast.packedGroup 6 0x1d5242ac8550f5d24fe197893e9ba70cd453949d989de27626d3c21d043626926cfc2ab0c3d36066198abe9aff19cc2ac86449aa3087410d89a896d32da41998988931f0cdc4c74d2d89ee13bc5dd49fd93fa28da494ca3f067224a2688c7b10649164e31f863b0b25314e272809506f60fba5dacff10041164e11d8592974b0ed41d783a31d352e863208324924f12545da48019002249a5bac33716e92cfe10c89c292130cd44844ab58ce21912485c21714051c5e3258cd88d431364213844f80aa014422a40218e2e113c566802114d9113e01086a1089e3bac4858fcd07a62ad45ec83cf005a0d9c6294ab59f9a0f4c30e860d079e00ac69646a1889e2ad459f8ba10d411f963f28270967f2ad438b844f174a2e845a6844f1742242c7758b3f079e00b401583671a5a34441e9819b175d34b606082b1064a0ca431b8df09a231834629c271206a18947ba8baf0c7a163a59fc44f17421c5c775861d07a60f3c34483670c6e18c419287b1167d2ebe1388324967f164c59f4ba19ba60b345d04b4d866a29c259fc33514d2165c5354ab58e2e113c59f8baf16962ad438b90d1168a165c5a14b3f8e2e113c1de8c5307062ebc59f8b4d168213bc688896f168934462a6856706ea0f3a5d7c32f175d314e38b8baf18a60cbc5a587170b62275a629c7171bc62eba449c49311252ebe2278ab5174b1c5c5688b618b5e2b224b7cb611e8625ba55dcabb1471242e227890a926710745d948d9926623625aac21d0436268a46cc8d91749242e010890a92670cbc19b8bae920f0cdc483490b8d3e1ebc2fd8b55079d1c5e227871700420f3c016890b0bf609c43d7490b8d3e1c5a445c33712111dd611f85928e2f24cc38b86470eea008475e890a8e2f222c22780210e2d222e499844f0042222a3f2c5530fc92a6658185a51379222e1de8a991502314c4458d1117cd222e68d864f189e13bc24c87590ea61ea43b1868f1116149a629cc531501346e19a8a8895032a0419a8ae895332c3c19a8a989a23251c678c335152d314e586894715e524ce499844f18a60f4c7e64c538c8e3bac30e8bd90c1a0f3c332802d06ca0d9c3e3823f0b1d30161978c5292930cc44a44933804224cc227871789c2104429f83cf2022006c06e90dd0e2e375a5fdc055070124ce2278933156b00843504903866a240a4cdcc05156925be2f386570d1d24ce3ba844f077a00844cd896f17f6331c678841f1a220cd44994d118a8e1d5c3ac8773203a0cd412e903514a20b6c32d862e99e30cd45424cc7866a2a425fdc3bd0b5e2fea62cc2db0f0e417a5fdcbc3128e0cd45434bc3866a29fa4b7c99b077a25bc57f8aed15ee31642a3841f189e09743aa9035155a196c5fd877692df0ef44b78bc316b6107c2a3864f189e1d543ab87770ee60b64829901c92df193c1de891f15ca2bbc62784ef12de1d641ea87a91cbe18724cdc99b198e0cd454e4cc78b5e0cd4549499b9602266c58a4c53866a2982619c331147930161988a3297432e8485f4bfb85b20c925f2caef16b716c44db499b8b62270a3bac0210eea266a5aac02d04e11dd619b877492f700a41384933950a313c5454775889e0ef4499802112f6151c19c8b5b147e0f4c3ba8b5497bf18c4319858892f724cc010833916b628d41e983d70c3a431c5734933804225ec5f24775867228c43ba89330eb212245ef853b89c214ea5f2c44f00420ce451a86a18d420f3a5efca31189e28ca48bca2d0672245a4d5c21b13552f6e00c8f74926f199449b4b8b89e61a3a4fec3391241131619c891e889f13144fe844f09b6008441d8b8a919715b42b4837d119527f619b8021089e27f25eccf810c492b9e7c3862491f71904193444f89b61bdc2278ae70042136c41d88fa97af2984560c335157d23ee26d88fb066a3f3448748fb9f9a249a3ddca970f6f0cd45864771865e247a227cae700421eec22784db10761dc2227c7bb15ce136c01080811582113c208853f10760cd43db88fb11f9113e3dd8ae709b6008441d84db077a1a2431b9053089d2f5619a8a5a95830cbc3dd4abb86622aea3ddcae700422f543dd48fb8c4a078477f47bb89b620ec56084db010223ec3dd89150d1218d426881831dfe18941e883d506de30e413f8c9495832b0448f4bd5804216bc1988a3496ab2d542e24bd18cea04dc2404ae780420cdc5734bcb882214fa573cae709b62d6c4bdc33912f52ede58a85e7160d2ebe19a88fc974b23ec1988914971723fc48b4b75866a243a5b9c5df1bed266e19b899a857b0d9415e4b6b891e12645da46a1805a006c3504b618a92179c2e24b5b9f9a20025acc0ed05a52d562ef861c95cf0ce451a48d986662362536c33514d923fe19a88fe94a70cbc503c33514a527f619c8a2c9217248c3b8c3351215113e483901d066a1dc448889050f26113a483c335120d266e19c8a3892f716c44cf493f866a297246cc33914551a861b383590d4122d62b38228914f165c55c4885914e221470e48a786660cdc6888ab69117177c78b4885865e37fa43ac32f12851316824869d098a350a3eccfb50c3d1f5e5f0848b177d1f1e170906a8c132bec2d889bc899b190c1934021899a008430483d70fb1008601084cd0c120f6c147832505ce37e23d7c8d10d391eae20f841d175d189e247895e8c13008422045cd891e)) (q (ReplayFast.packedGroup 6 0x3c6c4c2801106620cd455b42df802209de6cb898515220cd457f4011802219b479182df04ee0db42348e2d0d3a3fe403e816f02ee13ac7c48563151228cc53e8a490a8e107c32a82db1e11158e2d48ffd20a60cd441c446993360b7e0088f230cda0db413b84990ac60b7c716869d1f123fe403e816f02ee13ac301907d0eaa1e4c2cb86790caa16a423446039026414c2d48a828b8b16a451d42df8b8a0cbc24c8f8905bd17162cb8a370b521c9c51d42df94ba295c5208547083e0b7a2b1c2770b8a0cc42b145c586da09dc0088f230cda1a747c48ff909d60cd4716817702de01f424c85c5083e41f43aa87530f261d143b1843f0a5204340e683510db20ab404886790186195441145c59066414c6ec4563866a16a474c8727114d09de0088d9704ee28f46028821103a38b47fc817720a62a6c2d689a884ef09dc13cc331106109de1b680111052107c6cb866d1c5a1a747fc807d02de05dc27584bb0eaa1d5c3b587730d62177c19a8b0d1096151c2e2900720a60ef413c82771622158c30c859509d20dac2028b0707ce180c77448319b2e2b02414cd971e46203e19a8aec8d57301451e4469949e1c9c52643c1a04a41f21b6c0110cda224c5168e2d00fa05dc34d836d101e414c2d48a6e86db0cd42d4882920a62b3a008c01114ea1aac7ad801106da0f04247841d08d220c419a8a4890630b7c2a38d1a88d300445ad83c19b2e0dc6545833515ed0db60088a6701ef0cd456340118d563d6c716817f127e11a424c801101ee0db419a8a7886db151c6e9841f05be0cd452242df8caa316207bc4991c5a05fc0b78653204e2a0420e86530a8e316419a8a46802312647ad8e2d02fe05bc751801115ba2b542a3841f20be1d4c3b7878709760b6427583250d3e09742ef85c6802312648138ae91546151c20e8499106220d475987910e861dbc3c388d3087a0b6416f80f706da0dc4192801104ba1cf42e385cb07fa0f02234c93f0d563d6c716817f02de365c0c4812508d21b7e19a8a7a88d31074234854719e111a619a8e6914aa2942092cae115da21344248b0d155a347420e84ed1ef6151c3308f1908d21d541b68371024a1d143bb86df11a524fe3558f5b1c5a05fc0b78893127e298c5368547066a299452184211ef629565e18754927f2b14561842109da194c2498f7b08d21d5409187931c523d8a449cd971e2d1aae4cd8893065e28b4449893f0d5639ac75186ab09320cc45188a29145e3acc2768a730f221e5c08687530ece3dec29484e91bb91aae1978499157605fc8738ea30a8e0cc45148a2f1d6610743c786ab05b2416249fc8931b2e30146194893a0b628b45eb84991cd6224c49f8547066a29545208653083a0b6c3c38791162d224e24c8ea315622acc44983bd09d23af431b8d4909da084479a8f1897af365c5eb505b9d7a18dc82c4a63866a298a82cc17f064d29ce24c86790f221d0c469843f083e29ca829c5fb1dfe3874061446988d212ea28fc51f20f54126543833515dd410e057875d09f93ff619a8af49a230b84688889894eb29d419a8ad69bc3025436c499b9bc2266a1e3c4dd02fe0f1c7fe503b865e2d025e1c2db0cc21dda59fcbc315c928fe54983351601233e4678692935726ac19a8b3e935726ac51f50298b6626d26e8cdd1200d408681d85c6a03b0c7433f495b82de256a314c629097540661978e989baf375c55e4aa18cb2196c55050078a8e171a7fece61023602540d24fb182fe3ec482e4dd7866a297a234cdd708d10af615e83ce8b8b1cd486b85c49ff7019c0614ff3805a10da78ccf9b20f92f5678c8bd5156d3c661988f189fdb3fa41c94fdf8566437a7ddc56700aa08927d8cdf10a313eb632990269e6b0dac79a4f9d9ff2145434f4b4f885e1912539cb4f066229ca78fcf1f1ef13e6e3aa87451ef13e3e18f889c9bff13cc42d48fb91f637fc2b480551f1d3e4e26e86f69bbb05bc6ee46df85be1b7c0894f89826e38a27c3c2031c753e062a6856a9eef0c643084f6b89d63d96336869c9ec73acc54f4ef59dea19e23eac1370fa93d6e81a87b10cde38027a1c6490a9a41a2797c41f21413c8e2868cd294a730146c04a2d94a628b278bcb4d15a12e6624e8b989e1b0b9c1924f07893a2d02516ca2d06622aba77ecefd15ee125c5684efd893a126c5634ebf8086058a6f8c0b91be12eee5dd8497093a3afa135ce610649084e00f821304d6030a5ddcefd09362eea77ecb7d092a2e5a77dcee30b193ba604880c29da701f41934bbb891a2eea75fc491170908467bd84ed04213aee2a485e10b8d3a8e32a865315411d86293876109793a6e4d78331133d3a6651d833115793a562da85bb137d3a262db85a516093a062da8b0a9cf30c9c194807f1cc139b603e807f065139ae337869d1cba439a734ca851ef629ea730c2e705d200ba72fc07d1fd92c5e33c86550ca62c5a716c329064e01fc31e8e2c9cbb05dc28a4e5b9a861a7272cc3cf07d938ee15482709c5b3c0c1948e2b85621a6a714c2e10cde344418b4e27838e1452712c3250ba21912711c33515351a1618f86849c4313b41088eae9c3f15242f390589c3b07a41a84e13a06a19cc3d88e01863222626ffc8fb0acd37e6771858e9be303047814de9865e297a6f2c2070449378619a832f14b1377e0b784be9bbb07340d04dd78e9a) (ReplayFast.packedGroup 6 0x33944374a7d9d560e9c6a94a79906220ea53bc63b0c7a042a53ac55106ee159a539c6410c720c422c1c5830c8929be339858e94db154c1108568904734b44118bcc94d300bc0bd8e788f9b0b843e64a658cea2d3a531cf9b189d10a61bb842908a929762f885d890c719c44314a5594aa3a424d1c0811345295e05880bb05a52956752868d1d4d29462c686031f8d293e2dd85a3143529363018efa94933f0c2694a478f0e4312522c2a9055a176241cc54f0ad228b441c4a4181823d3251fc54f1459081632082051f7528de0149016945b01542b349a386b200ba4a3c9ed045e2e4249fc0f3025124ce166829091ab02d428d488191023402453c431021513467388e8d0d1a3a3a1e0c3c112662e320bcc17909a1104e31e90ef1cc1075e0bb81d70825224e33988310c89217e0d6871e849309246868e351c65212e2df862090930e7c844483b8cea218a41cc54f0bba3e0c2b4483185c620c2419ca8b092e29c22dfc0b70c19092612485be90630b94017482985660902130c2a504c108c63278230904713cc5d945c396f6170a410c43d1ef210745d6424984aa0924689481d9382204e19789e48ed71dac24d8b988ee71dcc1978efc901f04cc0b247cd8cea3cc23ddc099216d1e86321830e8f0f365425947738ee62d2c24b8b628ee7126c783476b9756125c5f545c396fa13dc5c345bf9c7e38d468f44bb83920c32209c13303950f9e07e80ff0c890f1e082831683c7078c6c64095812a38fc1298d1e85f313a41f642f38cd24072178c22f05f109e6504822f17c5066604781a2817f0cbc4f1409584a2096c68940918b862de200fc5af0122066400f809519a21eea04ac01109c60244244819903da14f400f8543082213ac1798cd105e2004413c83271e2e05bc46a841f09760dbc3aa876b0b5616fc83d401f8022138c24481ed0a7a0f9c2a18413003e146c0bf9059034618dc04a90dc803f00440f683e705e642a41a8801f002618f47f180be83330244244801109c60f1c2088ebd0a8618dc82c83270332171680883ea878f0f1c3b985c50b5237a23b9c3c70b520cd474c4757893612545c046038ce2162a2b1c17f09a90f1e1e38a5281230244179c64b0ac502fe2718125017d007e00881ed06a238b40bf8177064a0aa41388019003e00b485483cf07020bca048c5af0121174680c8dd68b870cbc58945078a0e4342048c0910c6e158e204801084f314046694091812209e43dd8a5320b2004478b8563082223541b785ab0a3e16fe54d821d1621158e00881ed09c63e5228fc51f1ef111a61dc8c1284f3129400840918122004427183c714a607b482c8279082214fc28d83e782ee37c213cc7bb08d209e41f38a7b066a2b821f3c65907ce178c54d8335162111a62d58c0887cf13dc1f3868f02de1e942b1832a87cf196427b842120f21a3a109c177064d07ae2fd869a817f07ac2a1409180223b4c27183e7017e084c0f68e2d069e0d440bb8325055209c400f81250a86030c04881590db1084e3318c04817f02fc0088ed304260f9c1e38c0487cf02fc0088ed308d20f9c109c1ed1c5a0d440bb83250d361ec415485d104e2007c0168203042604941e780911db511a63188ebc87cf36041e3c01109c63f321e0c41f08422e121b8ce2b06490bce27181251dd20f9a092c413018502fe00884e30a0620ea008c2f3002226148244011930a0bcc0088a8d066a2bea008c3c11e3a26141b882d9024a0bcc0088a3f017e203c59f846909de107c2df40bf86e20f0426e8fc10c8613740bf84d51e0602fc1e343c1930a0dc431e82d90c86049417987570b861dcc27387a1167e28fc301864f13b219e421087910f1e1d4c3b787871d6a0f0475745c385e626141b886430eae049431e8773147e27643e68b3f05b211a4301841d0b7f193c33c89470f221e3c3b787871d6a0f062e185bf20410dc61b88f1d130a416409282f30782124c30143c1967e0f04301c60314ed0dc682c8011024a0bcc4c28a3f101e2cfc277864f06e211a22e3c64f09de171a407c49908d11f365b587b789262dfa3d0c489208d18264c286088eef0e2c2c447739c5a397434e475782fe38b47d846b18ce21914355c5570f99171e2e386788c330cbc19a89a28b8f1e443a98d4909750f0632983c1064d158e12e876f200d0f060b7902686e30c9c0b783c086db193c3d042f38b5e04967f8812484f341644078a8484ef124c7d6412584ee365c1b88d971126004413c8125147a2a5c2a382f11b2e2a5c54e9059150a107c193816f1e5e1d543ab87731c3e2a541798e1314a10bce16d865b0eed049609282f18c6e3af2092c2791126365c00890590f6e365c1b68547024a40d43d8833521ce05bc81a825d15da3cbc3ab87730b8e2edc3398e00824b365c1b683350a8e365c0c48aad15da196c20f84ef064e05bc797812505be1d543ab87590eee1dcc3d4832505e20bcc70f868f0f622c1c2ef8ebd0c66317c646847b10bd0db619a8b1484f3365c13c86aa85bf13bc7978f731e4100464c2801120920b7c00889851c5a05bc0bf856306da126430c8a7f1496195481386b11ed629da1b6cf5b06d9186624c86190cda1a7427586b10caa0cd455346b189320f0459f46198c322cb47d68b268c33195459f90270c070cd456c4563930a0044234ca69066a2b221b6c011130a))) (q (q (ReplayFast.packedGroup 6 0x18942f888770b2233fc67c834508923f321a2c61d0be221dc2c8839f074e189467f83450cf634aa1a2c61d0be221dc2c88505074e0e7c69b862517b233fc67c86691a3215dc17a801309424204683867f203a0d1418f8b1a8a0b141430e85f110ee16441d3839f19e91416312861d0be221dc2c88cff19f212845ec80131c260724238850501851bb607c86ec8a0b2354282851899f318742f888770b2233e4312861d0be221dc2c88cff02c20e641cf8e7699ff1fcc072806f00920e8c1cc839f1d4121de831839108f219f2250c015004e3ba425083808b2318942c8887719e703945d2c04900dd21de5d2816110ed2e965d28e9d07563aa243bce75075639fa3c6c4b10952144a2c8c0130c3a2f643128e6d210217c470987f30b22351c68283ab1a761e347e645058c4a004c2828edf01be0f2c76d478d81ae112429683d70cd2351468b83f109b6145c28981c9038e116469a8cf30f1a33fa2c8c0130c3a2f643128e6d210217c470986470b220ee471880cf0d12112429686691caa094c26d85170352072474990f11bf908ae1c0802d045519a6849903d0cd2091c00c802d070119a632386690cfe090443b80191fb12ad62128ab49e3702ec058807b00fe0b5c1464f1980f601fc1474a498172020403e8a489e2f08fc2c54f0f8c7a19042c44f09874e1642250c0b9214a12ac25085149c1319042b44d819c12360242bc63d10ad3c1e6ae85611ad13c1603f8efb80fa3f720e9c18d03a53ba603f80811fad3a963248ea49d571a1c7ca4ea79efa0ada74bc3b307720e9c6598e97197504a607981bb025104ae079812a9b4f26dc577821914652a1e02a8fd10701242e6d3890b150d3a9614382269d470d441904e998c92011c1148203044e010c766828c9d2f01547354e9183f60a5c11a4e8f8d8a221a746c1b100ad334e23d8cd2977f39745df4e1f882e387a419c6470c963bf43248833043a2f865cf849717c139c624d8e709cb31a1c32486330c9601fc00a802700f602047e085dd07023962738c49d171d39be0248f489cd719243258f489cbb18c431a81c3038212025dfcbbf018538ae3188635026a12040e181648d5f0b6c19d86ae977f18c431a806300ce120a5c2ca850c392dfe323880516fe2e1424d89f8970b1924323849b0b662efa5bfc6470c962dfc5c248059c56126c4024e35822223ba402ce350c92191c50888051013166450c48058c8e122471589c1022223dc4028809021a192424b87f71412288c0f38e5c9c6b16cc71a4e698d0e3eaa72ec6870c8e069c021816d02ca04dc09a83211cba3bfc3124e5d81c23bfc06185f90c3d38d62448e2b0d0e1924323849b092e1fdc57f8be117ee04444c481e70822150a715c6490c8e192c71585b30b762e7a715c6490c8e192c714c9ef0b5e27ca5bfc6490c962dfc2d889e89c3f07c42a14e198aaa1762709c5f31e1d381e62c887d0c3d38160e181bf1cb52a2662d8a891e1d380e04782909c03192c7f544c788da3f1a1b2c365098e0f3a53cca79005d37c633685110d3937b60e383269bd319ac2fe858a857f127c12a82be9bbb2f5c870834b1bb307bc8254675884a19d409b84829baf13bc74b4457895a115a6e9c4d709c6061a0cbc425032d363e20e8f049af709a419483250c82041c31585dc94bb155452e4d799b1e35e46bd44e789ce11526e4c4111fcd36d62f890009b1f064c6bd4d879cde15dc7224237854608da3d0c63b0f4118a62778eb50ea218a43474d7d9afa063c0c58d869afb35f40c98e069b0336046b54d8d9dc6361600d806e9b0336fc0c68db49af736140c58d7a9af3063c7024d49941635245088a230b2a28625f6ca11138208744d44a4b842e086457f4a0b97da35e4507859d141528a65148aa7042e292a514c21b043228a26bcc5970b52285a5f6c5a50b6216dc5f64d499a922fdc2d08bee9a93166c2d68bfe9a5b16cc5fb449f806e127a560c24f1581347e07c81289a37137c7f74d01896a061a15fcf91057d127e12a806a820b127c26f84ad02da14f40b2845106320724082813c99e301dc03a8d78862b359c6ab8d5f062a358245ac047116924c649888ef045e25e2673c209055e08fa671c0e505560b5a669c35f07253236076806e801f002c007822c8bdf100c2f74c5f8796405262cc2b30489313e2768528845701541154c338aae0e2c2c74693a1321a4a602c6430c7a12023adc4fd02e61bbc3ad4be38aaa162a5ebc1dd06952f3602a89a2965b123c5964bc380c639e4080802e8d5f196c3578f20976f09b41328010976706fc03e900c975b0d7c77590730aaa0e4a5d5c07f055e030a5ccc1bb1f3d1df644390090ef92e362e98d24970f153c2ec4b7d8be6187a5bdc5f30bb12de62aa902c899b05fc2664b638c7a41625adc41d08cd2d3e1709038967f0b3430f4b2d9e4e20643c84b27a05a2c5e1348ba095cf161441442f981320be22b1c4dd0ac5032e0658ce695c3032467144f580b613d23cec2a70f391a9e02d86a695ab06bc7ff4ac5835a24fa560c7090d7e01ac0028234957701d47014aa3808e3c9254ec2cb058a030a54dc351059638b254bc26506510dc634d82b106e20ca40838186951b1a6c34e8a89869e0d34542c2ad21012a0e573861c8eaf1d5c280849b093a2e4a540ce191b92363c8058dec94ff01ec04083ec90df) (ReplayFast.packedGroup 6 0x3572655c00d0469323603080e501850c1e03b829f1eb90c0618383011913051c6b24307829e3592180c1371ae230ac44b8cc902da0c1c18083a51ad631e67f48ee286b70d6c8364c7780ca30ac24f806b1aba00c41008039005e0d6c6b44c6f835a05346ab49a5840235742398525803201ba144cd611aba358c1448275134911ce615802d041a082c2398209042a038c07380e51ac60a2429249a584ae269a292c2091ac209d46b88d6f1ab614940168c2b1dc61e642a08257134911ce2398ee298d30e5c79b8d6898cf0e841ce8cc902ba35c2622c3031ac92f6e5ed806e9887227c6ae4c3d9ea23562299c0770a6530be0ad8d64985b35c4611c1611ac92cce2658eea80cf070c0338e6d1666403c0618d6f01c630861dc8cc8966716146af8251052e15bc15885f91ace358403b81ff045a3b446b783f11ada35947e3847b02b6332450fcfa31aad283612a8d5c912f052c6b2486784ea097a402cd791b6111ce239846b0c891e6623b84791e651e1e7598b3282f313740bc477d89d20f923b6c6870c8e192c31a853f0f0d1c06771801b19191b963248fb686b32b9c2c2802d07250c4e037801b1dc90ade022806e850f06b4096421f865e26e209dc0530241027e00b802b070102161678359013e021409d8cb319760e9c5d28c2282770b341ac809f010a04ec31986310c6e186c2c48287195e0e8c1d38cb5183a0584021814d043e0c4a143c633010a18c430d8589059a0d6404f813b059e219c1ef821f050e3ea409986310c6e0c5a143c6490c960a3c15b8bfa843f4254849828e8277191c1908ca1193e32941d38f371835021604f86330c62191c16382cd0276186c0428321193e39ac76380191e2d04ee7368805013e0d6434382cf058e18746118cb31d2e34141478d0707d502167368805013e19243198647058e186c3c2808505060a1c68287010bb2323c63e8c1d19723f1c12c8cb10b8228342d78a1e810b0b1c73687850c36201404f86330c6209cc0428c1d1cd63b1c809813700aa014c393858b051e30bc7154085858e39b43c2809f010a404c7e38ee3187232c437282b6810b0eec0d482ef100a027c1ac82c704e6116409d821f010a04b2372c28107760b1c73687850c36201404f86330c6209cc34d86e51972331476390130b1604ec61746e58066031c02c8e6d0f0a06a41fe86e50c621a6c15382a5195632b4644901308ea30ba04fc3b30c8e0b341cc809f064232844028c1a813f0ebc1cc83590c6618c431b809f1976307c65e861b02c23a64021814d0b120c4c84a828e813f0bbc1d78e6d06b21924323864b058e09cc4028c23184a186c3c281a90eda04cc04f839109663b8c393853103be00b4015801b0452075c3be812118191db661486490c66191c1418287182e1764609856107aa30842e08a0d0b762fd2380c359035211646828043050e0a0c1638273191e31f460e8cb300ee096430d83bb197232d4150847508da087c65b8085127e100c628879b02a631c215bc02d00361e6210fc6330c6231a46338c6318ca186c7638e6b1a0a1a642c5801900aa014c11f8c2d1889021677386bf077620141ac86470c960b341398085056e0a1c6828c7d18c632d401b8259043e01ac25980cf03be31c210fc273077620141ac8647059a048c10f808505de0adc1908d05193d087e374875f0e5a1b8c380880506b20b3413983bb010a0adc14182871a0a323c63e8cb3196a00dc0fe82590c3611b410f8cb9196e16643ce8caa810b3b9c35f86e30d8a191c0638033010a01ac0c485bb0d650ade319863104e630e461e8c3f1d8e39ac30d87270b160154617828e813f06a422c8805056e04b404f876c856f0ecc607409f807e0dac40286e90ebe1b8c36280b900ce1a1c16382730c1e0fbc1f68089056e186c6c9835f013e02840648c290ade17ac60885bd201e06fc44b4c2f99ce0bbc0d48c2d185e11646378e6b00a630346158c43188931be61c8c1d18c6310e15b8c37a01204b2617c6470c96404c2598ee318a214c4015801b03ae0482616c2ef0352191c3258c2d202612cc61c8c6303be3432616c6310c6e11b43be815f06211df6177877d1862302c6218c2d185e310461b825908060a9c346880b0f351df601d8c6f0efa064c6078c5d04b21e8a637cc79182231dc6378059018e100c70b480586b218cc31882cf058e09cc74c804300de011414780150036012467f8cb31872314430d87851dca3b8c09a858b100a318c6738cb505de0574686d00b18e133fe13982c706b20b3c0218e99051e0ebc67f8cc102c2329267fc06f0036005402280430c6618c430d87851dca3b8c09a858b19ce0bbc67f8c3f18ae3974634900b18e933fe318863702c20c421acc3ab06b2010c67f8d0507723072682c04f1cd533fe1cf83b9183d0d66202861d0d0e18dc1678cff06b20fac14785d310ce34147d44d078ba618dc03380c31a0b37b45da4cff87720ed460e8cb502c2327a1acc6870c92192c02a83eb06b20e0267cc66517c717c45f14cf599ea094c1268d0c99eb38cc12c8d1298bf12c433e4a4990fa339c52e4a4583be1502282c1df0a790d167098647068a1a2476485050cfa136c3c648778a2e29240614669935e2d544ee45f58842119a2c8ca450bea187a282c6670c763b8428c81c718bd12866f68518868b189467c8cf30c3a)) (q (ReplayFast.packedGroup 6 0x35d22c9c023052600742c9802b002e00a46158e610ef609042c1c57d0b051dee0158023003a005c730875782120c9a2c9cd5f0546359a171c2e30b2635fa152c2a508c615e43ab453587ee10041fe8d6f1ad635b4040878485431a2c6ad81ad05de02c46b1800500d203bc6b38d35054114960dc86bd00b602f41838d610d72001c36682a30532357c6b18535199242542c283a11ad513f60dc805b017a00040018037024e35747a99093074235ac2c28d7507ee0a9c7ae432d800a0ab47368c8c86070a5c06a81ad03f608d43848f450eba0c0c6b983f50ef6148c29980791ac235b42e98fc71dd6116425a84fc86073194144c3ab1ad109366168239074635aa11cc24d06ae35a411c824d01ce3612126cee51dc611b46b8824d1abe0ed41448d6e857b0014149829b05790a267368061000a039c79b8fb317563e947c08f0705110af66468d62849b30bc6ad8ee308f6355c0d684591dca15bc0e08d67046f0bd43e98236838309341288d5d1d9a358a09ccf450575001609c8cc9000a35bc05a8d6502c235c45d283a91ad104e600280f9877235ba069c4591dc502f606980d7057900160028cc9185a00146648f37075e35a2002c0f91abe094c00280cf1ab607046ab8d6705ea04e43748f45039615bc11b40a18c361062002ccb1065a35b403c80f91abe094c1818d73014206a405e80b9185600146ba83bb1ae214941d9806b1ad200c480983571d8e19c4235857b1cc21912292c07901f2357c35e8d0b1acd028607c8d5f04a602841818d7307f60cfe6b6832d87660c161e88d68860703e46af81a9039232e46ab42c381aa034415ecd5b185e3322105c0d1093d072e1d983a71ad23b1c6b54139838206fc61e8d5681f303e409c8cc9188a0c0a09cc13901f207046ad80cf00b207246b98d67057a06a405a80c100d61ae436086bd0e1e1aa40e5823f19ce07e41008d611aba13e41838ce11ac6100c1fa827305aa35d430d8d6e8397311407c413981f2030405e80b9185600dc01c8d5d1ad20804120823f0ce60c2409c835a81f3082c6ab8cc9039603e2106c3bb1ae1082e61182c281f3356c6b381c31ae606fc6ac80c10416090411f833f0ade0bbc6ba8f5108060a9c37480f90e5a1d7c068820c8417356c0df820b04120cb2161cd5706060bbc6178d5b057a06a4615816705fe0c146b38525134a0cfc6ba8535054e358c06a8613068e0b0c38e8f5318f211640964525985e35c46ab8d5b057a35ac22f85251ae612142908c69148a27da292c3030693071c8734303818208fc05a8524857b0af405a85351ac6095c65642bd999206a405a80c1185632cc12c825b1ae635746b28d63113e423418182ff05de0c146ab81cb1ab606fc1a4908b1ab241c416b82811ea2297437186ef19de05d46b684b505790cfe5738d6b18b20cfa659c1c90386355c0e58d5a98b3308c3cec3a719910cfe5738d6b074635c215fc40108060ff46b58d73098e35b2106c79d1ac5002e0058d61071215bc84a41cb9992072c6ba82bf04b208346ae42bf839635d466482bf05de331462c42bf839635d466480cf03520afc6ae80371e7a01ac6ac86b9038e1b846b9812d08b2118c1ac8d6a857f072c6ba8cc9041b083465842759992359c1a38299019e227c6ae82bf04ea32cc6b041cb9992033c6b381a9018233ec0e58d59038e35cc346833f1ac6184c12d82a10f2a0bbc38e889f0d7a127c6ae433f9992033c0e58d59038e33ec06080bd017230ac19f82591aba3594100889f074e424c18282ff1ad615fc322810906b60ecc6b4433f9ae6100c19f82ef0f0235743cdc79b18df339c03b8d60867f359c6b9868d0806177c06781a91eb21cb43af879d0ade1a7c849880b0f363572150c0cf068e096c7de833e841b03042c2908c8397332465881cd024605bc0e5807519f6177c6648c2b18de00b4106820104121e646ae839304b2161c3cd8f3307fa0a846b64c6f99f6030466480f907fa35b4637835f018202f47368cc91856227c1d98d6900aa3b1c4d188310afe20ec77140f981f201d40d480c10da133ee1538d6698df357401b82591e7a08b6177823e800b01641528575045a1b340028cfa854317641b2424b854235d414a8d6318de092a69ac2991ac634660768fa48c2b339c6b0453581ca075603781d51ac908e61d58d6e83ab01246b48161075e35c206cc56f01b235bc1578d6100ee0aac6b182b31aea016c149908f0d9a1d7c37c81d50c2617b20eac0c10d161a346b985190a3a14d46ad834703a903661578d6100ee0aac6b182b31aea016c14980c101b20fdc30a86d70d9e1cbc37785eb0bda1704345868d1ada35cc28d84b5099635648388174801b06e402d82f51a1a3d7438d8707001a08e2686c00700123f3a3b5c2930556357c6b381ff05ea1d5e11c8f4b215914066ba840108060ff46b58d731ada11b46b88e1908da3bac40185010a1a3f243b585e90eae2f9c24b8ba684c30ff41304d07835e359a637c0770b0a35ac02f80c5016a02dc0588cc51992039c0718c8d1ade356c6b183f30c2e0a5413a82571e7e31bc1ce8d70998b1614658424b818a039466480e91ab6092c6af80b71a0e35ac66282409a0f039466480ed19ff0e846b74cc5805a3b92125c1ad049632e68788d6690cf0a544334cb39d6e32c61d38d6a995f0bd46b34cad9f66) (ReplayFast.packedGroup 6 0x132c1e78d750a3617542bc82fb0095097e080825f1aad036606c8d5b185e33240338cb081b303640058d73055e35841598d7500ee164c1558d63058604046ab805b1ace06e436b873d04c21b3437c80f1000a0d1c38f81b908b21b4c28a4261820635640338d6b096a132c1e28d6c81b303640338175873e35aa06cc00b1ae629140818d5900ce35ac0808d570b2603c400e8023005200146b7900f1ab6030c0d680e71992036422c845f1ae214c428a84cb1ada01e436840d980ce35ac0808d570b2603c438f807907360c146b6400b9ace019c6b580f10202355c06c8b990dd61cdc7a981751abe06ec231805b0b26098438d8307001509861618d630556291206cc1751abe09846b182c305de04046ab81bb00ce13ac0818d59021200a4121823f19da03620bac1011aae32bc0ba8d6300ce35ac1528d750af2098c0808d570376118c2c980f1148a343438d426380ce35ac0808d5701e20aa46b08d6705ea098c5cc42a582ea358c0808d570376019c6b584630b2603c41568a450e3e08b60818d59005608b20bac175199230bc6ad80671ad604046ab80f11ace0bd45cc8fc5200905d616181011aae06ec0338d6b08c6040c6ac85930056093c00785791aea05d4116c07700f235846b685d3030a0f3a0bac1011aae164c0dd80671ad6118c078871e801f1ccc00783888207359c0818d63045a357c0808d5705ea05d2081c1031aea08b46af81011aae06cc03a80671ad6164c078801d004600141568a45018603b46b783f3195e1a9a0bac175058608b46af833d00ce35ac0808d57003a008c00283f3018635bc07382fd19921dfc6ad41758586040c6ba822d1abe04040b78a771aae06cc0338d6b0b2603c401580050562359c6b082f50dea0cf40ba83ff07f20fcc25a8d731ada35bc1e786010a36145c2188f6e820708b46af81011aae040c6b182c306b9040e08180671ad608b46af85790202355c0d980f1000a0aa46b08d6703fe1dac17a82a508b2117c3c583411ae635c438280bd0dde35bc3408174820700740118005020604046ab822d1abe0d76657834180ce0d046b5422d805208b41ae82c3023a358a1aec16f045a0d7401488a706790efe298851486bb019c6b581011aae00740118029000a10041ff83f31aea35cc6b782b3201a3d8412380c305ca039c0858cc9086a10c415088d48683100419ec1011aae01d40d9825f81e2164c353422d9ace05bc0338d6b02020074011800504be0acc11683f30fa6030a116c10100ce05bc12f82b3148a15f46ab81b300ea35ac02d859301e200ac00b801d004600a40028c2b0daa02bc3968ee7045a2e648568d7308b20d04345851b086a224c11f425f94ee3c3c2c4863f0215019e0338d5f0202355c657825e80cf097c17780291eea339c6b18d610586019c6b3431581ce08e46b783f51ae50ae67d28d5e856b04046ab8023000a03b46b38fa505ea357a12fc017056a35bc12f8ec51991097e12f8d6300563b8c21884591dca04046ab80f1041a11b46b981bb025e3b9c161856f0202355c2c98c2b1582357c4d28585020e35d46ac840315750ad60158ee3056a35cc2368d7104720edc66442b5817a00ac772856f1dc610c422c81011aae164c0788c2b03760fd438d80751a1a35646af81071349097e0808d5701e2097c15682ab055235d46af8d671ac215d415d8f450dd23fda131cf4b0575097e01180050f0a32346108d6e80cf01dc0808d570b2603c401480050372019c6b1825f1abe0aac13086a70a6a35d42c2824084c30aac116c0290459097e0808d5705ea07fc0338d63037201dc02d859301e200ac01182610e261ca47ae8263068217a46ba82ad065a33240becc230e15019e0808d57037201dc02d859301e200ac0338d5904be35b415a8d5f05ea09843948f5d067a0d0480283f107f60d0c3458d5b1ade35cc3c4817d1d850ad661580671ab2041c08489a500563b9212fc0671ab20424083802b1856097c6af89a51dc9097e0338d590202355c0dc807700b6164c078802b03fe0bd413087130e523d74131825f067a0d042de82b516663d046b9870909f63b9c15c42619ea61c1c0978f6d0575019e0808d5703720974078835d02ea12d42808d5f00ce35b477585bd04a20c52033c0f10202355c0dc835d02ea164c03b84b50a02357c17a84f51ae607fc02d802b00ce0e4c22c871b215a0efc7b840678ade098415d8d750e12019c39590051ab5140603b85930202355c0dc805b04ba05bc28080af1dce423c3af802b00521c546ba8bad0ade15fc8398d6d0c2617042f54bad8202355c0dc859301e200ac014839308b21c6c453c2ef04851c5615985850e291406080802b0052140466b858505ca229c1c945019aea100c1fe8d731ada2eb483986411dd90d760808d570372097403b805b0b2600ac37886e71ea602bc37a8d5f06ba14047638ec11ad21dee1d98cc88a030acc01585011dc50d760808d5701e200ac00e80230052001406187150b0a35d41fb8d6f05fa1dec6ad8ee306ba332238ac24707260bbc22c90ac8deb1bd439687150de21c1c0ff82f519c208cc15a8fca987b359c3098794985b357c611c00504a2094c6b18bab991a3322522c01d00460014081c0c5018504060808103064d26962bf85870c891f4e6b780e70f391dee00e802301ce030a2c9c59319f6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x48788d5e8003002c02e8cc9000200dc6ae820100c602ce05b823e8003026c6ab8d6703720174664805900c6031400086f2807301746648039020100060058d670136355c03180b700ee00040048d6101663574101812502021ae43818127113e357a093c2f50465049603180b700ba3324127823f1abd040603180c500ba01ac66440b38016026c6ab8d6700ba332412a80b31abe0bd43f740b398de002e04d8d571ace06e403180c501660174664800b05de03646af810100ee01e40038d611ada08240928d69179a35740338d6f01da358c0938f47093d049602e877a82030bbc0338063018a017466480591ade0bf40768d5b15aa358a06cc09b1aae359c0dc8063018a017466480bd84a643c204ec06300ba040466440658926126459e406380c601946af829700ba332412782c3013603646b3409b813635ac02e8cc900160014180813d08ea083204dc05d0f3901960328d6f00cf0174610406580ce0abc6b082b31aea018c161805d1992096c30980651aba1c442e0833e80cb080402e8cc900ce02ec032800b076635a402a802f06ae32c2033c065000a019a031cd6300ba3324736812500c639b400285750aee35d46b582ad1ff5018e04d805d199201946af825300c602746b382a301b1026e736805d1992001404d82530571026e05e8d751cda0174002812f02ea357c2c68fa90186358404d80771a9a359c383805d19920ecc1dd8d691ae2319415f8d0b1ae505d673680051f4904960928d5e82733ccc120412f80ba072c66440bd9cda02f202ec1d500ba35ac073839f1add02f60028edc80bb02f402e80e71ade04e477240bd817a35d41968d6300ba039c6b78e6d00c2002c2b785851abe0a5c128812f0e3a1c1c11a81f903f63574023802f02730d5c144412f825e358405e8d75065a358c2c28d5f04a20a5c2b7805d01ce35bc30b82c3185e356c44b82c11aae09cc09c8d5d06060ed46b84139808e3e0a097c0bd1aea0cb46b185851abe094414b856f00ba0b0c6178d5b112e355c0d683150a65017605e8d75065a358c7368c2f1ab6018400280c305260acc1588d5f1ac2359c12881ff00ba15bc11a87070e3a13e4656405d985e356c05e8d751ace06bc1588d6100ee0cb46b182b31abe094402e8293058604bc6b786170f2a1c7438c87070d9a3d041f883f505ea35b46b98cd31aad02f605e856f0aea15cc6af8d6b0272357484680b7062504e605e85731ad615d46af856f027202dc2398240827302f42b78573062635aa097c0e7062502f605e8d6b025e35bc79b83991ad104be0ba80bd9cda018400580bd025e358c12882571abe35740238201005e0d5c1b188b4825f02f4736800501ca3e940e08d5e817b39b400280bd1abe04bc6b180e51f4904be09786131cda0af46178d5b1ace100c34687950bda1da438c40bd9cda0af46178d5b047235cc0d88d67017a358c161861302721e5205ec2391ae6359c3468c2f1ab606c42018e6d057a018400280e51f5235846a685330e121c3405e875d0e5e35bc2f685ef0c1e170420c8d6d0a3a13fc7e3413980ba39b4030800b0e3a1c64383901b046a43946b681f91aba0d7c023802e825f08e46b94125800a04047d241039ac6359c77d8d0705de0b0c00582e1200a1ca439686bd1eb231dc1858d56820303b407c40d99aae06e450f40cf8a9e15aa04ece6d0586358c05e8d6f000a01a404d87851961026e6648cb11992033c6ad8c891aae0b0c6b182ab1abe359c12982ad1aea15d404e823708b20ecc8098d6880cf39b4061400d802639b4002800d001f0ab47b0400d9ab633246b1800f000a030c0068d5f01b20a84033901f198a182a033c2ef1ab6332400780ab000a146428b806708b212d48388d59013604b206cccc9001e09d2033c005185614643d68d6d07f235ac2c28799048100762618688801f0acc6af800d8efe359a005c0051856008c00e802b0202355c0338d6b020635640838109001610041ff83f907e635d46b98d6d1ade132c1e785cf0c8a1a5c76187ad1ab6049415982ad1abe358c6b3824d0efe3322005c1031ab204046ab859301e200740118005001635cc12f800d001e35d411680c301b235bc17e8fb91ab61ab46b140d9825e03646ad412f80ce319c6b540d9801a003c6ba822d148a097c0808d570b2603c442f400f801635cc00681031ab2019c6b5801d004600140078d631f7235bc1d08baa801f019c6b580d91abe15e40058d73001a291412f81011aae164c00e802304a2003c0d68d5b185e403c67f8cc8801b097c06c8d5f00ce35ac0808d570b2604bc130800d1ae904be12f80d91abe019c6b581011aae03c404e80bd058635bc6b182b5055a0aa40978d751ac21ba42bc813884c3097c06c8d5f0202355c2c980f10562359c6b081b905ea3eba006c579001a359a12fc0d91abe002c6b980671ad604046ab800508b2117c6b8825f017a0b0c5228d6f1ac614c415a82ad055214546ba8d610af20aec39d826084bf04046ab825f0372359a12fcd670202355c22c80d91abe164c07882f504be35d411686a684bf097c0808d570b2603c435380671ad603646af85790bbe002c6b981031ab200ac00e8023000a01dc03c804b1ac235b426583cf018623542ea82fa84bf03646af800b1ae6040c6ac80671ad600ac002825f00ee01e46b08d6d0562) (ReplayFast.packedGroup 6 0x127e5a788d888e70134114445f9242168447143f98b5a238a067c0ef07b2033a1f8cb8317d22f1c2458ba887df09a414643c59db2180a1c4c07f19950ab65da82ac816702cc037437b86a223621b1c42d09010d7619b890083f71a6c542869c83f307ec0fc434784d22e1a1a0c63d0c82162a020c3eb00820f92065c0cb1eae3d7a19fc4991e290cf60718fb2865b168c2dd89ba864727d424d8a26824300ac00d8120862b16ec2d789dc86273b94879430b828e14f2183cd09029637aa182c3050282055467b43059b56052c67442a3818e3f4a044c0c901110a7e151829f1c790c0e21084f708cd0c064118bdc823f046408f802e85fb39b478141d38356074a17dc65917150b0e3258ab4820b07cc082401f8abe007a15fc3f91c6d08b6319822c814303b4050409b8ce2026a15ec0e517b50aee03d8a24857315546f442b5894619d2158c67118650abe18c8bd6855b136481742a580e633c2150c06115450a262d78b5684eb0d5c1b0845484c7438c45688b684c3364c7e3846b134a293212fc4cb1c4d09660288f2483a703240e9424b8366347a11fc30906163fa211cc4e10a8508b631c86411fd90086010824b161907fe29384b9080a0ef43be40218042365c4124021804208e45864021847e2b7412c8b0f00422bcc27981ff045a2c2a12cc239161a210c422831f15110936321863b0d3a1324193423983fe3a02119c3230b9239820ffc02103fe40dc11f8add15e6210c422823309d613cc5878e5b0d3e06fc6ec4233804207fc0319037039a08fc56e823315e614a43b2879319b608e211fc23f049716ec4de423f99a22c3211cc31f161908de3328bcf21d643f4159889e846700842488af2845b0084579840b063e08b43d48dff21762c0a116c02115e612443cf422b89aa071c28c41e785c20c9484a87d4804326f401085b9161500860f38b0d0c1200820f3c4b10d0a079c459882480432094115822d09be138c566849b004108b611681e709122332116c609045600864918339004228e2115c1e721a22a620edd045099d008601082cd010a102441240218042210c42286250c3e105c2d180c30bf22c0a010c021159a137c0f381db095a14f20edc1db03c22092010c1e7087208ac1b580211b9108ae0ef822b15ba2c3c32781e70cf21e443a18f7915d2135c796422b965a2c3a106c4e11795079e208861d041a2c3427585df0456079c244822d041a08dc586422b8bbe083458684df09c62b341158add091e08cc11bc5f7153108ce58684eb045b08c4587422b9086211428486251dfe20920f3c54303e6079c412420d894a13ac56e820d0a6212ac566822b0e4e187458785df045a1d043ed8ef315f60dac863422d8cb23bda115c20d0a62187429685311086211454186250a06142c82580df0b8908361068895161d08367e4868b150614bc7e641ff94720ce4008892283fb015411541fb83f62ffc2f38c0283f7178c2f28bfc83f3300460485e1180d0756338848283972e1431241c1946e20fa0dcc63d19ce0c920bec50d0d3905d6098831682e73c44190413d805a37e2097c029005a232c1c0412780a63f62092c3ef09b60f3c1f4411d9f6a0c92081c5f31ff104064118bea807f00fc064818d20ea05ca07cc7270a2503be134828e81b3374c34440bd947e40f2056c5f30d3502ae09982e1062102a62f88b78813b0dec35b409b8aae1dda035c2ff047620ec1ad406789be150a031c2cd069901766a98d550d1a34e201cce1f018500de250905c801b09a42ee400b8c8218e418740059d7a1cfa001c00119ce0a0c15580df05c2000c3398f6705a5000e104811c8003001417780d91abe026c6ab800100c6000c3c08d5d04961852002c0050007000c6b140059ace018c0768d6f01b2357c002809b1aae01746648001015a02a406282a709fa35d403586b90a4a3f52002c063016e02c4616800100c602c402e8cc9000a359c69a80f88007000414c8d668003018c001800100ce0bf2001c09d1ac60174664824f006e357a000c00100ba027403180ef001a35b46ad80bd1ad6026c6ab8cc90016357c00186b90dc21c0c7e38d9308b215bc6558782801b026c6ab805d07fa0fec00640039ab6002c6af809b1aae0174664809d00c6358c00080bd1ad603140358039000635a476390130ade11645608ee70f05002e0558063016e310c02e8cc9013a358c03180c5093e1ae4387810100163582080c6c10d5202746b180ab000202f46b58eb7187a35d201bc09d1ac6000402e8cc9006e2832055c0010156026c6ab8063018a02dc058805d19920bbc080817d1abd040617780bd1ad602ac04d8d5700c6031402e8cc9020235740338d6f05fa03b46ad8d6304aa3d6408186a9041204945738d74824b018c0338d6f01da358c17e8c3d1ab5040603180b7017a35ac100809b00ba09042c28d7507ee0afc17e8164817b026c6ab806300ba0fcc20083ff1ade0bf4006cd75001a35ca01bc20100c602dc02e8cc9048200dc12d8d62806f018c05b800501da14d46b78d7507e616146b5400b83fa219a000c09b1aae018c062805d1992359c0dc8001017a357a000c09b1aae017466480630002358c0748d5b00161e046ae879b00ba33243c082591ab90006005805d1992000412a824f024a35741008d5e8003018c062805d1992026c6ab8d670372)) (q (ReplayFast.packedGroup 6 0x3464184c0851481049e199832f0b76238a074c5af142501761e2805d0612301202ecbd10c6a39b41e2823b026e3b64255809b090a00c411e85ff21a213f4339805d02ca03a409b83c509fa17fc5e886351cda08ec76c84ab047a129a02ec12700b9129e20a809b090a00c431a90d10d120f7402e84a702c903a631180e9094f0224193405d823601744a58608878b04dc1e241df894e17fc0ef85f9026e142424285850a6d14262ff8e6d0a1213e468781f10a86138c31284fb11b114de09b8c050fa9141e29b861c83bf129c0ef441b8c7e15fc243405d94aa0ecc02e41df8bfe141c27e83150ce60cbc5b0860903be1424327823d0b1a0d0430541df826e026c73684b117a212141e2841b047a00c468781df101e043441644fd8cea13f424e8be489fb12240e5c1cb0bfd0ad6736809b026e0ad429d823d047600c408f816509fa187a33ac32f0629193e73684f90c3914ee1a087d4847316ec2d7849b13dd072e73684110a76072c11c46158c9e184e2778ef48c1711ec18b445584b21152304c5af1601181e24e85af124d180e0f9834e8bff19dc23f45c786660cdc55b442f885e171a2f7ca4917c508e620882388347026427481a28bdb339c52841a589d20692183c5ff1a1d0616056869d060e3b5c0e390371c59040e2f98103015a3efc31e8639030a0c9a2f4c103065515ae86683190a1e135c2b545cf8be618720bec66d02f910b633783190b9d07a6303869a816f02dc767417782ee15820ecc1e903b23b5c009842c8a17142c34e45e1863e17522edce6d06a238742ed81d916c614cc34d45db9cda0d4470e81d90a663e72281cccd030e0ba471240d98a0603621c4c01111b1004e00983888113004c0444435802610d208cc013023112ae00984aa84b3004c12c41fb802607ea08fc013023d17560098a888b9f004c54641cb8026072a119c013046504be009812e80d7004c03545c980261aaa2e3c0130d6100e600980388b8b004c7aa435b80260d6a007c013001d170600988928b27004c82b458f802621da2c3c013125515e60098e688ad7004c6ee426b802609aa2b0c01315391506009900c8a6b004c5d945338026412a297c01314d1078e00981e28a5b004c4d14529802620c2292c0131cc1146e0098e788a03004c46544ff80263ea227ec013210113ee0098fa689f3004c80f44f580263ee226bc0131dfd00be009802e8857004c215432b8be640b413486410c72176c195825f0d3112c620b81f10a810be62588894834b026417c81a5077a377a266c099051d13160148ff288a709a45d0800c886313342b1442d82fe0ca2212c5fd16f1061612f85d681b31a743188e5b030a060c06c432381d23622183c5150d390c1604c8290833307a40cc41a9833635da096c907098a28d2095c90d066e28ea08cce6d1519030e06185a70b662fba061c809142101b6320863d0c86163c7ef8f0e80c3154c1008568806301b42c28031057a187a018c06d00620464073806f002a018411e80c30b0e02aa08cc5870b0a188c15e806101ca0aac03780150156030a087c90b1b4d02ce059818f031a3702059c0010316362a045c96912be13dc4c0408980fa2142036c3f902323e040188ee308fe12a4341403182b6058401882bd1f923a8a018c31d063208f41778425016601b40188015008605840a5815b02aa161c2c283f902323e0403490450d36135c27a829119c61874771878508b2114c2168477035213e4714831d011226e42d789c081130c74177864308360224096810f02560c1437d808a860b0c14191843b086236943468d9a860b2a046d085610db223c2095c6d911ee23b424b85c711f1022e04586c70dba3d4c09583071f2e379a096c31d05de0004182812d0dc61b140454089863a0bbc0888001060a04b437186e90d8a1cb427d84fd1f3202246dd44fd800202246e144fb81123712182c3051b5e36b46d4868d064513e677184531f021b6427084f90ee62a0227cc4f90b762da42b087fc89f33bf410d85bb17c113d636c88d889af16147c0827305a6187c23fc47f0b5e1fb42dd8a0e88ff1fdc6968a228863368c6fd8e2f2016376a212c42502c2056c2c389a50cfa0bfc15e8ea2884b18dc192804302b6055434381a70c6e02cc00b8161029616146738319084a1ec419390010c5611fc7e3442587f20a440428ce2816705840a5815b02aa161c2c2806100de02c405a80e71dc61094014843101661204418810b134a3aac87081850a2d109608c806f0b0a039c05880430afe018401782090bb2049208cc3571dca01241fc806106ae127c2c38e6b1dc6109425184d702323ccc736802e89af200c24fd0fd07010fe6030804704021b9403780b3016202dc84683f90afe127c1ab883109563b8a1fcc061008e080437280b300de02c405b908d07f215f4114849f06ea20c4017875711250fe61008047016601bc05b83f9211912ae5328a78894b17845104435886a10cc017449f808e08a42a688b488bf123c24c89f687f308043fa822881ff03fc41f42f1907e04ec2b540cf91b209a45d080cf11b209a48168b7b0bfa117a067c8d9122a09a46a5849f12260cec32d84a5205a177c34887a70e4a0c9416c80cf0152248417888e2819f2364134832505ce0ba4252800d0f821f3c1fc891f019e2f342b3445f88be1f3a252cb1711b1) (ReplayFast.packedGroup 6 0xde60308df886c329d43248e6d0ace18fc31c8454801700dc1c1800a867b276c19789b6861f09044148d9e855b0c64099830c80cb01945a8848f168108ee313895083830cdc47941699cda15b42b4837f0b2502de32080b682cb1924736859306b6159a08fc56d0ace190431c8553062e20a4849861e81ff39b407dc56d06ea140205bc2050ad1002e005833d06f200dc4c2800b06fa05a419e831906ea39b405b8131055a00ba05bc677006e261411d81f1023e002c1be8169067a03ec18c8e6d06ea14a42598165016e423407f863b062d03fe0b483190cee00dc4c2823b03e2047c005837d067a03ec2598165016e2eec5278f270f2e1d9c73683750a5203fc1878a6d005e042c0e081bf188e21ac06e83ee861f422c31240ff839a1014295830e81f703fc07d433d82d20c64736803700160dd41be85290cee07c408f84b3047626142b48501207a18fc09880fb021607040b28f3700de039442541c19cda02dc0df8c4710d60d8207dc677149e3e34259810d02aa03ec3f9867717763c9c3c8874306d612cc1e890150a26110c2e18a7c82d339b401b800b06ea0df4294823b03e23e3433b811f096626141e28565067a05a4098813305e20de433b84b31cda05b405b83590fe505a67368529078a05a408f81c114da105c0b5804500de036c7668623051a09a42df4417816e090418643c59cda15a4280863902620c421bccf371d9a189219ec03700160df40318f83206905a60b4833d02cd002e11d81f1006e159c11685511fc219dc08f8bbb0966002c437806f01b61054092400b847600dc2b689850446002c46c436186b2212a005c56d0ace0c6400590930699047e7368a7506f2220c2b38553023d0c4e2a88312855b088446c41f1847600dc15689850b76168c0f888f286b31054687430f8b76168c50242ad861e0df4156430f8632159c3208610847700dc86390fd00aa0dd473686730a9a0c2c6fc823b005e14a43ab8f4280d714a4035430b806e39b486390fd00aa0dd429486490a9a01ae09b86730c2201ac18b42e39bf208ec0e542bba0820ad61ee86f6855b0dd473685291eed08fe337850a847b17cc8704037806e0a220f9c4fb0c4907c619989de815702ac50985a517e104fe09f830c8157165c2d88a1a806f17fc01b83190ce602ac03181f11a2101160b3816b008a3b12033c4ad03e6019a11cce3513d907c673685f109ae187a0efc8f9066e270a0ebc64b084e19120e5c64b085617020cbc5f10c39027640c87a481371edc5c7408d93d2124c4f6405d93860cbc4f3403785c217fc04d85f701d2177c04680370c9601743398e6d032e13ac2898231084e1364244809d0c89065e2ff809b0bee17c42ef808d006e017407485ff055a07543038230813b156404e409b85c2023402e85ff01361c9c1a48518813b18fc2ab811f08a1026e2ff80370c9601743398e6d18f216342c482e3047a18fc2aa8557176a047c2728327013a17240c08d0f082a188c15d83ea811b00dc25681ca806f0b8402e85ff006e17dc2ef823901d208c404d81d50be213ac2fc8e6d032e08ec5da83270306343c20a808c83ab03a42dd85af13b2280a046c4db0d4a133c0468434832f19dc02e809b096617fc01b85f701d208e42ef823109d617c42fc86731cda0c3c18b81330296343c20a8bb50ce61fcc7718c7906ae1a1c1f2409b85c200dc2ff85f9064e026c0f88088813717fc01b82390bbe17dc0748327046213ac2fc8e6d013604240ea8d0f1ba6413204dc5ff006e177c02e82390bee03a411884eb032e026c1ac85f91cda160c3b684171a1e07560eb8884832f00dc2ff82390bee03a42ef823109d617e418a8e6d0962077a04dc239006e177c2ff85f701d208c427585f90ce639b404d8a6f10ae002c18b814f026612c4687409b8bfe017411c80370bbe17dc074823109d619cc771836105c222643e38317029e1a1c18540378ce601740ea81970cee026c25985ff0e4e144c11f85891e1e18fc18a8037024d08fe77183c50a32006c11f8fe9016a070c03782ff02d507562ff90d101d219dc02e809b096608e433984d103aa0bfc15a8ee3078a3fa215ac6730b1218cc15a4341851611cc14642b5862a3af409341d58ce6065a04dc5ff0ce601740cb809b056a3b8a04dc1d50bfe19cc2c48f0f0c660c9c04d868883ab17fc339805d032e07542ab8589056b0d841e287c683ab17fc02e8673032e08f47718f0f056a075418842b59cda187409984f883ab19cc2ff805d032e08f418a8e6d03aa141c0af853f082e077e68781d7024d075618a8e6d0962343c28284e3024d065e2c683410b1618cc63c409b9a06187202ec05d09fa17fc04d85df0bee03a411884eb032d026e02e85ff032e128c15a405d80ba13ac27e85ff0136177c2fb823101d1026e2ff809b0e4e03a204dc315024e04dc29d823d013639b40ea8f0f0a520bfc018848483ab0174339841b026e14ec0ef85ff062207540af81590d160d2487c8516883718fc23b858883ab07542bf83c50c89017617085ff00ba17c42fc81df0cee39b420d823b0b0a15f45238635095622140f1811b094d03a62dd80e8894f40ac008441b8ce604dc18b405d8bfe0c543398e6d0136017409b853b047a106c2c4846b00620f142e089a505fe121409343c5878a1872242c1e30236058a1e2ce6d0c3e))) (q (q (ReplayFast.packedGroup 6 0x13d65be85f30592187434d8fbf0c7a13d4193429d84d235ec3d740ef85c23dda03dc29d01de01ec0bbc26902ee0ca22eec335066e24422edc5af134e16dc54745cd89ae0d322e4c5650025171e19b897885e30f9c17841e98cde07a22e1c6390ad1170620586148b6328c419c891a8b270cdc49841f5866e23ba0f0c1e103e916362c6891c85c70b8c48b458d86720cdc51945899d4e0a8a2c3c1c71a1d160e33885868aff053c37e457da07a01aa2bac4c51e6515ce2fe8b868acb02d428a4559977224e4240455784be215215cc2b91415150e3008d0e8a7f14fc4a68421129d14a62948b228a831f5c5cf45298a522caa29fc41f083a257229dc53b1656197459b453b8cbe19845e045378b9a2e4a296cbc517ce122c5d3452b80c2090a294c48b166102360468a0913f2122c4f9450b92fe2564245896488a33f84035424788a2091a0bcc50f02f11406013838114fd13f627e8a6109fa1402284c0c1175d141e2ef90ca8a0b12344ac44d592c20e1c4c143cd82fe137421983cd09a90da632183688a0739c45f045018666243a27ec339129104fe09f834a86030f242ee41019046040418084ed179113e676387f287170e2c036448f891e0eec1d783b51a7d13964378ce519d5134e2aa842e89a33604667839b1afa0004268818d1b6510be431842f005d13466de839b1b7d123e24783ab0766353a258c9a90b662a42256c5f11b6a17b452e44938926344a253c4a70aea15dc74244a79c9215cc72944939c920e84726448f9d420ee46a0448580a60e020fac1f50a650bd67398df505ea394222fc2811f0d0da6320836888ab41ac2e485c088a30acc34d44478966393a221c0430521069678a8f79021a069221bc0431a2510d678c84fb1c06343a0e5c1cb1586124c563442d89da07fa215c32f158d109e19a802086470c1419184cc88370ccc471431399ba14b43dd421996aa19a410c8a2a83031444687402380460602144c54d0625030e14480c286071964181412f804a04ba20bc4111da90d962a8836484c30d7c130441380b21bca0dac1b50dd90dc60608370836f06dc3ad412f803204ba1e3c0eb177d0f167368bc284d739b4135423b84761264249894c86f3186474d437595b20cbc5a943619bc62b220d2c36b03490cb65ae832f15dd041679b8104862b0cdc47442e3866e23fa0e5c499091e2b5a0e0c1cb05c616742db81c085c70b8c2d282b4861725f419b88748587171c3b8894085770cec4d6423f8932124c5c042258306087c26986431bd9087e0c184d4840b0a0419241818056005c135851b04ca060468741d7976a134a036c63700d9026e5b5809a824f1944093417582d2238419a88e282d30cdc19c899e824f194c32a8b2881ff0b342ed406b81fe2614035828881ff01ac196806b0b76168c0e040e9838e140a035c0e90b6a16ec0358e95066e380447a40e980d6346c07488b100d503a607480fe824b3c246cc411f909234ac1d38e7e81ff16bc08f40e981fe4104202806b0e2e1c9c2d785bb02d2280c07489fb0caa127430940ff801601ac07f90fd218e0dfc53a854d1cda104c16181d70bf240c419240ff81fe346c03540ff802216bc07f40bf866e26e2035c1250a9a049c74a85bb0b6a0de44f880bf0016274419b88f503ca159c1b5833711ea19540358679021a1e4487c87431ef227fa095c12b06160ce4492412782ea04944c285bb024e26bc0f8c33711cd075e30f878103ad05d60ba81250576431a0ebd0130b1905d609290fd218e01540b2cf83040a0c92092c1250cee11fc2d78165023f047c18a4169801616ec4e641659cda2cfc82082cd0bf20d440ee8540824b16ec2d789a7066a26e208fc5bb043d03fe2dd803993720cdc478403782a605641a7400b824a39b400580ff007200dc53a872702d219bc324811f14da088c187842b0a52059420b864480730fe426f823f095a00e208fc037001619bc07f8169146e08140ba83f90e4e07c408f4133888e1bda08fc66f023e1a74099851482eb13640eb856506c105a607f81f1001619bc01b8e6d0ada0dfc1bb82250a5215a487081690aa620a40ba436586ea159a0f1c1e3034d03fe07f81259d2a002c736842d065e049218bc54d21d60d5c6fc41258b6a0f1208fd08d062d03fe07f81f11cda002c01b87270cde192408f856500aa0dd4294864507f208f433790e10d3a0d94092843700520c3c1e341259cda143c1ac85330c4a037c352411f87f208f4393866f0d3a19242b3811f0aa2072409244178c8205d207fc0370ad203fc098800b006e1c9c2a9830f0c8219bc18b41cb9d12072a092ce6d06b21894002812487f317ec87043c58b76278a1bec33511150c2e19a812a801716ec005406b8cf21e443a1856706d6110a005c00b00d60c641be406b80163a54035860306150df61858e9486f316d424d89f086170cbc2da89e2839726ec2ce89be80d7002c03581ca85c7263419b8b04856b0cdc47a41cb8b7616d42d18a16811b117c046406b806e1534736806b14da159c15a8a7503950ad601b854d0ace0dd433b830b096600dc2a6806b0ad2088c15a86730c9239b46fc852907f231e43f942258a9a19cc7368f8106fe0ddc17141cb8a9a0dfc0e5406b806e43f42a6856700aa19cc324806b044a3ce41bc406b9cda3ce402a806a856b00dc2a682b50acd) (ReplayFast.packedGroup 6 0x386c0a688871bde1b1c7a98ac4806b00cc01a82bf054500d60198e51031a2e9401a418d9f8e116401983d107b239346c880cd07ea02246f78ba50491022603980f11b9600cc07981bb0e3e24fc14986e301121b144438e1a806b344c7e3845901e2372c01a8e0d07a20f6472682491b2203346f7818f031a021a15fc4c71c9e0edc108c3d11c99074e36c8938822b03c46e58193007610146f780f3035a02c422c81d30dba045421c888700ae1b0c28e848b0e72393c2598211057e392485d839083a703c46e586c7110d02c60788dcb00bf03cc0c9803b158a1b8c77386db0daa044a01fc0f11b960ef41e883d5088e391c6c886c70d921b1403980c91ea61bfc01f8e0d00be05347e38def08b22b1201fc0f11b96122420280f503a600fc710824b0161017e0788dcb00be071c26583bf08b211c45628dee80bf392402f80f11b9600cc72883ff0362100c367893f052637bc0e285c488b70e64723444b81e2372c0c580f51c9e3e5c1e88e46888f03c46e583d5110e3642209c0f11b961bc47c5440f896e438a201c45b08c602c47274401a0263f1c7f343fd875e393a1cbc3971c9d0f9e1dc8d12856f131c72840f181e2138406d42a3974a344a14cc3a51c9109267268d13076e124c23a8e4e8397072c308418da012092a07ec2931a1d03c607e81571a2603c410340fd81e20924723818d1c9d03c607e8e4900a603c4727815704ff0e9c68940f180660e9407840fd80a63fc46438f4904fe04ec07e8ec70a9a218c1f386651776111a13fcc871d79092601982b6845708ac28940f180de344a073c27d0b11038e1d18e4e81c30ecc68940db990e1a22019c0331c9a036c1da8e4e81b700cc72680e107720eac6898e4701ca036c071901318ca38fc6c88e1b08ea394430b8523036237bc02d80e701d70a6472240e7806639341fa8073018a103a070c0331c9a0e7c72440b1829a37ba019c0ed01c2039c71f8d911a2600cc12d82a2806700cc72980e71a2603ac70d80e11b2203b471f80b1190e0eec72782491b960964103844b1d8e0d5c80980530b0215ec24f846b01e1096668983a71c91092635d86c504fe2b82019c0e71a2600cc103c3b31c8d06361d88d1281e30f9c12c403381e2392420080ed1c7e0a6c0738d1301c236440198073018a063412d8412831b03ac70d81af1c8903c60768e3f0536039c68980e11b2200cc03980eb1c3603140588c8706ae404c1c68459031a319423a846b1ca237bc20181b108261ab412480f1040e1a0a0c6d01306ae0e340768e3f0536039c68980e11b2200cc03980eb1c36321c0c68ff51bde11dc1fe83d11c9511de0d6845906ae031405884130d5a092407884770d0506360738d1301d6386c727845901da38fc14d805901c2364403980c5016a3944290840303623d3c8218189031a12d42ac8e0c8ddb0d6435241a982fe06a2375c23f00211b96692858a8daf270430cc33711ed137e246887288af1efc588426f89be115a00fc26704de007a27cc61909f21b5c81b8b0703ca263a370c265051908ce0118d0f030e2a5a0d5d03904d22c9c6bd82330c7a0ca434e8ecb03551b5e5ff85b9143113e658383351529123e27c848e85f713cc87d82fa8dab1b2419a8ae0821718fc320810a8da712d428941b7896e06da32fc65f1479173618c86d305c23b4c873834f037e1732368c6d117d91b4e81a826d169e0c6436946d18da2292c6a88a3c8da70d3416a81ef21a91b465088a4b15210e2e5ba8800804f009c1c5842e8d9b339c5c342b38a9a19946fc889f05663b8c5e746c1a18e319411b46bd863e018a285c223044200ba11dc23b0a1519a6334825b04a2345a334cd2304a6390210cc2190cd22adc10b8a5a88ab3c1422a46b99a5234bc25b8cfc8d6f2f4c597822f1401139677284e48d6305dc14e46ab9aee190400644798a9e09a43e2823304d511de23c8477040d0b5e06080b505ad1a9e2cc88f28ca319444ee45098a12061c19340b3999e02cc1d08d8085cb0b9478043ff9c920ffc72840b38166382c059909b1b6d1a6684a83248bef13bc2fb40fb94da00bc11180fa8d230f2c41c43eb86b20faa0ffc36b03fd1a3632b88ce8d070154017468189de1312293c4f3098908b61168f8d0acd131629388c110b512ae2b3856900aa12aa120c241098a04e233ac11113e5197e5388111121d194e66e87bb06d60ef4531465186de275a327c5152199189e2468626813b027417d4627883a197485c43ed9f8e404c1f6461996de0cbc583461396ee0cbc588461195ee3474568437386e60042305c18b1ef5115617084548433157c10c45d9860e1762304c2671e19181e6f883f903e70d640f94501802a1402256c0c10c190f262aa84ac86e7314c2ff837307921df2300c381090a37822edcf3b066a176a29bc3c9005d0fbe0af8159205508fe27490450c01068611f8536822f05ec08b81a082ef05dc1f7460382363782300c3cb0ac500b60168df28bff14bc137826a8bfb0f2c22945b18b620cdc48185b0867f0cfc797818b108117de279895c805700ac0c340cf8666033a2f9c9b30b362b6a27ac4f500d517b60c08f648bbb25dc19b8aee8ab717744944301945e0ce448c42338ab60c020f1ce5f03c506ae03e8232807f06ac01f40059d4a001215cc677001601ac27a8d49057217f42aa8ce70bb1)) (q (ReplayFast.packedGroup 6 0x1af406441918b7226da0c7c18f136d034e3a1875301a5063e0c785b915e9063e064818f15e202a40c886471d7a1cc20c8c06b15ed063e2d389b681c7038c01040c9936e032457a819b0b422bc2064c99b0322068481e818f15ee153c2c8819b0636101c5528af1136e08bc06441a1936e066c578859b15dd066e4cd819b031e42ec57b419b831e0c7c57b4195864203820c7c18f17c90646008858c831f26142c6418d8b4a2bc20c5c2c70dc1062650e802f0949059e117800f025321f41a641158bc60bea089c041079d043e102861e82170b6c3134109945a15a207ec5310c4903e65ac861c817702ec30640f793a6279419d8a2681eb13e41c389f881bb080c06e40f3945226b44d0821d139903c64d58a131526085c58040df8da231ea020c4db033601041924093821e073c10c404180820f2c04984cb1769024e049804107960374107832681bb09c471d8d3c8083136c34484db0c6a087c02080dd0d49010631a84db043e010406ec41509fe004c30f40418c6a158c04984db0082037c06e837a8127136c07882250dee1a2485a808501e60a44145809304ca004c1ac862081e703c426d86890dee42d4112819104ca0a1437640f181e2136c265844481e317f45da84db03b503ae5bc802081c7177c1a340e1845e003a06dc54d0ace404c11b40d3883e0692017c02f143903360d0852c818f34c41278e6681632b1c81d807f81a603dc53380c7163e02c406d894700fe0b34066828b19ce032203fc0db01c201fc5c740e1963e036c4a380f714ce02c4063831f001e29b412140db816224dc06340cd819a034e18d80c6819b2c7c4a38869018e032618f800e818f2e5c07b8a6713da01ac2db85a5172a02a45c840b188562d02044c4dd035101fe5c88595172901f62ed8a5280b7091433590de80af21a401fd095206900d6008838a8067371c6e7825519bd00be2f285e3142900a605c81c7021600ba007c00f1a26081c01f835701a6003c689803f0052392c0788dcb0066015c726901300b637bc1ef8d91018e0eec72780351ca20fec0dd812901121b8c70686ef081d016e00780da80af0f9c007c211001e393c02b80cc801f003c1514057801e386c0ae8f3700f900fe12c8e49001e386c0ae80e2801f003c02b8d91007e391c6438eac807f003c02b8d911c9a0eb421b400f81fa391c07080f300fe003c0148e4b007e0fec0d8807901e2372c064805b01f101fe07e807d87fa391a007c033001e11640848d1300fa3634724407d880600fa007c0b11bde03c46e5800f01ea38340e2807c801f003c14f8e44801f02c46f780eb1c7e01fc0078e53054e3912007c0291c9600fc1fd80f11b96003c05081c50a3a38340c581b68163042468980b101e5042610380fd839a03c407e8f3702c503f679b80db81b6344a03ec07d006603f206dc3bb074e393c7248475202500fe01f8e51039a042406d8e4c821300fc72783bb1a26042479b8e46821300fc1fe40f99d1e1b3a06dce4f01e20ea41ce8e471c923fd40b3403f9ca200fc06d805701e6124a06dce51007e392406d845a81e7010c6c840db9ca200a4725803f1c9203c46e583df1b2203240c9827f029a37bc0da811480af03c46e5819300ad00fe0e6846d006603c401a8c6500520fa420083e509b60e3c75f403588da14c420c8ee320c603e426d8275217612ca014c029006a042415b4035806a36440798e1b01e2372c0c9805701b600a401f90bc821303cc70d80351b2203c46e5819300ae00a47e381290dc61b14223405b80b601646f7814d1a2503ce014815d01b6038472340db805203c46e583d91b2206347e383d100ae064c70d815d092503361df8e4c805300a46c8803587b6036a014ce4f01e2372c04180291c36064c08980571ca200d470683d11c8e10ec0668def01e61fe2066c4cb03a500d60148e1b01e2372c0c9805708261b7422540299c9e00a468982990052344c72783b1006a391a014ce4f01e2372c019819506be0844723843b00523b8c76080cd028a11646f781091c1a22dc7d0824a82133bac2aa8081037e14d413685d8805306540788dcb190e015c0c4818f1c1a06fc0a2835f1f8e0e34014862b06c6061a014c35f071a364c7e380810052005c08481070902134c59941958366391c1e8819483670e5c724419581e2372c0ca8056822703c46e5803b1c9e03240d881930a423f6a066c0f11b96393c643803307a2391c21d835f071a364c7e38083022639441b180cd0832147429c8e8d1c35033672880f11b96393c723843b1006105c7e490c70a0616bc5cb83b10a4203346894113896a03c46e5847b099637bc70681b304c5015e1d5821101e2372c02b80f31bde0eac2498249202503360a28e1a80af0afc72683e709120eac1b58e4d01e2372c0ae8e1b029a37bc1ea8e490226392c02b818d0199015e0d68056819b3934066851d0a46394412f8e0d036b03c46e5803b010e06d4722411387e6016c066803b00e60d5404387f90d8e1b0c36e8f530d461ce40898ac505ba0f0c23084650a9642e21eac3ab02ba386c0a68def035a39340788dcb18ca39442918056875739341d58e46877f0ea472342bf9c9e0ed472642a382ba386a07cc0f920c508460198ba4825303c46e5845908ea04a46f7418d806a084420284591c9203c46e5839d0926393c1ec815d1b22) (ReplayFast.packedGroup 6 0x39b40358025804a10940d540a38b6a2bb2047c24b0a5d00ee0d881930f4600ec19881d080ff19c48754079869e0d3473681dd0ac101de33586630b4213e200ec01d0cd618c472181c0803b007481b86310d12137433184f50715007600e8d4280eb19d44e0401d83de077473685330d3e18c400e407389f21adc0c684ed165603844fc404b8aee3a0a015ce6d0465005e0c38017005500de4cc89950bc62672012c6b104d21ebc593808f0652071c2a1400989d242fc0428688800f034c329876320a9000e001800b0332000c003859d0096155403a857d0212069400480731015002601b8009004a01d40d480730f4a06646fb85df068e1fa203ac1a9000e000c01b8009004a167402585a90f4a066440b842516f22dcc463400980e61fba003c0730fde01cc01287a5033200dc03a833b1bee33542ef800700ee0d1c03f4007804a1e440018eb30e4606642de8009000e029c05180a50bd61de47a98707046a3f9417b40778006165c3ff4075800601d42d1804a80eb01cc0da80730e4e202a012c17702f201d43a98199006e0d0c0018d1b031e009478e8089105e09d441a407580ea1d4c01b80770bfa066203ac037033a00dc198880d00f201d43a98735102a066419b823f0f7106a61988036833b0cc44084179865e00da0bbc03706620cbc4064077865e01da01bc0030b6a00dc0da80738b76000a01bc003001600dc039838302ee000c2d2806b0792012a0bbc0030fde1fec32a8d9c80e7000c2d785bb0ffd00de0bc803702ee01cc0ce85af0005067641e833720b61f42039c7910ea6000c03a8079033a16bc03988a2833b380400185af03ad05de0bb879101f61d4c4c280411fe222e403b419980d6000a0bbc847066e26143ee407780ea01e40cc4037806e05e2038c6b104d20a74194819d088100de3c8803700ee000c2d780710352230c0eb809902ed075e3e88337107906a601b879100ee06a423c8020835300dc3c88077130a11e445f4077800616bc3b7807900ee23242e58ebb20a218b402585df111e231c42986490ea601d403c84bf11560cdc72187e6806f000c2d787910ede01e403b81a911923aec828804b0bbe00dc44788c6806f075c4068985006d075e19c8335130a1ef20d4c1a9084e206a0d4c0030b5e06a440b87910ea601d403c8691102a1cd47f8881083530cd43f585b7000506664158735106905e600181790b5e21b20bcc199130a1f0a077d0e709864332001c0ef000605e43e18199866e209a0bcc0ef065e0092077cd97109a000c6cb832f10e101fe19887e880f7144c3c690a680e71cd443f401384d20ca2001c0031c2a004a01bc3370f71004e00982770fc1004e426800309c607b40bc90370dee236c40385ad1189000e038807500f2004c03d8003115200dc44487350eaa1d14039884d066e1f840f28351066a207c62a82cb058a043446985ed113501ce009807b0006213403c8075002601ec00188a9006e222439a87590f52237c039807f113603bc432865b0d1e177c19b87e103ca05e4593903711ae40fc46d407f80f6004c001807300f201d4454803711121cd43aa874d0e8a122c7788761072a0c0a039c01300f6000c45484eb09da13bc44d8f6511bd00de009807b0006213470083370fc1000e038831f00fe20d42ea8685095e21ec668888d063e191c03980771156144c279831b1d7a0d341a7803710b21f2c0a482f50222000c6e6407f8d0a12bc18f8cd10c8e066403f83371d7a1f2203fc4ed08420c7c6688685095e01fc3aa874d091242ec795804a833301fc3aa874d105e20ac27684df2176012a03fc07500f21cd4757887880f7004c45d88a100e2178445e831b10ba01ec668889080f7196c342848900ea01e421084f709821d543a2874d095e119c03f83871de61f6c025836b218e22ba009c8a500f6235c13b87e109ba004c008817f152e06640d488db0d12075c31b8ded0b1d06a60bf88df00ea01cc30785e3013210c41948b8d1b0501ee42682770fc201c41e6817f066a207c134807b1aee0a94026852482f30cd440f40139f1e09340be82770fc205fc2b18b6320ba05e4194869b002606a42e98a9a84ef0cdc426427584ee3abc0b783bd0d55009619987bc802b005401241818cda3d9428685111cda0dc42b0818103de0d42015c26b00560ca2138cf85052109b644286b2804b0094774826c8453113c114426d84523c62131c0810a6d097e00b80550d42139c0c3425993ca23dc0e78a08849f3c141fc8df106b2173c303862509ae0e22125c60900210926626868884030804239420388b2022c2798202844b339c43e828a843f197433089ce843b0e040278290842f0cdc4754211866e24b2032c32f00c9083e180833506b9081e33790e7206a43340e385c90d35080e276897483b7095407341d9858e17ec30f41d386ca00b20e2c60b189d0276245809c834343f401381a0837f0f2c11587b2823f199433d822d023d06de2058526836b26fc15a8ebd130a191c50785af1445049e093853a83673a5458841a983da0762013c54d0c9229b40848583085e0b8401341a5884a3e0c2b941a186ca0aca0cdc2e70681064614087d8821f0474087418d84f22cc207dd0b1208210541b2802301f503260cd8af70192063c0c88af5059a06346dc806a831b26dc0cd818d15ed066e0c7819115ea)))) (q (q (q (ReplayFast.packedGroup 6 0x198c01f8b4c80ff0194331866b09f2015c337866d0c9a01fc59c8bc705b610740458c030a9218bc3a3843f130a1efa045c6630cde2ce446e81b50cd613e429580e106420094711407f80ca005c03dc66d065600fa032c66300ca284433584f900f616845fb407b8cc601ec19b898901fe264203dc663198d0196032866300db19ac2cd84f880cb198c31883371d7a23da02bc66b0cda198c02b83f100ca13e403685950a8101b6331866d0396019403686df066a2a2c2458a7080db170c03688d1050206f43368663021501b6331866d0cde0194294866b09f201b403d822104860654046407b80da198c336866f00ca14a433584f9011a0c8411280e080db198c52980658cda198c0e5801d00c9015e336805700d616bc0d5809a80af19b433180570206033202bc5bd00ae00fc00b40578cda198c046866b09f2166c2a0404b8aea091a00ec2b9003a03ec052401d857226140258649003a1a7434d80e911f5012e15c8383057201ac0d5866d0c7a0c9c2ab8838808b2fec10e401d81ea16bc00e80d90dd604b200ece6d003a1a742878561037a0a74035400585e6013c00b800507060d1403d804b0c7618e433286670ace136c022404b809600141a2804f002e0e0c33f867d0d8205cc28c80c1095a03e2025c31f000a0e0c33f80411dc1001603f86850116052418d8f1120ce3a7c027831f0cfe18e42b48a370ace0d946cb813b00ae001400b804101b60e4c7038383001e2014036804b06fa2482045c07f1d3e013c18f867f0c7215a451b85671b2e04ec8518f1100ae04cc34282c902c607741ac811e80ff013c1c18389009e02f40b2903c80db080c04585f712cd015e02780170c3e0bcc78880db016e0474027861f0c4a005c1798f1101b6015c7eb83d11fc1015e7da85d31071013e3248689009e153c01f404f8ace00fc1eb800c808b0664115403f80e6013c036804500ae01fc320803e80ff0e0c25040579cda015c320854d0d31015e2b4802700ad01b673680fb00da3b0c7c9878880db070c1c1851700da070c07d83831f2613ec0fb8623004e16fa036c1c307061462022c38300e6013c02280410a250116027807301f63c4403680a1008604cc04a807f21660a34190847b004e3ed4022862280ff01fc039804f1e22028407d804302660254148806b06423ecc27c85bf094d0286788846d02c201fc03584f9094e02ec25685bf1a1e010c0c5406d9e22013c03680a108da01fc0c240a180da3c4453680fb012a0c8467a816b02da088c1e28a75130a048204aca6d0c920282036c0fb00e63c4402784eb14da192403680950642028678282e1095604dc14440958f9a05ac03589d3024627044f286af144d01b6788804f09d601cc07d8383091211bc2368471094601fc4c28095015e0564539806b13a62794513833b00d90256027847102c6013c236807f1e2203ec0f3832080db13e45048a2704b21a32027ca6d0c92013c17080951e0a12ac2a685510c7e3b946ca404f812a29b402782431cda009a027c0fb00d602540398a6d00da43f42b4856d0c7e18e42a8804f02663b944ab84871e22053c27c8cf501ee361a027c2911dca013c1e2848680db01ac04a80a12166009c0e990b3044601cc03640a1844603ec1c18281064a190c31e86410ace042413583570266121c23e814f212e05244c284f9001e129c0c680a111010426158826a812b03ec0e085690ace00fc08483170c7a199433990130642003c0358205103a02541288f371cca0e7c7314109838215a403981d3021215a40c8826a80db1494087403f94da01b401f824280db04242b381c919ce0c94135835700d907262b4856714da192478282e10ce63d0c3ab835a838315340398641023a19243448a830c3e08141ee856c80e701cc32086390d3a3b4c0ec8ded03e501ce0ec80731be239b40f9407381ea01ac2b3856903b203ec1c1872703821a747c68072838339b40848569070615942c381d30a35063612c84f9031a08bc58e81cf126902ee77480ba821708ec19b81ca81eb192478940a981522b6c19b8d9712c502a656d80a9177a0cdc4c28962815316bc27c402980522d242dc89d680c31534366858a805301840148b4480c32abc0308b470152281a06ec5551b6a29742f886471f9242ec67c8bf319ce0bfc13040618b7a275c030806b169501867e490bb063a12a406d85b3168500a62d389d6802f0e0c0d583891f1e1c9c00b822d01ba0184053802903560e0c2598bbb06d6061403589f901ea13e44e989f31382395c2b8810a830b01ac2d384f8802f06ac1c1801681bb15b40d580dd016e0c920bec1610cf903e607c861e80c30184393830e814f1c9c0148383049e39b432480a707f219bc2b590cd0632090425d864e82673b34679856c805300a4053c1ab014d01ce335866309f219bc336832110d2129c007869700e6012a014c0290c7215a40d5863d01ba0c92014c1ab0706005c38b817d070604cc1bb837f0c921a7428a81c91bca15a42a9844d005105f63248cd9070606ac0be87e5002e0c9431e818483570e0c081417d818217ec7ce40b1893a02c200bc66d1eca38b40be801106e214440c3897b002d02be32482f08007000c05741a994ba40f406141a59c3213e20cec2ab069506661e88a82831f071c62d417993d62b920bbce0506a1029e1c18388814b) (ReplayFast.packedGroup 6 0xc42c4827304fa07f463f40318036325c12a803118fd006604d86310c8e192c31a80b7007a006401d847d08222eec1d38cbc807702dc04d8411003200f401d83bb014100ee02c8019015e00f405b809b0c1e006c34386490c960f7c1ab90130a0212145fd804504b6027c0378c3f18ae032c01d8293078e31d204fcc830176312202cc019007a006c1dd8c988033016405b809b00361a1c32486310c6e191c325863502be02f404f83d107be1044267857f02b23b1c1ab8f49034e36d402280190a1102f601e809b016e01641d9815f00361924323864b192a31c420884b3029e11640ac8c6318a22b143718ee70d8a1afc443820b1ed230e463e8201191502be01e801b1936192432583a70766096c65f8cb71a0a0d5c6208bfb017901660618c6d195202bc01e80b70136031420881b10036324c06880590d0e191c32584b3028611d409a8e59049232841cd8c9f07a202941ac8ca3110e0a4c84386c2818b030c01e86490c96329c1d883a5193e3284029816c818700f405781490776329a05dc6470c9602ea057c03d076602bc278803d003619243258c93193e34141ab8bfb186a076c63d40bd81ce3212057c0b70136191c32584111776026c05b84110c8e192c2598ca6807b1a1c31886470c9618d461380bd181e00f4612848108ba2dfc6068bbb015e14f201ec0b7007a192c04d8647082212ca01ec0bd184e13c422c8c0f183606ec00d8c1902be05646088c0d01aa24fc37486a91e8a006c60c809b0c1e187c046856f0be217e42c28c15007a0a5c7488d4d0582304c60b8273206102f660d86870c8e192c0a781470282309429e8c0d01772dfc22c8bba816f026c058c01b0c4902be0a88c1a810b0ebc1d98c248107050460d406f8c96015c419403d8036094c1288c188063015400d8649044e400c1ef82708037006c04186490c8e030c23f80850be201ac258401b8c92191c06180af007a192431986310c8e162c5ef8fc70bae006c23f806b010a089c3688c1280370394037801b006102be32480af007a191c7e3864b20260eec05084b31b9211fa057c0af074e0ee465d40af8c92191c05b847e814b327c1ef8c3480d301a404940838c9209cc113808281430ecc65a409381260d4c60f409387320e9c60e4083810609cc04986490c8e11fc05781a900d61b446188c81008611a2049c273007a192432380a1011a11fc0d4861b00d62f7c36890130e02024a050c6490c8e030c07682a905aa186c01e86330c622f7c2c58fc7041241fa041c2730c92191c04180a1055202c407680a505aa02de30d8bdf018502c613980a1015f00f432486330c62191c23f80c3032e38ec3d8813c814b00f434383ec8143020c01e868701420fb405283a719e6305c13d8c128143020c01e868701420fb41cc80a598fe09ec64840a198fa09ec64740878c92191c0ea8100807b021c01e8319010e1924323800b0142021423f40a18c92191c11380de810f026c3248085044e02343188647010e31ec36885ef00d5021e04683c900d6192404282270c6618c4323864b0da2021c640861b0b163dd415e812f0127304c1d98c7c810f0ee41da8c1302c2320a01ec03d010e021404d40878c8e0c84324864b044e31ec368821901e60194078833b193900f601e830905ad00f631b803d05561f5201ec2ef08b2192404d808516b23dfc1138f0b05a6295c64680c5026e3aac0508c0b18263044607803d012606b461b80868143026c0428b591e16295c6468eab026e02847bf82ef0d0e029463983b718ea05640f188d8814b19241138f7f16b211640528c81186231741db828719061b8c0ac86c5110e3122052c6351e162d647558a570c9218c4323864b0da2024c02b86cb0af2046c0ac8cc109060eb47a48cb481431924113864b18da329460d8c7b075a0e840498c9f19421b2c1ab86008137191c04ac64908fd014e0298f48811b192432380c28117055c0ae80431009001e277800680fb13bc03e407f8ade059a03ec41f0d250026134800880ef107c27781ff1ef101960358065003a19dc03b826c80f7007433b8b4f047a01f203bc01d00ca11e446c4065803a019403b8677130a01f203bc06b130a1094505406580d6005c0564057893602c200bc0170cc619ac02b8d48802f019400b84112156187434b81e10419019600b86310812198c13680578706005e00b801d00ae00a419780170cc6015c2d7806b0cd62b2456581ab0b3a06ca02bc0170b5e007402b866d0c9a01dc032841f00f619e43c887970e861d4c3b3843d06d60cb420f808c80f7015c00b85af00ee019420f864d0cf21e443a1843d06d601ea032c01d00d60194331807f0356262c0d9407f80d601943188ae5066e3af44b54077802e007403580650b5e015c336864d00ee19e43c887970e861d4c3b3807f0f5610f41b5808b011b0dd421682c28117005c2d7801d02f101fe326866b00ae005c33c87910e8601ac032866d00f60dac7bc8ef10b3a2ec203bc017003a01ac03280570cda193433c87910e8620841b5807700f7114400b40778b5e0cb2036c5450a922fd2032c6390c76103434b87b2802f198c03280770366005c036807b15fd01b6331806d1381005e331866b09f227042cd801715fd01de331866b09f201942d089c080cb01fc0328663130a01dc30c407f80ca198c03f8ba90356)) (q (ReplayFast.packedGroup 6 0x2f642e7807320821c9c7f8801700461a7400e82d90b0e19fc194803904ba010201ac05901a2000433185cf0069016e393848e80b3034400085cf0712000431281eb0b9e38b434e82d11cda161a011c69d1bda14ca00ec17d0641000639380d10046000400e866f07f2029c170823d219a0c9c008834900b21324034401d80461c9c00e81eb048900760dc80228003008c0ec80010c7619bc02d4001800207640118727015a1a6c00e861b1d62101c145400183b2015c011872701a2137470080011be2423421a4001802e081c0004023808a008a02fc0390083030c001806d024e02dc6e840239fe2034402080bb0bd2015c1e980b5004600fc6f880c101721c9c00b869b0d3a186c0e185871bda190c1f083dd05220e441b4805f107e134404980d48177010405a80c1017202ec30d869b0d3e18f42c38326817701040608b7d0176063c17e40bb81a22df4008804102ee02ea020c0d101b217ec0f5866d0d3e010428a40d99cda0d6202cc1871772041c02c40d78d6a01cc85a40598aba016206ac8f109aa19a2049c6a7012619a2069c0170d39034617c83830006166439380c280570b340de805709b600ac81b408d9c020d0c057400380060232018c00300610336001881280db000c0364035800600d2065c0030dad00de001803680eb000c03a40c58006115a061c00309f102fe0018612817b000c1c540bb800613f205bc003078102c600181f8815f000c35940ab8006213a052c0030fc5028e00188f68143000c4bf409f8006266204dc003157d02660018aac810f000c568408180062c5203dc003133901de00189c080df000c4b2406b800624d2032c00312b100e60018021008a264a00ec66f219a0d2439382e1064e01cc02b8ccd01de01bc0c340038b7600744c2800303be3fc40324003803a03d400e8003007201ac00584ef068e177c24e8230800700e428e800300161bac0ba40038072127403b803909de05a400e851d1e4e18541b682310f221e5c20283f70bbe0a9c3a987671082035c0d7807b077a020425c84bd084605c437380030fe20dcc3da407b9df2218400888e880ef00e424c8f270f221e5c3a187530ece01dc0ba401d807216bc04d801d14263c9c04c81b500f61704005407b8b5e01ec478823f00d501ee2d780be803b16bc0328439003a01ec043409b893a00e204cc7970ece1e443a98743007216bc02280411fe223c4005833f13dd00e62d7803913720e0c06440398b5e0264501803b0071026619b8985070623ba04ad05b0015024e1cc83a71a2a0944690408d95fe0cdc0228988811343e400540879fe2021a029c0530015021e0358b9f06360d82042cab1066e011449d404b8e4e169c05440018002012a02dc00100b5020e000845480df00041724069800204e202fc00105410166000864480af0004344402b83de0774015404389b6002a00ec5af003a010c70088848087007433b806500d60d841368bd509360224021800b01a61e42021cf270f0d00762d7801d008a04b200ec045003a16bc021899700b2010c00d804500ae017c38b800a80bf1274793878f1d6a16bc30a85c11bae10142ef90331711016600d80450b5e177202bc5af0bba015c00e85af132e3c9c3cb8767066e014c00588410b82073481b898680a70004789404982fe002a022c0011d79010e2d785bb1371002e0008ebd001500f604c818b09d20b84782821307d500ee00084088063177c2f281a48037000475c4019802e0462005c00b066e0ccc55985b100322b9407d8aeb014603ec57588370636068455589b48033002c19b90288017246c49e801912e60c7c48d893d001600644b9801b217625b200dc92f11da0c7c03f40198b6216bc4b5804f12e216dc476400b923624f418d800b12e50006000801b0c3e026a000c019003600c4221800080633a6400c40018032010c00c803102aa052c0b0803d00761a1c323864b034e0114000804918d630c464181930a0a2dfa024c03b0c92191c368400180363124625827d0001011600c86490c62191c3258635152229c432f836f18ae314424680491e92120c53d403d8062056c00c403b806200640ad803d007613ac32580650bbe192402282310b6a01ac2d780ab0be22fe2022c49516fd00f6018801902c2055462b849b0c92192c2da806b0b5e168c5ce85f1173500ee01d864b00ae019401880190d0e18c431a81610296330c240806b037e021a01dc03100321a1c0b0853c806300c432380190d0e192c01d8ca107460e641cf8ca7194a055c259815d029a092422c8c6d18c2017c052403b8062191c00c86870c9600ec64f83af194e055c259815d029a092422c8c6d18c22b1437186c5110e010c61a403b803219243258e6e8063191c04a84110161006600c83bb0032026c05b8031181e104405d8083181900c600c8489024600c40428c1c806302dc00c84890136192431886470c9618d42088bbb0176120c0298c0c803300c4612801901260234324864b006200f401d8a870036306412b8c12807b006c04d83df0c4900ee325864900622a1c605801b1832026c3078c130522032c14b82950536305460b8c290be21ec2018c01b0c92192c01883b30032326465a8d0506ae30fc5fd825b01ce320a00cc0190136006c07e86470c9611b4259403180d2006c324864b074e325c05b83df1876) (ReplayFast.packedGroup 6 0x427c004868509121d043a4833711f223cc279838716b5003e001800d0061002e001800d1c2a002c18d89ca8017000c007800d002e006484f80090d0a122400d800b138e27544e788e5043e13cc1c38d8f0fbd007600180090d0a1224015400f80060034668831b139100360018e1519a2002c019800d006a2c92006c003003a003c0058e15002e427c004800d0b2500ce001801d1c2a334400b909f00120384054800d0b8d0076001800b006e005c342886910fa00740ae8153006500d60018cd1002e0034054800b00fe000c0048cd1213e0842006c5b90006002c01b8035000a005c09480390006334400b8019213e0024342848911a610743a08749007e2cec59a800d09e63ca201fc337007d00de03c8036807f03844c64039802e006c5d1807f164100de004800b006e044419a8017003629ac03f8a42806f000c01a8e1519a2006484f80090d0a122401b8039066a240448881b7120900e60018005213e04aa01bc017213e24240044035a13e00242d98079120d00c684f80091c2a07d2017c0670012006c0da840b047100ae77887df06de23c200ec19d0489006644e8002801b195c32c80a880170c6c0014009808a002449b80028013000c01786850912007400c80350012002c1c18fcd0192010c0158ae3001a02a2015c00308161a1424480311612045407182fa8017000c0048035001600bc342848915b22be458081b70071002600e800b001200ac57e4009800600d400c802f0d0a1224002838315be24945828b131f9a032432e84f3008600243a5874d0e861d4c3b281c511a500d67c780028063102c27690e88033000c005802f0d0a122400d8ac315922b2c0028383159e03240db831f00322b4a00ec0030036007418f8018803b000c005801d000a04b200ec003005e083c70a80c913fa156c0018685091213cc00e812a8017015c0018e1501920c7c01a836f0062000401780430da600dc0058e7a806f000c01a868509120dbc0218f790e821d440188001005e385436980c9063e42ec2af801b150e0f741eb83e31f1a24cc2f984ed1ef605bc01b8e3901161b2a01ac035006100e670a80c8806b000c00d831f00c60b8a018c003063e000c2cc85ab21762c12017ccd1000500962d585b91371008e0278b050b7226ea00ec40b0989006e74f8002802f42ec0014015805e00d450d400d88161a02005c4ed09de2b8a001cff1000500261c385f48007000c00e8038800701f401c801b066e000c012804500f609a40188087001201ac32d803f0142019403980230aaa00341de89550015000e022808700fa006c01c8017002a0604029869d0006032a01fc08700fa011419b801b007200fc00b80150302014c34e80a300070e142d68e051bda01dc001403f810e01f40048045066e01ac00d80a1014a00e4012807b04d200c401f82cb0146008c5bc8307011a0ca4147816f00960854314872105d900fe03e803900360094134808d051900e6022808700da06cc19b8045013d005600a8070806f01a435c83a11d06383c25b8e7c80130c6c2e68039006e0c6c0044039863601142e6903504ce439c18c909500820ab43d0830d02623404004803f08be00e4114813f08520f12020c319063600ac81a82650b9a07a40588605008a4254186800f0262002422f883f069637540a280c700e500de0438673206a117c022826721ce0b8401582af06320c440988d01006e088c02f4037878a01040414025808a021c015803700f601640228087005601d402280a5004a028a004c087005600240228081010e00240158045012643f402d800280b30284037840b00b1024e2cf80c2811b09a419282e705d2114c04b8262810f01140574081866e027a03ec045017901a60348e8680ef01dc704405f8006017c18c8f3b066e427c699405f9e76000c02f80be80ef071c1a8845f065101d6699800280cf00ec0338e1500e601d42dc80c480eb00ec70a806c80e701d4051406d805602f2033c10d04de041403340699d1612dc708405f8b5a033202dc3371a65016624882fa809f167c2d381b480170f2c005404b8306002a020c433001500fe26c800a807b0cbc067403980a2097a01ac56f031100be345802e803b16e403b4009806a06cc004801c806b408c02780770b7206ca012c5a1004e030a00ec02b015e0074218800b000200ac04d803b011a021c0648039007e000c2a38081004a026432d833b00fa256c16f4025807a007601d824b007200fc0018547000202041de8113176a0d9c1af84eb0f5a25bc193832921ce030c31e8bb701321dd432d8506801300740d9802b001202ba00ec077003a008e2d080c2803b09a430780ab006a02bc01280810062173404c865b003a002c2aa800d077a008c3d2868f09de006c0644035930a408a011c60f0156008c0408425004a030c0578595130a000a011c753003a002c134801b0192413c0b78328803b03d43fb4001800200d402b80d70c4a13ec00e84d90a1e034a00ec03501ae000431284fb1be2015c393801d00b6008c22483910249008e000803501ae187431284fb1be2007402d848901a2081c16785df17b2173c03990410e4e005c01181fb0d3a0b64275858706520974141805f0cfe05641c88d97016614fc02088250e9e0c2a020c04b11d50076068803501ae000430e862509f637c410382cf0bbe))) (q (q (ReplayFast.packedGroup 5 0x16840438013003b007c00d90c7011a02641ab80270141004e2d6809a8013147400f8009044e3ce485180931fc201540184009801e022400d80031cda0024019801d002605bc0248f2f09de1d643d4885b004a00ac347865b1542009c2d68aa68027000c00f801b008e0ca41938013005a1544673863d0dca008a004cff1001e022400d8009135a2a7c2d08aa9015a00ac0d1816f00923cbc27787590f521a52004cff11cda022400f800f009a011c0bd802f0a1600242d689b0808f3bbc023404d83a6007a023c05d00a201340238055033e02b405884e480bb39b4297402f82de00ba00fc05d010a007c4c2806a803f0174042809109d20c1404b84cd0c06045c154808b003e0c4a02ec5b9006e16ac02e832f130a01c202ec985137100ae2ef85e301d50096554833b00cd003e001800e803b3fc40158ad2800702242dc8ff1010600d402e8065011200942448003011e0cbc205806f0052027c00e4089808a0212032c065130a0212032c5b9130a00da02ec083016202bc04480a8808316cc031403d808a026a01cc045010d008601080390bca0194002805f0b36018a010c0390bce0084022803c8073166419a85e70bca177c1978041000a017423c8038808301dc5938040802f0fbc00b40b182be005a057c159002d02b600b815f010100fe19a803e81570cbc0384017808a005c00280a9810a16e401b4017802e00dc043859b0135029e48f833300bd01ce010832f00e500de01b841b00c501ae57e832f00d5000e17c8002801300241b0403d801200f2052c0dd0005001600280028147317c00140a18566000a04fc0090ca1026e00482c28133002478d409780120c8a049c0090711024600485d0811f002419e408d846e000a045c0091a4d021e004830a810b00241754083912a000a040cfc9000501fe33e800280fb1994001407b8012271203cc00916bd01de0048b6480eb00244a1407380122db2038c00913b901be004808480530024014406d801223f2035c00916cd01a60048b5c80cf002455c406580122af2031c009135d017e0048ab680bb00245b8405b8012278202cc0091289013e0048b1a8097002458c40438012276a020c00914b500fe0048a588073002452f403780120cbc0f840359e22000a019c009057626ba018c5ff011d00be16f804880570024014833b153d00762768f1e80370bcc001401980120de2007c00d0b720024048400d80120172005c8d90013000c18f8003213e0024668800d042e003400d909f00120c54001800f001a005c00c909f00121a14244800b003a234c3ef8005005e23e447985270369002e001800f0016198400680170032) (ReplayFast.packedGroup 4 0x26a003c5990002000c00280aa80030024000803b006d000600480190012000c01b8ff1001226c406484970002003400380948017001400140098006169c2d9800515f202042d980090662029c00b8a348013018c004804100bd002600280108007004c01b80030026002c004800f0112007c00a832f0032007401680230bbe178c5bc805a802b0024009801b065e01ea001cff10026002c004800f003e006c0018021002a00dc032802d0046272c4e789c70cae0092011cff10cb60cbc014802500850086009802108f20062010c01f0006089c1348b271d96066c19240139fe2008400d801f00260044016800b0012003c04485a1065e021c014804f00f2196c01240218026007c00882270112003c2ef80210bc62c9c0394013803e004411380090112003c19780130bbe178c5bc85ad00ed004e005800901120cbc00880130b5a01a2009cff10012007c007808900460cbc014865b002200b40098025808e01240b784ef12a63cba011c009065e006c00880890b5a012a008cff10046007403e800b0012003c00d8335065e00a401f80111fc2018401a836b0bbe0274037401180160024008833700d9008e0048089065e168419b898500e9002e02b84e3014601f404480870b4200da004c0090192028c03e802280130224004800b006e)) (q (ReplayFast.packedGroup 1 0x3fc40008029007a001c10d800500fa000c03f80a5091201141b7833700b2147c0294005800a00e2003c045006d00160228009000a004400340098b32) (ReplayFast.packedGroup 0 0x58001065e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27451 : (runProg 6 (evenMask 217) (s27451,get4 s27451 0) p27451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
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
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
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
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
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
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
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
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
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
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h76 h84 h90 h93 h95 h100 h102 h103 h116 h118 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s27451 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4170 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z840 65),(R Z5170 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1996 7),Z5868,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2866,Z7275,Z2866,Z2866⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4570,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,Z5288,Z1103,Z1103⟩,⟨Z2238,Z6382,Z2238,Z2238⟩,⟨(R Z3120 u128 128),(R Z7750 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z4928,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1370,(R Z5407 u90 90),Z1370,Z1370⟩,⟨Z2428,(R Z6783 u28 28),Z2428,Z2428⟩,Z3489⟩,⟨⟨(R u93 Z637 93),Z5041,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1762 u100 100),Z5757,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2656,Z6927,Z2656,Z2656⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4248,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z897,(R Z5189 u84 84),Z897,Z897⟩,⟨(R u57 Z2095 57),Z6006,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7437,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z306 7),Z4623,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),(R Z5318 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2271,(R Z6542 u28 28),Z2271,Z2271⟩,⟨Z3319,Z7808,Z3319,Z3319⟩⟩,⟨⟨(R Z491 u90 90),(R Z4947 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5470,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2461,Z6831,Z2461,Z2461⟩,Z3563⟩,⟨⟨(R Z701 u94 94),(R Z5058 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u36 Z1825 36),Z5779,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u52 Z2673 52),Z7012,(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4295 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z966 u84 84),Z5209,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6090,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z7581,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4675,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1205,(R Z5351 u90 90),Z1205,Z1205⟩,⟨(R Z2321 u61 61),Z6674,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3357⟩,⟨⟨(R u76 Z575 76),Z4985,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1579 u29 29),Z5610,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2505 u128 128),Z6859,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3707⟩,⟨⟨(R u71 Z736 71),(R (R Z5086 u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1893 u38 38),Z5809,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2735,Z7077,Z2735,Z2735⟩,Z4070⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4351,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1046,Z5245,Z1046,Z1046⟩,⟨Z2204,(R Z6194 u28 28),Z2204,Z2204⟩,⟨(R u57 Z3034 57),Z7668,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4904 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5388 u90 90),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6740,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3422⟩,⟨⟨(R u76 Z592 76),Z5023,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1700 65),Z5634,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2576 52),Z6889,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3758⟩,⟨⟨Z794,(R Z5123 u84 84),Z794,Z794⟩,⟨(R u102 Z1965 102),Z5841,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨Z2826,Z7155,Z2826,Z2826⟩,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4184 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R Z5176 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z2036 36),Z5872,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R Z2875 u103 103),Z7300,(R Z2875 u103 103),(R Z2875 u103 103)⟩⟩,⟨⟨(R Z270 u38 38),Z4583,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1123 u94 94),Z5294,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2242,(R Z6414 u95 95),Z2242,Z2242⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R Z7759 u28 28),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4932,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1381,(R Z5411 u90 90),Z1381,Z1381⟩,⟨Z2434,Z6789,Z2434,Z2434⟩,Z3503⟩,⟨⟨Z652,Z5045,Z652,Z652⟩,⟨Z1791,Z5764,Z1791,Z1791⟩,⟨(R Z2660 u116 116),Z6939,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4274 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5193 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2117 121),Z6026,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2940 57),Z7461,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z314 7),Z4643,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),(R Z5322 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u76 Z2278 76),(R Z6558 u28 28),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3326,Z7823,Z3326,Z3326⟩⟩,⟨⟨(R Z515 u12 12),(R Z4951 u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),Z5476,(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6842 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3609⟩,⟨⟨Z705,(R Z5071 u84 84),Z705,Z705⟩,⟨(R u36 Z1829 36),Z5786,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u52 Z2677 52),(R Z7044 u95 95),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4305 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z971,Z5215,Z971,Z971⟩,⟨Z2173,Z6114,Z2173,Z2173⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7590 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4695,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1217,(R Z5376 u90 90),Z1217,Z1217⟩,⟨Z2334,Z6713,Z2334,Z2334⟩,Z3376⟩,⟨⟨(R u76 Z579 76),Z4989,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1649,Z5614,Z1649,Z1649⟩,⟨(R u57 Z2518 57),Z6865,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3716⟩,⟨⟨(R u71 Z749 71),(R Z5093 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u102 Z1903 102),Z5816,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7091,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4087⟩⟩,⟨⟨⟨Z141,Z4434,Z141,Z141⟩,⟨(R u93 Z1058 93),Z5271,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2212,Z6218,Z2212,Z2212⟩,⟨(R u121 Z3048 121),(R Z7698 u95 95),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4911 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5393 u90 90),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6744,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,Z3428⟩,⟨⟨(R u76 Z596 76),Z5029,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1706,Z5641,Z1706,Z1706⟩,⟨(R (R Z2608 u116 116) u118 118),Z6893,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3763⟩,⟨⟨Z798,(R Z5148 u84 84),Z798,Z798⟩,⟨(R (R u102 Z1973 102) u118 118),Z5850,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨Z2839,Z7195,Z2839,Z2839⟩,(R Z4123 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4215,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z856 65),(R Z5181 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z2070 102),Z5970,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u52 Z2884 52),(R Z7357 u28 28),(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u102 Z288 102),Z4595,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5301,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u36 Z2247 36),Z6466,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7772 u95 95),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z459,Z4936,Z459,Z459⟩,⟨(R Z1390 u95 95),(R Z5415 u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2446,Z6801,Z2446,Z2446⟩,Z3519⟩,⟨⟨(R u30 Z658 30),Z5050,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R Z1816 u100 100) u103 103),Z5769,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R Z2664 u116 116),(R Z6961 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3859⟩⟩,⟨⟨⟨Z35,(R Z4281 u90 90),Z35,Z35⟩,⟨Z928,(R Z5200 u90 90),Z928,Z928⟩,⟨(R u121 Z2125 121),Z6046,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2949 121),Z7469,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4654,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z5343 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2287 76),Z6606,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3335⟩,⟨⟨(R u76 Z522 76),Z4959,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5492,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2485,(R Z6847 u28 28),Z2485,Z2485⟩,Z3644⟩,⟨⟨(R u7 Z714 7),(R (R Z5078 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1833 36),Z5791,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u52 Z2681 52),(R Z7058 u28 28),(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3947⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4310 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u52 Z977 52),Z5220,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2185,Z6138,Z2185,Z2185⟩,⟨(R u57 Z3020 57),(R Z7594 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4706,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1228,(R Z5380 u90 90),Z1228,Z1228⟩,⟨(R Z2344 u125 125),Z6723,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3385⟩,⟨⟨(R u76 Z584 76),Z5014,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),Z5618,(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2541 121),Z6875,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3733⟩,⟨⟨(R Z779 u12 12),(R Z5099 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u102 Z1951 102),Z5826,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2758,(R Z7130 u28 28),Z2758,Z2758⟩,Z4099⟩⟩,⟨⟨⟨Z194,Z4463,Z194,Z194⟩,⟨Z1072,Z5275,Z1072,Z1072⟩,⟨Z2222,Z6318,Z2222,Z2222⟩,⟨(R u121 Z3058 121),(R (R Z7737 u28 28) u95 95),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z387,(R Z4915 u84 84),Z387,Z387⟩,⟨Z1352,(R Z5398 u90 90),Z1352,Z1352⟩,⟨Z2406,Z6756,Z2406,Z2406⟩,Z3445⟩,⟨⟨(R Z620 u29 29),Z5033,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1732,Z5647,Z1732,Z1732⟩,⟨(R u52 Z2617 52),Z6897,(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3805⟩,⟨⟨(R u76 Z802 76),(R Z5154 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u7 Z1981 7),Z5856,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2852,Z7224,Z2852,Z2852⟩,(R Z4149 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4235,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z877,(R Z5185 u84 84),Z877,Z877⟩,⟨(R (R Z2081 u100 100) u103 103),Z5986,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7407,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u102 Z293 102),Z4614,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u7 Z1137 7),Z5309,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2254,Z6518,Z2254,Z2254⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7791 u95 95),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4943 u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u76 Z1426 76),Z5437,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2452 u103 103),Z6813,(R Z2452 u103 103),(R Z2452 u103 103)⟩,Z3545⟩,⟨⟨Z680,Z5054,Z680,Z680⟩,⟨(R u52 (R u36 Z1821 36) 52),Z5773,(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u52 (R u36 Z2669 36) 52),(R Z6994 u28 28),(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩,Z3864⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4286 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,(R Z5204 u90 90),Z943,Z943⟩,⟨Z2136,Z6070,Z2136,Z2136⟩,⟨(R u121 Z2955 121),(R Z7528 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4666,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1195,(R Z5347 u90 90),Z1195,Z1195⟩,⟨(R (R Z2316 u46 46) u61 61),Z6626,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3351⟩,⟨⟨Z531,Z4981,Z531,Z531⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5506,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2495,(R Z6852 u95 95),Z2495,Z2495⟩,Z3661⟩,⟨⟨(R u7 Z722 7),(R (R Z5082 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z5799,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R u52 (R u36 Z2685 36) 52),(R Z7072 u28 28),(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩,Z4055⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4339,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u52 Z986 52),Z5240,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2189,Z6158,Z2189,Z2189⟩,⟨(R u57 Z3030 57),Z7615,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4719,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1235,(R Z5384 u90 90),Z1235,Z1235⟩,⟨(R u126 Z2380 126),Z6732,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3412⟩,⟨⟨(R u76 Z588 76),Z5019,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1692 65),Z5629,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),Z6885,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3739⟩,⟨⟨Z787,(R Z5119 u84 84),Z787,Z787⟩,⟨(R u102 Z1957 102),Z5835,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7148,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z4107⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4555,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u30 Z1081 30),Z5281,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2232,Z6346,Z2232,Z2232⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7744 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4920 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),(R Z5403 u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2415,Z6761,Z2415,Z2415⟩,Z3469⟩,⟨⟨Z629,Z5037,Z629,Z629⟩,⟨(R u102 Z1755 102),Z5651,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2632,Z6920,Z2632,Z2632⟩,Z3821⟩,⟨⟨Z811,(R Z5163 u84 84),Z811,Z811⟩,⟨(R u7 Z1990 7),Z5861,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2858,Z7268,Z2858,Z2858⟩,(R Z4162 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4171 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z843 65),(R Z5172 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1997 7),Z5869,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2869,Z7287,Z2869,Z2869⟩⟩,⟨⟨Z247,Z4571,Z247,Z247⟩,⟨Z1105,Z5289,Z1105,Z1105⟩,⟨Z2239,Z6386,Z2239,Z2239⟩,⟨(R Z3121 u116 116),(R Z7751 u28 28),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z427 65),Z4929,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,(R Z5408 u90 90),Z1375,Z1375⟩,⟨Z2430,Z6785,Z2430,Z2430⟩,Z3498⟩,⟨⟨(R u93 Z641 93),Z5042,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u36 Z1767 36),Z5758,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2657,Z6931,Z2657,Z2657⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4254 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z909,(R Z5190 u84 84),Z909,Z909⟩,⟨(R u57 Z2102 57),Z6010,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7446 u28 28),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z308 7),Z4627,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),(R Z5319 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2272 76),(R Z6546 u28 28),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3321,Z7809,Z3321,Z3321⟩⟩,⟨⟨Z493,(R Z4948 u90 90),Z493,Z493⟩,⟨(R u93 Z1490 93),Z5471,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2463,Z6832,Z2463,Z2463⟩,Z3574⟩,⟨⟨(R Z702 u94 94),(R Z5060 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u52 (R u36 Z1826 36) 52),Z5780,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R u52 (R u36 Z2674 36) 52),Z7013,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4298 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z967 u84 84),Z5212,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6098,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),Z7583,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4679,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1207,(R Z5373 u90 90),Z1207,Z1207⟩,⟨Z2325,Z6690,Z2325,Z2325⟩,Z3372⟩,⟨⟨(R u76 Z576 76),Z4986,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1606,Z5611,Z1606,Z1606⟩,⟨(R Z2506 u128 128),Z6862,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3708⟩,⟨⟨(R u71 Z740 71),(R (R Z5087 u84 84) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1894 u38 38),Z5811,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2738,Z7079,Z2738,Z2738⟩,Z4071⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4362,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1049 u29 29),Z5268,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2207,Z6202,Z2207,Z2207⟩,⟨(R u121 Z3045 121),(R Z7690 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4905 u84 84) u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1276 121),(R Z5389 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2390 126),Z6741,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3424⟩,⟨⟨(R u76 Z593 76),Z5024,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1701 65),Z5636,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6890,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3759⟩,⟨⟨(R u76 Z795 76),(R Z5124 u84 84),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u102 Z1968 102),Z5845,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2827,Z7163,Z2827,Z2827⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4187 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R Z5178 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z2047 36),Z5954,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R Z2876 u103 103),Z7302,(R Z2876 u103 103),(R Z2876 u103 103)⟩⟩,⟨⟨(R Z272 u38 38),Z4587,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5296,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2243,Z6418,Z2243,Z2243⟩,⟨Z3211,(R Z7760 u28 28),Z3211,Z3211⟩⟩,⟨⟨Z436,Z4933,Z436,Z436⟩,⟨Z1387,(R Z5412 u90 90),Z1387,Z1387⟩,⟨Z2437,Z6793,Z2437,Z2437⟩,Z3505⟩,⟨⟨Z653,Z5046,Z653,Z653⟩,⟨Z1805,Z5765,Z1805,Z1805⟩,⟨(R Z2661 u116 116),Z6941,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4275 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z915 u90 90),(R Z5195 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u121 Z2119 121),Z6030,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2941 57),Z7463,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4647,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R Z5323 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2280,(R Z6570 u95 95),Z2280,Z2280⟩,⟨Z3327,Z7827,Z3327,Z3327⟩⟩,⟨⟨(R Z517 u12 12),Z4953,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5479,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6843 u28 28),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3610⟩,⟨⟨(R u7 Z707 7),(R Z5072 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u52 (R u36 Z1830 36) 52),Z5788,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R u52 (R u36 Z2678 36) 52),Z7049,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩,Z3899⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4306 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z973,Z5216,Z973,Z973⟩,⟨Z2177,Z6126,Z2177,Z2177⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7591 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4699,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1222,(R Z5377 u90 90),Z1222,Z1222⟩,⟨Z2336,Z6714,Z2336,Z2336⟩,Z3378⟩,⟨⟨(R u76 Z580 76),Z4990,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1653 u94 94) u95 95),Z5615,(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R u57 Z2525 57),Z6866,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3718⟩,⟨⟨(R Z754 u95 95),(R Z5095 u84 84),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u102 Z1905 102),Z5820,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7097 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4091⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4442,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u93 Z1060 93),Z5272,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2217,Z6294,Z2217,Z2217⟩,⟨(R u121 Z3055 121),Z7713,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4912 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u30 Z1305 30),(R Z5394 u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2401,Z6745,Z2401,Z2401⟩,Z3430⟩,⟨⟨(R u76 Z597 76),Z5030,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1712,Z5642,Z1712,Z1712⟩,⟨(R Z2611 u118 118),Z6894,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3778⟩,⟨⟨Z799,(R Z5149 u84 84),Z799,Z799⟩,⟨(R (R u102 Z1974 102) u118 118),Z5852,(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨Z2848,Z7198,Z2848,Z2848⟩,(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4222,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z859,(R Z5182 u84 84),Z859,Z859⟩,⟨(R u102 Z2071 102),Z5974,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u52 Z2885 52),Z7370,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u102 Z289 102),Z4598,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1129,Z5302,Z1129,Z1129⟩,⟨Z2248,(R Z6494 u28 28),Z2248,Z2248⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7777 u95 95),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4937 u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1391,(R Z5416 u90 90),Z1391,Z1391⟩,⟨(R Z2448 u103 103),(R Z6808 u28 28),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3521⟩,⟨⟨Z663,Z5051,Z663,Z663⟩,⟨(R Z1817 u103 103),Z5770,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2665,Z6967,Z2665,Z2665⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4282 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z938,(R Z5201 u90 90),Z938,Z938⟩,⟨(R u121 Z2126 121),Z6058,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2951 121),(R Z7491 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4655,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1174 71),(R Z5344 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2289 u100 100),Z6610,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3337⟩,⟨⟨(R u76 Z525 76),Z4963,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5498,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2487,(R Z6848 u95 95),Z2487,Z2487⟩,Z3645⟩,⟨⟨(R u7 Z716 7),(R (R Z5079 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z5794,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R u52 (R u36 Z2682 36) 52),Z7060,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4311 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u52 Z980 52),Z5237,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2186,Z6142,Z2186,Z2186⟩,⟨(R u57 Z3021 57),(R Z7596 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4707,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1229 u84 84),(R Z5381 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2345 u125 125),Z6724,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3386⟩,⟨⟨(R u76 Z585 76),Z5015,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u1 Z1666 1),Z5619,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z6878,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3735⟩,⟨⟨(R Z780 u12 12),(R Z5100 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u102 Z1952 102),Z5830,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2761,(R Z7132 u28 28),Z2761,Z2761⟩,Z4102⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4466,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,Z5277,Z1076,Z1076⟩,⟨Z2223,Z6330,Z2223,Z2223⟩,⟨(R u121 Z3059 121),(R (R Z7738 u28 28) u95 95),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4916 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1353,(R Z5399 u90 90),Z1353,Z1353⟩,⟨Z2407,Z6757,Z2407,Z2407⟩,Z3446⟩,⟨⟨Z621,Z5034,Z621,Z621⟩,⟨(R u102 Z1743 102),Z5648,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u52 Z2619 52),Z6898,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3806⟩,⟨⟨(R u76 Z803 76),(R Z5155 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u7 Z1984 7),Z5857,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2853,(R Z7250 u28 28),Z2853,Z2853⟩,(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4239,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z879,(R Z5186 u84 84),Z879,Z879⟩,⟨Z2083,(R Z5990 u28 28),Z2083,Z2083⟩,⟨Z2914,(R Z7413 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z294,Z4615,Z294,Z294⟩,⟨(R u7 Z1139 7),Z5310,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2256 36),Z6522,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),Z7798,(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4944 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1427,Z5438,Z1427,Z1427⟩,⟨(R Z2453 u103 103),Z6814,(R Z2453 u103 103),(R Z2453 u103 103)⟩,Z3546⟩,⟨⟨Z683,Z5055,Z683,Z683⟩,⟨(R u36 Z1822 36),Z5774,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u52 Z2670 52),(R Z7001 u95 95),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4290 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z958,(R Z5205 u90 90),Z958,Z958⟩,⟨Z2151,Z6074,Z2151,Z2151⟩,⟨(R u121 Z2956 121),Z7547,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4667,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1198,(R Z5348 u90 90),Z1198,Z1198⟩,⟨(R (R Z2318 u46 46) u61 61),Z6634,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3352⟩,⟨⟨Z538,Z4982,Z538,Z538⟩,⟨Z1560,Z5507,Z1560,Z1560⟩,⟨(R Z2501 u128 128),Z6856,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3663⟩,⟨⟨(R u7 Z723 7),(R (R Z5083 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z5800,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R u52 (R u36 Z2686 36) 52),(R Z7073 u95 95),(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩,(R Z4058 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4342,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u52 Z989 52),Z5241,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2194,Z6166,Z2194,Z2194⟩,⟨(R u57 Z3031 57),Z7624,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z361 71),Z4723,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1239 57),(R Z5385 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6733,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3413⟩,⟨⟨(R u76 Z589 76),Z5020,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u65 Z1694 65),Z5630,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),Z6886,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3752⟩,⟨⟨Z788,(R Z5120 u84 84),Z788,Z788⟩,⟨(R u102 Z1959 102),Z5836,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7149,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z4110⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4559,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,Z5283,Z1082,Z1082⟩,⟨Z2233,(R Z6362 u28 28),Z2233,Z2233⟩,⟨Z3107,(R Z7745 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z418 65),(R Z4921 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1364 u28 28),(R Z5404 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2418,Z6764,Z2418,Z2418⟩,Z3470⟩,⟨⟨(R u93 Z631 93),Z5038,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u102 Z1756 102),Z5753,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2651,(R Z6922 u28 28),Z2651,Z2651⟩,Z3823⟩,⟨⟨(R u1 Z814 1),(R Z5166 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1992 7),Z5862,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2860,Z7269,Z2860,Z2860⟩,(R Z4163 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4182 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z845 65),(R Z5173 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2030,Z5870,Z2030,Z2030⟩,⟨(R Z2872 u103 103),(R Z7297 u28 28),(R Z2872 u103 103),(R Z2872 u103 103)⟩⟩,⟨⟨Z268,Z4575,Z268,Z268⟩,⟨Z1108,Z5290,Z1108,Z1108⟩,⟨Z2240,Z6390,Z2240,Z2240⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7753 u28 28),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4930,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1376,(R Z5409 u90 90),Z1376,Z1376⟩,⟨Z2431,Z6786,Z2431,Z2431⟩,Z3500⟩,⟨⟨(R u93 Z644 93),Z5043,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u36 Z1770 36),Z5759,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2658,(R Z6936 u28 28),Z2658,Z2658⟩,Z3833⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4262 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5191 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2112 121),Z6014,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7448 u28 28),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z309 7),Z4631,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),(R Z5320 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2274,(R Z6550 u28 28),Z2274,Z2274⟩,⟨Z3323,Z7812,Z3323,Z3323⟩⟩,⟨⟨Z509,(R Z4949 u90 90),Z509,Z509⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),Z5474,(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,⟨Z2472,(R Z6840 u28 28),Z2472,Z2472⟩,Z3575⟩,⟨⟨(R Z703 u94 94),(R Z5066 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1827 36),Z5783,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u52 Z2675 52),Z7015,(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4300 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z968 u84 84),Z5213,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2166,Z6102,Z2166,Z2166⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7588 u28 28) u95 95),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z334,Z4687,Z334,Z334⟩,⟨Z1210,(R Z5374 u90 90),Z1210,Z1210⟩,⟨Z2330,Z6698,Z2330,Z2330⟩,Z3373⟩,⟨⟨(R u76 Z577 76),Z4987,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u30 Z1609 30),Z5612,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u57 Z2509 57),Z6863,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3710⟩,⟨⟨(R u71 Z742 71),(R Z5089 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1897,Z5812,Z1897,Z1897⟩,⟨(R (R Z2740 u54 54) u61 61),Z7081,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4082⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4363,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1051 93),Z5269,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2209,Z6206,Z2209,Z2209⟩,⟨(R u121 Z3046 121),(R Z7692 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4906 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1277 121),(R Z5391 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6742,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,Z3425⟩,⟨⟨(R u76 Z594 76),Z5027,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u65 Z1703 65),Z5639,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,(R Z6891 u28 28),Z2596,Z2596⟩,Z3760⟩,⟨⟨(R u76 Z796 76),(R Z5125 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R u102 Z1971 102) u118 118),Z5847,(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨Z2830,Z7164,Z2830,Z2830⟩,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4191 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),(R Z5179 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z2048 36),Z5958,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z2877 u103 103),(R Z7322 u28 28),(R Z2877 u103 103),(R Z2877 u103 103)⟩⟩,⟨⟨(R u102 Z286 102),Z4591,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5299,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u36 Z2244 36),Z6438,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3231,(R Z7763 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z440,Z4934,Z440,Z440⟩,⟨(R Z1388 u95 95),(R Z5413 u90 90),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2439,(R Z6796 u28 28),Z2439,Z2439⟩,Z3506⟩,⟨⟨Z654,Z5048,Z654,Z654⟩,⟨(R (R Z1813 u100 100) u103 103),Z5766,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R Z2662 u116 116),Z6942,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4278 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5198 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2121 121),Z6034,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2945 57),Z7464,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4650,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1165 71),(R Z5325 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2281 76),(R Z6586 u95 95),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3328,Z7831,Z3328,Z3328⟩⟩,⟨⟨(R Z518 u12 12),Z4957,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),Z5482,(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨Z2481,(R Z6844 u28 28),Z2481,Z2481⟩,Z3611⟩,⟨⟨(R u7 Z710 7),(R (R Z5073 u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1831 36),Z5789,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u52 Z2679 52),Z7050,(R u52 Z2679 52),(R u52 Z2679 52)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4307 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u52 Z974 52),Z5217,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2180,(R Z6130 u28 28),Z2180,Z2180⟩,⟨Z3018,(R Z7592 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z338 7),Z4702,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1223,(R Z5378 u90 90),Z1223,Z1223⟩,⟨Z2339,Z6715,Z2339,Z2339⟩,Z3382⟩,⟨⟨(R u76 Z581 76),Z5012,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z5616,(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2535 121),Z6870,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3719⟩,⟨⟨Z758,(R Z5096 u84 84),Z758,Z758⟩,⟨Z1914,Z5821,Z1914,Z1914⟩,⟨(R Z2745 u61 61),Z7115,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4094⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4447,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u93 Z1064 93),Z5273,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2220,(R Z6310 u28 28),Z2220,Z2220⟩,⟨(R u121 Z3056 121),Z7714,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4913 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5395 u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2402,Z6747,Z2402,Z2402⟩,Z3441⟩,⟨⟨(R u76 Z598 76),Z5031,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1720,Z5643,Z1720,Z1720⟩,⟨(R (R Z2612 u116 116) u118 118),Z6895,(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3782⟩,⟨⟨Z800,(R Z5150 u84 84),Z800,Z800⟩,⟨(R (R u102 Z1975 102) u118 118),Z5854,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z2850,Z7211,Z2850,Z2850⟩,(R Z4130 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4223,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z864,(R Z5183 u84 84),Z864,Z864⟩,⟨(R u102 Z2072 102),Z5978,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2888,Z7373,Z2888,Z2888⟩⟩,⟨⟨(R u102 Z291 102),Z4602,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1132 7),Z5305,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2250 36),Z6502,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7778 u95 95),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4939 u90 90),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1392 u95 95),(R Z5417 u90 90),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2449 u103 103),Z6810,(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3524⟩,⟨⟨(R u30 Z669 30),Z5052,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u36 Z1819 36),Z5771,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u52 Z2667 52),Z6978,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4283 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R Z5202 u90 90),Z940,Z940⟩,⟨(R u121 Z2128 121),(R Z6062 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2952 121),(R Z7512 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4659,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1193,(R Z5345 u90 90),Z1193,Z1193⟩,⟨Z2295,Z6614,Z2295,Z2295⟩,Z3339⟩,⟨⟨(R u76 Z526 76),Z4964,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5500,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2489,(R Z6849 u95 95),Z2489,Z2489⟩,Z3649⟩,⟨⟨(R u7 Z719 7),(R (R Z5080 u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u52 (R u36 Z1835 36) 52),Z5796,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R u52 (R u36 Z2683 36) 52),Z7061,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩,(R Z4049 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4330,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z982,Z5238,Z982,Z982⟩,⟨Z2187,Z6150,Z2187,Z2187⟩,⟨(R u57 Z3022 57),Z7613,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4714,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1231 u84 84),(R Z5382 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2346 u125 125),Z6726,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3388⟩,⟨⟨(R u76 Z586 76),Z5017,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u1 Z1672 1),Z5626,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),Z6880,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3737⟩,⟨⟨(R Z783 u12 12),(R Z5101 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u102 Z1954 102),Z5832,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2764,(R Z7136 u28 28),Z2764,Z2764⟩,Z4103⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4467,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,Z5278,Z1077,Z1077⟩,⟨Z2224,Z6334,Z2224,Z2224⟩,⟨(R u121 Z3060 121),(R Z7741 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4918 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1358,(R Z5400 u90 90),Z1358,Z1358⟩,⟨Z2412,Z6759,Z2412,Z2412⟩,Z3447⟩,⟨⟨(R Z625 u29 29),Z5035,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u102 Z1744 102),Z5649,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u52 Z2620 52),Z6900,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3808⟩,⟨⟨Z804,(R Z5156 u84 84),Z804,Z804⟩,⟨(R u7 Z1986 7),Z5858,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2855,(R Z7254 u28 28),Z2855,Z2855⟩,(R Z4154 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4246,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z882,(R Z5187 u84 84),Z882,Z882⟩,⟨(R u57 Z2086 57),Z5998,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7416,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z304 7),Z4618,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1141 7),Z5312,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2259 36),(R (R Z6534 u28 28) u95 95),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),Z7799,(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4945 u90 90),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u76 Z1430 76),Z5441,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2454,Z6822,Z2454,Z2454⟩,Z3547⟩,⟨⟨Z687,Z5056,Z687,Z687⟩,⟨(R u36 Z1823 36),Z5776,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u52 Z2671 52),(R Z7005 u95 95),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4291 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z961,(R Z5206 u90 90),Z961,Z961⟩,⟨(R (R Z2157 u46 46) u58 58),Z6082,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),(R Z7568 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4671,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1201,(R Z5349 u90 90),Z1201,Z1201⟩,⟨(R (R Z2319 u46 46) u61 61),Z6638,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3353⟩,⟨⟨Z545,Z4983,Z545,Z545⟩,⟨(R Z1574 u29 29),Z5608,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2503 u128 128),Z6857,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3670⟩,⟨⟨(R u7 Z725 7),(R (R Z5084 u84 84) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,Z5802,Z1871,Z1871⟩,⟨Z2719,Z7074,Z2719,Z2719⟩,(R Z4059 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4343,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,Z5243,Z1023,Z1023⟩,⟨Z2196,Z6178,Z2196,Z2196⟩,⟨(R u57 Z3032 57),Z7627,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z362 71),Z4724,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1244 57),(R Z5386 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2384 126),Z6735,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3415⟩,⟨⟨(R u76 Z590 76),Z5021,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1695 65),Z5632,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2556,Z6887,Z2556,Z2556⟩,Z3754⟩,⟨⟨(R u76 Z790 76),(R Z5121 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u102 Z1961 102),Z5837,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7153,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4111⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4562,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1088,Z5285,Z1088,Z1088⟩,⟨Z2236,Z6370,Z2236,Z2236⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7748 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4924,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1366 u28 28),(R Z5405 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2423,(R Z6769 u28 28),Z2423,Z2423⟩,Z3471⟩,⟨⟨Z632,Z5039,Z632,Z632⟩,⟨(R u102 Z1757 102),Z5754,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2652,Z6924,Z2652,Z2652⟩,Z3824⟩,⟨⟨(R u1 Z817 1),(R Z5168 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u7 Z1993 7),Z5864,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2862,Z7273,Z2862,Z2862⟩,(R Z4166 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4183 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R Z5174 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z2035 36),Z5871,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R Z2874 u103 103),Z7299,(R Z2874 u103 103),(R Z2874 u103 103)⟩⟩,⟨⟨(R Z269 u38 38),Z4582,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1114,Z5292,Z1114,Z1114⟩,⟨Z2241,(R Z6410 u28 28),Z2241,Z2241⟩,⟨(R u126 Z3205 126),(R Z7754 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4931,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1377,(R Z5410 u90 90),Z1377,Z1377⟩,⟨Z2433,Z6788,Z2433,Z2433⟩,Z3501⟩,⟨⟨Z647,Z5044,Z647,Z647⟩,⟨(R u36 Z1773 36),Z5761,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2659,Z6938,Z2659,Z2659⟩,Z3835⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4263 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5192 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 Z2115 121),Z6018,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2939 57),(R Z7454 u95 95),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z310 7),Z4635,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1149 7),(R Z5321 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2275 76),(R Z6554 u28 28),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3324,Z7814,Z3324,Z3324⟩⟩,⟨⟨(R Z514 u12 12),(R Z4950 u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),Z5475,(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6841 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3579⟩,⟨⟨(R Z704 u94 94),(R Z5067 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5784,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u52 (R u36 Z2676 36) 52),Z7017,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4303 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,Z5214,Z969,Z969⟩,⟨Z2167,Z6110,Z2167,Z2167⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7589 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4691,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1212,(R Z5375 u90 90),Z1212,Z1212⟩,⟨Z2332,Z6706,Z2332,Z2332⟩,Z3375⟩,⟨⟨(R u76 Z578 76),Z4988,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1614,Z5613,Z1614,Z1614⟩,⟨(R u57 Z2512 57),Z6864,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3713⟩,⟨⟨(R u71 Z746 71),(R Z5092 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1902 102),Z5814,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7085 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4086⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4366,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u93 Z1054 93),Z5270,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2210,Z6214,Z2210,Z2210⟩,⟨(R u121 Z3047 121),(R Z7696 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4908 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5392 u90 90),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u126 Z2393 126),Z6743,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3427⟩,⟨⟨(R u76 Z595 76),Z5028,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u65 Z1704 65),Z5640,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6892 u95 95),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3762⟩,⟨⟨(R u76 Z797 76),(R Z5126 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u102 Z1972 102),Z5848,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2836,Z7194,Z2836,Z2836⟩,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4214,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R Z5180 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2054 u38 38),Z5962,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2878,(R Z7355 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z287,Z4594,Z287,Z287⟩,⟨(R (R Z1127 u94 94) u118 118),Z5300,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2245,Z6462,Z2245,Z2245⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7765 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z450,Z4935,Z450,Z450⟩,⟨(R Z1389 u95 95),(R Z5414 u90 90),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2443,Z6799,Z2443,Z2443⟩,Z3517⟩,⟨⟨Z657,Z5049,Z657,Z657⟩,⟨(R (R Z1814 u100 100) u103 103),Z5768,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R Z2663 u116 116),Z6955,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4279 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,(R Z5199 u90 90),Z926,Z926⟩,⟨(R u121 Z2123 121),Z6042,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7465,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z317 7),Z4651,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R Z5342 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2284 76),Z6602,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3333⟩,⟨⟨Z519,Z4958,Z519,Z519⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5486,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2482,(R Z6845 u28 28),Z2482,Z2482⟩,Z3613⟩,⟨⟨(R u7 Z713 7),(R (R Z5075 u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u52 (R u36 Z1832 36) 52),Z5790,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z7052,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩,(R Z3911 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4308 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z976,Z5219,Z976,Z976⟩,⟨Z2183,(R Z6134 u95 95),Z2183,Z2183⟩,⟨(R u57 Z3019 57),(R Z7593 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4703,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1224,(R Z5379 u90 90),Z1224,Z1224⟩,⟨(R Z2342 u125 125),Z6716,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3384⟩,⟨⟨(R u76 Z582 76),Z5013,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),Z5617,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R u121 Z2538 121),Z6874,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3722⟩,⟨⟨Z774,(R Z5097 u84 84),Z774,Z774⟩,⟨(R Z1923 u103 103),Z5825,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨Z2757,(R Z7118 u28 28),Z2757,Z2757⟩,Z4098⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4450,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u93 Z1067 93),Z5274,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2221,(R Z6314 u95 95),Z2221,Z2221⟩,⟨(R u121 Z3057 121),(R (R Z7734 u28 28) u95 95),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z386,(R Z4914 u84 84),Z386,Z386⟩,⟨Z1341,(R Z5397 u90 90),Z1341,Z1341⟩,⟨Z2404,Z6749,Z2404,Z2404⟩,Z3443⟩,⟨⟨Z599,Z5032,Z599,Z599⟩,⟨(R u36 Z1726 36),Z5645,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2613,Z6896,Z2613,Z2613⟩,Z3803⟩,⟨⟨(R u76 Z801 76),(R Z5151 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R u102 Z1976 102) u118 118),Z5855,(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨Z2851,(R Z7217 u28 28),Z2851,Z2851⟩,(R Z4131 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4231,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z875,(R Z5184 u84 84),Z875,Z875⟩,⟨Z2076,Z5982,Z2076,Z2076⟩,⟨(R u52 Z2897 52),Z7404,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u102 Z292 102),Z4603,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1135 7),Z5308,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2253 36),Z6506,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3254,(R Z7779 u95 95),Z3254,Z3254⟩⟩,⟨⟨(R u76 Z467 76),(R Z4942 u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1393 u95 95),Z5434,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R Z2451 u103 103),Z6811,(R Z2451 u103 103),(R Z2451 u103 103)⟩,Z3525⟩,⟨⟨(R Z674 u46 46),Z5053,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u36 Z1820 36),Z5772,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u52 Z2668 52),(R Z6983 u95 95),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4284 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z942,(R Z5203 u90 90),Z942,Z942⟩,⟨Z2131,(R Z6066 u95 95),Z2131,Z2131⟩,⟨(R u121 Z2953 121),Z7517,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4662,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1194,(R Z5346 u90 90),Z1194,Z1194⟩,⟨Z2310,Z6618,Z2310,Z2310⟩,Z3341⟩,⟨⟨(R u76 Z529 76),Z4965,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5501,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2491,(R Z6851 u95 95),Z2491,Z2491⟩,Z3651⟩,⟨⟨(R u7 Z720 7),(R (R Z5081 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u36 Z1836 36),Z5798,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u52 Z2684 52),Z7063,(R u52 Z2684 52),(R u52 Z2684 52)⟩,Z4054⟩⟩,⟨⟨⟨Z88,Z4334,Z88,Z88⟩,⟨(R u52 Z983 52),Z5239,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z2188,Z6154,Z2188,Z2188⟩,⟨(R u57 Z3029 57),Z7614,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4715,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1233 u84 84),(R Z5383 u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R u126 Z2377 126),Z6731,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3390⟩,⟨⟨(R u76 Z587 76),Z5018,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1689 65),Z5628,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),Z6884,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3738⟩,⟨⟨(R u76 Z785 76),(R Z5117 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u102 Z1955 102),Z5833,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7145,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4106⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4554,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1078 30),Z5279,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2226,Z6338,Z2226,Z2226⟩,⟨Z3071,(R Z7743 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z395 1),(R Z4919 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1362 u28 28),(R Z5401 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2413,Z6760,Z2413,Z2413⟩,Z3452⟩,⟨⟨(R u93 Z628 93),Z5036,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1746,Z5650,Z1746,Z1746⟩,⟨(R u52 Z2623 52),Z6913,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3818⟩,⟨⟨Z808,(R Z5158 u84 84),Z808,Z808⟩,⟨(R u7 Z1987 7),Z5860,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2856,Z7265,Z2856,Z2856⟩,(R Z4158 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4247,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z887,(R Z5188 u84 84),Z887,Z887⟩,⟨(R u57 Z2089 57),Z6002,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7427,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z305 7),Z4622,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1143 7),(R Z5317 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2269,(R Z6538 u28 28),Z2269,Z2269⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),Z7804,(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4946 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u76 Z1439 76),Z5466,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2459,(R Z6829 u28 28),Z2459,Z2459⟩,Z3550⟩,⟨⟨(R Z699 u94 94),(R (R Z5057 u84 84) u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5777,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u52 (R u36 Z2672 36) 52),Z7009,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4294 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R Z5207 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6086,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),(R Z7578 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4674,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1203,(R Z5350 u90 90),Z1203,Z1203⟩,⟨(R (R Z2320 u46 46) u61 61),Z6642,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3355⟩,⟨⟨(R u76 Z573 76),Z4984,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1578,Z5609,Z1578,Z1578⟩,⟨(R Z2504 u128 128),Z6858,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3696⟩,⟨⟨(R u71 Z733 71),(R (R Z5085 u84 84) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1885,Z5805,Z1885,Z1885⟩,⟨Z2731,Z7075,Z2731,Z2731⟩,Z4062⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4350,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1044 u29 29),Z5244,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2198,Z6182,Z2198,Z2198⟩,⟨(R u57 Z3033 57),Z7663,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4731,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1250 57),(R Z5387 u90 90),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u126 Z2386 126),(R Z6738 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3417⟩,⟨⟨(R u76 Z591 76),Z5022,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u65 Z1698 65),Z5633,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z6888,Z2560,Z2560⟩,Z3756⟩,⟨⟨(R u76 Z791 76),(R Z5122 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u102 Z1963 102),Z5840,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨Z2825,Z7154,Z2825,Z2825⟩,Z4114⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4567,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u30 Z1090 30),Z5286,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z2237,Z6374,Z2237,Z2237⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7749 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4927,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1369,(R Z5406 u90 90),Z1369,Z1369⟩,⟨Z2426,Z6772,Z2426,Z2426⟩,Z3472⟩,⟨⟨(R u93 Z635 93),Z5040,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1758,Z5755,Z1758,Z1758⟩,⟨Z2655,Z6925,Z2655,Z2655⟩,Z3825⟩,⟨⟨(R u1 Z823 1),(R Z5169 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1995 7),Z5866,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2864,Z7274,Z2864,Z2864⟩,(R Z4167 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27451 ok27451)
