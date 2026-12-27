import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s24607 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 7822239225953552613400) (lf 155659) (lf 155659)) (node (lf 11216124835161333678096) (lf 8855464075059188760628) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14967005383) (lf 111060070252556) (lf 14967005383) (lf 14967005383)) (lf 3277089)) (node (node (lf 1433739) (lf 1053936881274535980) (lf 1433739) (lf 1433739)) (node (lf 35738356211743) (lf 1144016568389795898) (lf 35738356211743) (lf 35738356211743)) (node (lf 6913024067) (lf 7674728328156437577760) (lf 6913024067) (lf 6913024067)) (lf 3375445)) (node (node (lf 50031738707987) (lf 1144030864054665300) (lf 50031738707987) (lf 50031738707987)) (node (lf 954875284410613892) (lf 1117009263874179144) (lf 954875284410613892) (lf 954875284410613892)) (lf 61030076833839) (lf 3473791)) (node (node (lf 2885984291) (lf 8855419034664868462636) (lf 2885984291) (lf 2885984291)) (node (lf 14966989007) (lf 9150612001129799385178) (lf 14966989007) (lf 14966989007)) (lf 17114783975) (lf 918839882200645643))) (node (node (node (lf 2483134469) (lf 8855301930079440338968) (lf 2483134469) (lf 2483134469)) (node (lf 29140480991253) (lf 8486340043499488362550) (lf 29140480991253) (lf 29140480991253)) (node (lf 1558297154224275482) (lf 765693303735009300) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3178801)) (node (node (lf 1319057) (lf 1116991674104348724) (lf 1319057) (lf 1319057)) (node (lf 140200551866527) (lf 9150639005135377612858) (lf 140200551866527) (lf 140200551866527)) (node (lf 15369789637) (lf 13153894438) (lf 15369789637) (lf 15369789637)) (lf 3440993)) (node (node (lf 10537361549) (lf 1080989265364385892) (lf 10537361549) (lf 10537361549)) (node (lf 180325276262468) (lf 1053968763756265544) (lf 180325276262468) (lf 180325276262468)) (lf 140203773452495) (lf 105563585773579)) (node (node (lf 10847144907794593103878) (lf 8855256909476329340980) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 62127843418129) (lf 9150621013826612281444) (lf 62127843418129) (lf 62127843418129)) (lf 1720444884026638398) (lf 1117004865827602439))) (node (node (node (lf 106507) (lf 9150503878454858579992) (lf 106507) (lf 106507)) (node (lf 1531963) (lf 8634031089679745056822) (lf 1531963) (lf 1531963)) (node (lf 12913153249393756454942) (lf 12751192086) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3473723)) (node (node (lf 46732801155093) (lf 1080966175620202554) (lf 46732801155093) (lf 46732801155093)) (node (lf 4765294659) (lf 8855392024062220468288) (lf 4765294659) (lf 4765294659)) (node (lf 1892581) (lf 13153894448) (lf 1892581) (lf 1892581)) (lf 3506539)) (node (node (lf 10805829787) (lf 9150404810258172526636) (lf 10805829787) (lf 10805829787)) (node (lf 8634058124478226456714) (lf 9150611993433217990732) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 974965) (lf 810742494416699403)) (node (node (lf 1417261) (lf 954862082686779444) (lf 1417261) (lf 1417261)) (node (lf 1080978823360118928) (lf 936836691275677728) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3449251) (lf 810733705034629144))) (node (node (node (lf 112711552868493) (lf 9150593950447406153752) (lf 112711552868493) (lf 112711552868493)) (node (lf 1581243) (lf 9372062982216054931510) (lf 1581243) (lf 1581243)) (node (lf 17114587295) (lf 909811792090628122) (lf 17114587295) (lf 17114587295)) (lf 3211591)) (node (node (lf 7822230220957885309074) (lf 126454307012680) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 55531042021443) (lf 9150639008433912496192) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407411962027) (lf 130855440597066) (lf 131407411962027) (lf 131407411962027)) (lf 3473785)) (node (node (lf 106113677910169) (lf 1080958476085690412) (lf 106113677910169) (lf 106113677910169)) (node (lf 936861435992506508) (lf 8855464092651374805076) (lf 936861435992506508) (lf 936861435992506508)) (lf 1728691) (lf 1116991672963498036)) (node (node (lf 4228243499) (lf 8634031088580233429044) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 8781343810401557757964) (lf 14698569875) (lf 14698569875)) (lf 3326223) (lf 8855211858086892765208)))) (node (node (node (node (lf 1138821) (lf 7084387477402337886232) (lf 1138821) (lf 1138821)) (node (lf 3959873587) (lf 8855473082258443518004) (lf 3959873587) (lf 3959873587)) (node (lf 1745049) (lf 7674701295563557027852) (lf 1745049) (lf 1745049)) (lf 3260711)) (node (node (lf 1695919) (lf 819754098697355316) (lf 1695919) (lf 1695919)) (node (lf 96111964126363120197550110) (lf 8043735281518988918842) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15369789603) (lf 11408850980) (lf 15369789603) (lf 15369789603)) (lf 3490133)) (node (node (lf 120407060603027) (lf 1053962170041974874) (lf 120407060603027) (lf 120407060603027)) (node (lf 1630279) (lf 1080983764853276744) (lf 1630279) (lf 1630279)) (lf 132507192090855) (lf 85772107710475)) (node (node (lf 15235113123) (lf 9150593961442522431532) (lf 15235113123) (lf 15235113123)) (node (lf 16040714443) (lf 9371999951612480929882) (lf 16040714443) (lf 16040714443)) (lf 16577781943) (lf 1080969471201902603))) (node (node (node (lf 1155205) (lf 954846689523990552) (lf 1155205) (lf 1155205)) (node (lf 1387172460461588500) (lf 8412580088802280210486) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610245066907) (lf 108861583835156) (lf 122610245066907) (lf 122610245066907)) (lf 3309873)) (node (node (lf 1543675923) (lf 100066027700278) (lf 1543675923) (lf 1543675923)) (node (lf 9371810785588751548590) (lf 954868679756546112) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 61029808136231) (lf 14898937894) (lf 61029808136231) (lf 61029808136231)) (lf 3391845)) (node (node (lf 720662262378037388) (lf 1117019161895043174) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 58829979639883) (lf 1080992560946430024) (lf 58829979639883) (lf 58829979639883)) (lf 8855513644349823500462) (lf 116558702665812)) (node (node (lf 58827831861283) (lf 8264979113515059462196) (lf 58827831861283) (lf 58827831861283)) (node (lf 101553901283135817486237712) (lf 9150666049822886068324) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 140204243271902) (lf 1117012563684425818))) (node (node (node (lf 1155211) (lf 8855392002071987912728) (lf 1155211) (lf 1155211)) (node (lf 1414164371814629402) (lf 9150566945342316298294) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025195727) (lf 14898937878) (lf 123710025195727) (lf 123710025195727)) (lf 3309887)) (node (node (lf 99516071190675) (lf 954868684588482624) (lf 99516071190675) (lf 99516071190675)) (node (lf 13624713411) (lf 8486484164185122619456) (lf 13624713411) (lf 13624713411)) (node (lf 16712081637) (lf 107764890763326) (lf 16712081637) (lf 16712081637)) (lf 3408241)) (node (node (lf 14966579355) (lf 8264979109117012951084) (lf 14966579355) (lf 14966579355)) (node (lf 44535388921925) (lf 9372026965513663807564) (lf 44535388921925) (lf 44535388921925)) (lf 974947) (lf 94562832187399)) (node (node (lf 26941055082509) (lf 1035926877187407924) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 936842188833816618) (lf 1728595) (lf 1728595)) (lf 3383707) (lf 85772108103704))) (node (node (node (lf 6346382602072256233604) (lf 9371972893730832941080) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1581237) (lf 8412580091001303466042) (lf 1581237) (lf 1581237)) (node (lf 193520556818512) (lf 122056126218266) (lf 193520556818512) (lf 193520556818512)) (lf 3408201)) (node (node (lf 30238650343447) (lf 954875281658249292) (lf 30238650343447) (lf 30238650343447)) (node (lf 55531042086981) (lf 981896874993221704) (lf 55531042086981) (lf 55531042086981)) (node (lf 130857656139946) (lf 8781532989073698357310) (lf 130857656139946) (lf 130857656139946)) (lf 3219847)) (node (node (lf 123705863938193) (lf 9150503889449974857772) (lf 123705863938193) (lf 123705863938193)) (node (lf 1695823) (lf 8855473099850629562452) (lf 1695823) (lf 1695823)) (lf 958549) (lf 1116992772475125814)) (node (node (lf 7449600047) (lf 8412697181293080428596) (lf 7449600047) (lf 7449600047)) (node (lf 1531287650685304852) (lf 9395535884) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3162391) (lf 7527082313574408159256)))) (node (node (node (node (lf 1204363) (lf 9150422813661565763608) (lf 1204363) (lf 1204363)) (node (lf 12148170899) (lf 9150639001836842729524) (lf 12148170899) (lf 12148170899)) (node (lf 16711852185) (lf 8781650055176219508748) (lf 16711852185) (lf 16711852185)) (lf 3244331)) (node (node (lf 3288473613) (lf 918833290499686452) (lf 3288473613) (lf 3288473613)) (node (lf 140200686117051) (lf 9150566947541339553850) (lf 140200686117051) (lf 140200686117051)) (node (lf 15772442819) (lf 13288128548) (lf 15772442819) (lf 15772442819)) (lf 3440987)) (node (node (lf 6862900449933387776138) (lf 1026943870812586080) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12027736546106338197510) (lf 1053965465221333064) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 140203907735783) (lf 1116976279800709144)) (node (node (lf 55528894275619) (lf 9150638997438796218412) (lf 55528894275619) (lf 55528894275619)) (node (lf 1712209) (lf 8855464099248444571744) (lf 1712209) (lf 1712209)) (lf 206716307161204) (lf 116553870278667))) (node (node (node (lf 13221601413) (lf 1035911484024619032) (lf 13221601413) (lf 13221601413)) (node (lf 34638307680279) (lf 1026920777310076982) (lf 34638307680279) (lf 34638307680279)) (node (lf 122060489244826) (lf 130851816718356) (lf 122060489244826) (lf 122060489244826)) (lf 3473717)) (node (node (lf 10403094675) (lf 1080963976596946998) (lf 10403094675) (lf 10403094675)) (node (lf 1581121) (lf 1080969471201968192) (lf 1581121) (lf 1581121)) (node (lf 15504007367) (lf 909820588183650346) (lf 15504007367) (lf 15504007367)) (lf 3539301)) (node (node (lf 4228128799) (lf 1144042958682570858) (lf 4228128799) (lf 4228128799)) (node (lf 120410416455883) (lf 1144046255204073544) (lf 120410416455883) (lf 120410416455883)) (lf 1974385) (lf 126454307012619)) (node (node (lf 129204361715875) (lf 8043645206227906461748) (lf 129204361715875) (lf 129204361715875)) (node (lf 132505178595533) (lf 9150666050922397696102) (lf 132505178595533) (lf 132505178595533)) (lf 1148553160883421374) (lf 1117015860944044039))) (node (node (node (lf 1155085) (lf 8412697165899917639704) (lf 1155085) (lf 1155085)) (node (lf 12819325083) (lf 8486529194683838267446) (lf 12819325083) (lf 12819325083)) (node (lf 140202833862863) (lf 7674566195271317061658) (lf 140202833862863) (lf 140202833862863)) (lf 3440961)) (node (node (lf 99516071190661) (lf 1080969474155085888) (lf 99516071190661) (lf 99516071190661)) (node (lf 14161600707) (lf 8486511185782886891584) (lf 14161600707) (lf 14161600707)) (node (lf 136355549855972) (lf 130854635290686) (lf 136355549855972) (lf 136355549855972)) (lf 3539313)) (node (node (lf 53330676293663) (lf 8043645201829859950636) (lf 53330676293663) (lf 53330676293663)) (node (lf 1495239061920104516) (lf 9150566961834990714964) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 811059) (lf 1116987273641295879)) (node (node (lf 11611234445) (lf 1144013269854912564) (lf 11611234445) (lf 11611234445)) (node (lf 1745107) (lf 936853183950094398) (lf 1745107) (lf 1745107)) (lf 3260685) (lf 1008892088639291416))) (node (node (node (lf 7527046286980775231620) (lf 9372062965723380514840) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482909) (lf 954865381221662778) (lf 1482909) (lf 1482909)) (node (lf 15101321425) (lf 10737729568) (lf 15101321425) (lf 15101321425)) (lf 3244363)) (node (node (lf 10256632915856606773254) (lf 1117004868243882060) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 117111747289283) (lf 1080976068271767624) (lf 117111747289283) (lf 117111747289283)) (lf 1957999) (lf 3441021)) (node (node (lf 7084274890716363292816) (lf 8486457131592242069548) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 7449747535) (lf 9371999948313946046548) (lf 7449747535) (lf 7449747535)) (lf 8121147495) (lf 1035930175722176523)) (node (node (lf 130854635823274) (lf 9150566944242804670516) (lf 130854635823274) (lf 130854635823274)) (node (lf 117112149942421) (lf 999876089398738956) (lf 117112149942421) (lf 117112149942421)) (lf 3293463) (lf 8412526029114077249560)))) (node (node (node (node (lf 1597587) (lf 8043645190834743672856) (lf 1597587) (lf 1597587)) (node (lf 12550824099) (lf 9372062981116543303732) (lf 12550824099) (lf 12550824099)) (node (lf 52232909905947) (lf 765693303332306964) (lf 52232909905947) (lf 52232909905947)) (lf 3391789)) (node (node (lf 5436219409) (lf 1026919681556774964) (lf 5436219409) (lf 5436219409)) (node (lf 140200686117039) (lf 9150611983537613340730) (lf 140200686117039) (lf 140200686117039)) (node (lf 1603345245797105732) (lf 11408850982) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3244383)) (node (node (lf 88521223397517) (lf 1117015863360159840) (lf 88521223397517) (lf 88521223397517)) (node (lf 126457663250626) (lf 1053967664244621384) (lf 126457663250626) (lf 126457663250626)) (lf 131407411994831) (lf 98966515908619)) (node (node (lf 10773132750418740527108) (lf 7822239241346715402292) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 62127843434569) (lf 9371981940512506298464) (lf 62127843434569) (lf 62127843434569)) (lf 69826438225983) (lf 136348770959432))) (node (node (node (lf 581639) (lf 7822338305145354944536) (lf 581639) (lf 581639)) (node (lf 12752183474) (lf 1144014369366540342) (lf 12752183474) (lf 12752183474)) (node (lf 1826911) (lf 909811792090447894) (lf 1826911) (lf 1826911)) (lf 3522871)) (node (node (lf 14161240211) (lf 102265050955834) (lf 14161240211) (lf 14161240211)) (node (lf 1441187619047604256) (lf 9150503900445091135552) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 131407143526599) (lf 7231979454286396899370) (lf 131407143526599) (lf 131407143526599)) (lf 3359083)) (node (node (lf 6375596059) (lf 810742495758942252) (lf 6375596059) (lf 6375596059)) (node (lf 129207314784459) (lf 9150539935839179931724) (lf 129207314784459) (lf 129207314784459)) (lf 1657386792661942320) (lf 136349911810055)) (node (node (lf 8633859947400709554314) (lf 8855301945472603127860) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 132505178579089) (lf 9372063014101892137072) (lf 132505178579089) (lf 132505178579089)) (lf 3260675) (lf 1117024658312331376))) (node (node (node (lf 9887797121270329483274) (lf 9150566928849641881624) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 105015911276699) (lf 9150620988537844842550) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967070879) (lf 7674611231267590848538) (lf 14967070879) (lf 14967070879)) (lf 3547567)) (node (node (lf 117110136348821) (lf 116558702215240) (lf 117110136348821) (lf 117110136348821)) (node (lf 8338874188302428700867) (lf 9150611986836148224064) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545429098538) (lf 114362497499206) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3375481)) (node (node (lf 53330676293649) (lf 954857684640268332) (lf 53330676293649) (lf 53330676293649)) (node (lf 114912724082885) (lf 8855446078252865290324) (lf 114912724082885) (lf 114912724082885)) (lf 2023635) (lf 1035926877187244043)) (node (node (lf 3288719399) (lf 8043735278220454035508) (lf 3288719399) (lf 3288719399)) (node (lf 1794259) (lf 6272586616372495335436) (lf 1794259) (lf 1794259)) (lf 3211535) (lf 1080949682677350424))) (node (node (node (lf 1302673) (lf 94568469561388) (lf 1302673) (lf 1302673)) (node (lf 35738356244535) (lf 1035930175722291258) (lf 35738356244535) (lf 35738356244535)) (node (lf 1859683) (lf 108862389141536) (lf 1859683) (lf 1859683)) (lf 3178833)) (node (node (lf 1253525) (lf 1035944472997576788) (lf 1253525) (lf 1253525)) (node (lf 117111747289221) (lf 1026937269984591944) (lf 117111747289221) (lf 117111747289221)) (lf 69826572574823) (lf 3359103)) (node (node (lf 8265006124671624741008) (lf 8265123224305089069100) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7449731143) (lf 9150593986731289870426) (lf 7449731143) (lf 7449731143)) (lf 7986798647) (lf 1116994970222805003)) (node (node (lf 62125695672337) (lf 8634085131775761973300) (lf 62125695672337) (lf 62125695672337)) (node (lf 1728711) (lf 999876089398820876) (lf 1728711) (lf 1728711)) (lf 3293467) (lf 9371756720948718764056))))) (node (node (node (node (node (lf 548875) (lf 8412535036313332006936) (lf 548875) (lf 548875)) (node (lf 1466419) (lf 9150611980239078457396) (lf 1466419) (lf 1466419)) (node (lf 135254830104774) (lf 114358605185036) (lf 135254830104774) (lf 135254830104774)) (lf 3227941)) (node (node (lf 1695883) (lf 1080958479038808108) (lf 1695883) (lf 1695883)) (node (lf 69823350956087) (lf 7822338323837052616762) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504023779) (lf 7674755349754201849888) (lf 15504023779) (lf 15504023779)) (lf 3391829)) (node (node (lf 10404224882845061103626) (lf 1008926173768187994) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1026932878448541828) (lf 1026940568519524424) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 69826438291535) (lf 3506559)) (node (node (lf 3422855203) (lf 9150566939844758159404) (lf 3422855203) (lf 3422855203)) (node (lf 16040730831) (lf 9371972930014716657754) (lf 16040730831) (lf 16040730831)) (lf 2089207) (lf 954868679756480519))) (node (node (node (lf 4630618117) (lf 9150449835259330035736) (lf 4630618117) (lf 4630618117)) (node (lf 1387172460461703204) (lf 9150422830154240180278) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1558297154224209946) (lf 9932505108) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211569)) (node (node (lf 1712273) (lf 1144013271868620852) (lf 1712273) (lf 1712273)) (node (lf 140200551833775) (lf 9150666026733141884986) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369781444) (lf 13288128550) (lf 15369781444) (lf 15369781444)) (lf 3490145)) (node (node (lf 88521223348365) (lf 1117018062383415396) (lf 88521223348365) (lf 88521223348365)) (node (lf 1663051) (lf 1080990361923141704) (lf 1663051) (lf 1663051)) (lf 140203773452463) (lf 10470121544)) (node (node (lf 1400875) (lf 9150404814656219037748) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 9371981942711529554020) (lf 62128917192777) (lf 62128917192777)) (lf 140204310388927) (lf 1008922874092453972))) (node (node (node (lf 221195) (lf 8043735262827291246616) (lf 221195) (lf 221195)) (node (lf 34638576050203) (lf 8855392018564662329398) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913288357932668928030) (lf 13288128534) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3506491)) (node (node (lf 46732801122309) (lf 1116994972639232058) (lf 46732801122309) (lf 46732801122309)) (node (lf 5033730115) (lf 9150539929242110165056) (lf 5033730115) (lf 5033730115)) (node (lf 16712081639) (lf 13288128560) (lf 16712081639) (lf 16712081639)) (lf 3285391)) (node (node (lf 12819112095) (lf 9371765739143089799212) (lf 12819112095) (lf 12819112095)) (node (lf 8634058123378647646346) (lf 9150621000632472748108) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 958563) (lf 837764092583575563)) (node (node (lf 26941055131685) (lf 981883680853655604) (lf 26941055131685) (lf 26941055131685)) (node (lf 8855446076609906966672) (lf 958502) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3482023) (lf 819740904289386520))) (node (node (node (lf 112710479093893) (lf 8486529178191163850776) (lf 112710479093893) (lf 112710479093893)) (node (lf 1532085) (lf 864793387868880954) (lf 1532085) (lf 1532085)) (node (lf 9371954918371161129118) (lf 999883785980215322) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3227975)) (node (node (lf 7822230218758660702340) (lf 128653330301000) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 46734412161093) (lf 9150666030031676768320) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407411765419) (lf 122059750096976) (lf 131407411765419) (lf 131407411765419)) (lf 3506553)) (node (node (lf 123708011454623) (lf 1116987273641525292) (lf 123708011454623) (lf 123708011454623)) (node (lf 114362968260748) (lf 9150611997831264501844) (lf 114362968260748) (lf 114362968260748)) (lf 135255098540210) (lf 1144013269854748683)) (node (node (lf 7449468971) (lf 8855392017465150701620) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 720652909414711308) (lf 1744981) (lf 1744981)) (lf 3178773) (lf 9150359763266782461976)))) (node (node (node (node (lf 1204357) (lf 837753098406936600) (lf 1204357) (lf 1204357)) (node (lf 12282405043) (lf 9150620987438333214772) (lf 12282405043) (lf 12282405043)) (node (lf 2040033) (lf 8191210129628363997196) (lf 2040033) (lf 2040033)) (lf 3309863)) (node (node (lf 927837191354318986) (lf 837768497206870068) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 96114251527134608856825886) (lf 8412670162993851039802) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15772475619) (lf 393252) (lf 15772475619) (lf 15772475619)) (lf 3539285)) (node (node (lf 120409073885339) (lf 1080983767806247002) (lf 120409073885339) (lf 120409073885339)) (node (lf 56630151028807) (lf 1117012562409111624) (lf 56630151028807) (lf 56630151028807)) (lf 140203907735787) (lf 85772108652568)) (node (node (lf 124256760709283) (lf 9150611975841031946284) (lf 124256760709283) (lf 124256760709283)) (node (lf 14966972615) (lf 9150666044325327929434) (lf 14966972615) (lf 14966972615)) (lf 2023607) (lf 1116998270033264704))) (node (node (node (lf 1220741) (lf 981868287690866712) (lf 1220741) (lf 1220741)) (node (lf 12148170901) (lf 8486367065097252634678) (lf 12148170901) (lf 12148170901)) (node (lf 122610245001371) (lf 111060607123476) (lf 122610245001371) (lf 122610245001371)) (lf 3375413)) (node (node (lf 1812111379) (lf 981884784794615862) (lf 1812111379) (lf 1812111379)) (node (lf 9371810785588751548574) (lf 981890277923422272) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 13208400242012121219142) (lf 15972810790) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424613)) (node (node (lf 1302559) (lf 1144040759659315302) (lf 1302559) (lf 1302559)) (node (lf 99739700883462732043010058) (lf 1117021358502264904) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 9372026984762365821102) (lf 119857237549146)) (node (node (lf 90068884478223274941366282) (lf 9150422829054728552500) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 101553901350691461298487312) (lf 9372026978707803340900) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 140204243271870) (lf 1026943867054456843))) (node (node (node (lf 1269899) (lf 9150539907251877609496) (lf 1269899) (lf 1269899)) (node (lf 1414164371814563866) (lf 8412724203990356328502) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 140202833862875) (lf 720660605190799386) (lf 140202833862875) (lf 140202833862875)) (lf 3350935)) (node (node (lf 117108257235091) (lf 981890282352754752) (lf 117108257235091) (lf 117108257235091)) (node (lf 14161584323) (lf 8855419045659984740416) (lf 14161584323) (lf 14161584323)) (node (lf 1974501) (lf 108864402407486) (lf 1974501) (lf 1974501)) (lf 3441009)) (node (node (lf 14966841503) (lf 9150422824656682041388) (lf 14966841503) (lf 14966841503)) (node (lf 44535388921869) (lf 9372062994310682837068) (lf 44535388921869) (lf 44535388921869)) (lf 974931) (lf 918828887084204043)) (node (node (lf 1351106279510458404) (lf 1053941275965325364) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6107603027) (lf 13556949066) (lf 6107603027) (lf 6107603027)) (lf 3178765) (lf 918820096091717656))) (node (node (node (lf 7526974222789667537028) (lf 9150638986443679940632) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1581229) (lf 8486367067296275890234) (lf 1581229) (lf 1581229)) (node (lf 193520556818464) (lf 8191291202118238208026) (lf 193520556818464) (lf 193520556818464)) (lf 3424585)) (node (node (lf 84022336846697872777953286) (lf 1008918477186793548) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 55530505150469) (lf 1026932871938015304) (lf 55530505150469) (lf 55530505150469)) (node (lf 130857655943338) (lf 8781541996272953114686) (lf 130857655943338) (lf 130857655943338)) (lf 3375485)) (node (node (lf 123708011454621) (lf 8043735273822407524396) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436465227) (lf 9150621005030519259220) (lf 5436465227) (lf 5436465227)) (lf 958517) (lf 864793387331960843)) (node (node (lf 12819226795) (lf 8486484157588052852788) (lf 12819226795) (lf 12819226795)) (node (lf 12544308434414017740820) (lf 909804095509135372) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3211543) (lf 7822230218754297856024)))) (node (node (node (node (lf 1335435) (lf 9371783742546483036184) (lf 1335435) (lf 1335435)) (node (lf 12550856883) (lf 9371999930721760002100) (lf 12550856883) (lf 12550856883)) (node (lf 16711950489) (lf 693635708891643924) (lf 16711950489) (lf 16711950489)) (lf 3260715)) (node (node (lf 5435957261) (lf 954862087518715956) (lf 5435957261) (lf 5435957261)) (node (lf 106115691372719) (lf 8412724206189379584058) (lf 106115691372719) (lf 106115691372719)) (node (lf 15772442787) (lf 13556596772) (lf 15772442787) (lf 15772442787)) (lf 3490139)) (node (node (lf 8043492070650799079562) (lf 1035951070067343456) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13893165251) (lf 1080987063388209224) (lf 13893165251) (lf 13893165251)) (lf 140203907735759) (lf 94568469331979)) (node (node (lf 29140078338053) (lf 9371999926323713490988) (lf 29140078338053) (lf 29140078338053)) (node (lf 53331750412365) (lf 9150612004428334268512) (lf 53331750412365) (lf 53331750412365)) (lf 25233924212) (lf 116557561364552))) (node (node (node (lf 13221666949) (lf 1080947480969412632) (lf 13221666949) (lf 13221666949)) (node (lf 34638307581975) (lf 1035927976699035702) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489179290) (lf 84664811470870) (lf 122060489179290) (lf 122060489179290)) (lf 3522869)) (node (node (lf 12013707411) (lf 1116992773615976502) (lf 12013707411) (lf 12013707411)) (node (lf 35738356162593) (lf 1116998268757803072) (lf 35738356162593) (lf 35738356162593)) (node (lf 16577847527) (lf 111062083518506) (lf 16577847527) (lf 16577847527)) (lf 3359079)) (node (node (lf 6375612447) (lf 1117024659453182064) (lf 6375612447) (lf 6375612447)) (node (lf 129206509478091) (lf 1144050653250650184) (lf 129206509478091) (lf 129206509478091)) (lf 62129856716849) (lf 128653330571370)) (node (node (lf 129205167055019) (lf 8412580087702768582708) (lf 129205167055019) (lf 129205167055019)) (node (lf 132506252353743) (lf 9372063008604333998182) (lf 132506252353743) (lf 132506252353743)) (lf 3195139) (lf 1144037459110920203))) (node (node (node (lf 9887652990688889487364) (lf 8486484142194890063896) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550824107) (lf 8855464076158700388406) (lf 12550824107) (lf 12550824107)) (node (lf 140202833862815) (lf 909811792090529818) (lf 140202833862815) (lf 140202833862815)) (lf 3473729)) (node (node (lf 117108257235077) (lf 1116998271174115392) (lf 117108257235077) (lf 117108257235077)) (node (lf 15235342531) (lf 9150593972437638709312) (lf 15235342531) (lf 15235342531)) (node (lf 1925227) (lf 111063828348996) (lf 1925227) (lf 1925227)) (lf 3359091)) (node (node (lf 35736342700049) (lf 8855301941074556616748) (lf 35736342700049) (lf 35736342700049)) (node (lf 1495239061920104460) (lf 9371927890719907987540) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 679987) (lf 1116987274916986924)) (node (node (lf 11611226252) (lf 8633995059783214399540) (lf 11611226252) (lf 11611226252)) (node (lf 14698586323) (lf 1071961172771455038) (lf 14698586323) (lf 14698586323)) (lf 3293453) (lf 1026906487148806168))) (node (node (node (lf 253969) (lf 819749700650844204) (lf 253969) (lf 253969)) (node (lf 1417373) (lf 981886979388538938) (lf 1417373) (lf 1417373)) (node (lf 15101321377) (lf 93469226123296) (lf 15101321377) (lf 15101321377)) (lf 3391821)) (node (node (lf 1253401) (lf 981901277469032532) (lf 1253401) (lf 1253401)) (node (lf 125907840311491) (lf 1117004865827602504) (lf 125907840311491) (lf 125907840311491)) (lf 62129856929895) (lf 3473789)) (node (node (lf 8264866511433774596240) (lf 8634031084182186917932) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 5302214727) (lf 9150666041026793046100) (lf 5302214727) (lf 5302214727)) (lf 8121147447) (lf 1080966172666970123)) (node (node (lf 35737416622125) (lf 9371927873127721943092) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295802005) (lf 93467883945996) (lf 14295802005) (lf 14295802005)) (lf 3195163) (lf 8486313005409049673752)))) (node (node (node (node (lf 1597603) (lf 8265006119719660945432) (lf 1597603) (lf 1597603)) (node (lf 12550824083) (lf 837769591081353270) (lf 12550824083) (lf 12550824083)) (node (lf 52232909840411) (lf 81367081975828) (lf 52232909840411) (lf 52232909840411)) (lf 3440941)) (node (node (lf 1187981) (lf 1035926880811532340) (lf 1187981) (lf 1187981)) (node (lf 140200686117023) (lf 9371972912422530613306) (lf 140200686117023) (lf 140200686117023)) (node (lf 1603345245797105700) (lf 393254) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3318163)) (node (node (lf 10805813403) (lf 1144037461124431968) (lf 10805813403) (lf 10805813403)) (node (lf 44535120453701) (lf 1080989262411497544) (lf 44535120453701) (lf 44535120453701)) (lf 131407411994799) (lf 98966516621364)) (node (node (lf 10773348923200854310916) (lf 8043600170231632674868) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 53331750395977) (lf 9150639026026098540640) (lf 53331750395977) (lf 53331750395977)) (lf 1720444884563640414) (lf 954875280517398604))) (node (node (node (lf 1187973) (lf 8265060162915189489688) (lf 1187973) (lf 1187973)) (node (lf 135252682399922) (lf 7822338321638029361206) (lf 135252682399922) (lf 135252682399922)) (node (lf 53332690034767) (lf 10737680406) (lf 53332690034767) (lf 53332690034767)) (lf 3359035)) (node (node (lf 945853788618653843) (lf 954865386053599290) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 175926222913568) (lf 8043735284817523802176) (lf 175926222913568) (lf 175926222913568)) (node (lf 1108016365720846534) (lf 7674701312056231444522) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3391851)) (node (node (lf 4228112407) (lf 8043591158634331406380) (lf 4228112407) (lf 4228112407)) (node (lf 129207314768067) (lf 9371900864724097204300) (lf 129207314768067) (lf 129207314768067)) (lf 202317723467824) (lf 136349911810059)) (node (node (lf 8633913991695816810634) (lf 9150449850652492824628) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 132506252353681) (lf 765696606900404250) (lf 132506252353681) (lf 132506252353681)) (lf 3293443) (lf 1144046255204073483))) (node (node (node (lf 9887797121270128132100) (lf 9371927857734559154200) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 105015911211163) (lf 9371981917422762115126) (lf 105015911211163) (lf 105015911211163)) (node (lf 140202699612367) (lf 8191120065332397817882) (lf 140202699612367) (lf 140202699612367)) (lf 3178821)) (node (node (lf 117110136283269) (lf 119857237147720) (lf 117110136283269) (lf 117110136283269)) (node (lf 1613893) (lf 9371972915721065496640) (lf 1613893) (lf 1613893)) (node (lf 1630363545428901930) (lf 130855172161606) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3408249)) (node (node (lf 10625756950164884619280) (lf 981879282807144492) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 114912724082829) (lf 9150593983432754987092) (lf 114912724082829) (lf 114912724082829)) (lf 2023603) (lf 1053941278180196404)) (node (node (lf 4228259887) (lf 8265096207105371308084) (lf 4228259887) (lf 4228259887)) (node (lf 1728707) (lf 84671790792716) (lf 1728707) (lf 1728707)) (lf 3244303) (lf 1116978479696379928))) (node (node (node (lf 1433745) (lf 981879287236476972) (lf 1433745) (lf 1433745)) (node (lf 35738356244527) (lf 1053944574500208698) (lf 35738356244527) (lf 35738356244527)) (node (lf 6913040483) (lf 111061412429856) (lf 6913040483) (lf 6913040483)) (lf 3211601)) (node (node (lf 1319065) (lf 1053958871507091540) (lf 1319065) (lf 1319065)) (node (lf 125907840311429) (lf 1035944469373550664) (lf 125907840311429) (lf 125907840311429)) (lf 62129856897103) (lf 3383707)) (node (node (lf 8265006124671490523280) (lf 8412697176895033917484) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7449862223) (lf 8486529214475047567450) (lf 7449862223) (lf 7449862223)) (lf 17114800375) (lf 1116994971498381370)) (node (node (lf 62126769446929) (lf 9150593965840568942644) (lf 62126769446929) (lf 62126769446929)) (node (lf 1827015) (lf 104463000387596) (lf 1827015) (lf 1827015)) (lf 3178785) (lf 6863008534118911098904))))) (node (node (node (node (node (lf 548883) (lf 9150404799263056248856) (lf 548883) (lf 548883)) (node (lf 3691421747) (lf 9371972909123995729972) (lf 3691421747) (lf 3691421747)) (node (lf 1843413) (lf 130851279847436) (lf 1843413) (lf 1843413)) (lf 3211559)) (node (node (lf 1433759) (lf 1116987276057837612) (lf 1433759) (lf 1433759)) (node (lf 69823350956063) (lf 8855355991966666555450) (lf 69823350956063) (lf 69823350956063)) (node (lf 15772459235) (lf 8191291205416773091360) (lf 15772459235) (lf 15772459235)) (lf 3424597)) (node (node (lf 10404368998033136959498) (lf 1026940572277702746) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1026937276495052932) (lf 1035947767908483144) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 69826438291503) (lf 3539327)) (node (node (lf 2886000675) (lf 9371927868729675431980) (lf 2886000675) (lf 2886000675)) (node (lf 13893198023) (lf 9371981937213971415130) (lf 13893198023) (lf 13893198023)) (lf 17114783927) (lf 981890277923356683))) (node (node (node (lf 2483200005) (lf 9371810764144247308312) (lf 2483200005) (lf 2483200005)) (node (lf 1387172460461703188) (lf 864791188845625398) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1558295504352788506) (lf 104463537258516) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244337)) (node (node (lf 14027071633) (lf 837769596718497846) (lf 14027071633) (lf 14027071633)) (node (lf 140200551833759) (lf 9372062984415078187066) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892455) (lf 13556596774) (lf 1892455) (lf 1892455)) (lf 3514795)) (node (node (lf 10805813389) (lf 1144039660147687524) (lf 10805813389) (lf 10805813389)) (node (lf 58829174317131) (lf 1117019159478976584) (lf 58829174317131) (lf 58829174317131)) (lf 9372026984762366017742) (lf 112160656154700)) (node (node (lf 58827831877675) (lf 837768491569725492) (lf 58827831877675) (lf 58827831877675)) (node (lf 62127843385361) (lf 9150639028225121796196) (lf 62127843385361) (lf 62127843385361)) (lf 140204310257855) (lf 1008926172627337306))) (node (node (node (lf 352267) (lf 8412670144302153367576) (lf 352267) (lf 352267)) (node (lf 32439015923739) (lf 9150539923744552026166) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913288357382577569822) (lf 13556596758) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3522875)) (node (node (lf 10182836929063844724740) (lf 1144016570403504186) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 5033746499) (lf 9371900858127027437632) (lf 5033746499) (lf 5033746499)) (node (lf 1974503) (lf 13556596784) (lf 1974503) (lf 1974503)) (lf 3309935)) (node (node (lf 14966595743) (lf 837764093523214380) (lf 14966595743) (lf 14966595743)) (node (lf 8634058124478159274122) (lf 9150639015030982262860) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 958547) (lf 837764098019508268)) (node (node (lf 26941055131661) (lf 1008905279020531764) (lf 26941055131661) (lf 26941055131661)) (node (lf 1080987069898670224) (lf 855777395541000234) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3514795) (lf 837755302798901272))) (node (node (node (lf 112711552835717) (lf 8855464059666025971736) (lf 112711552835717) (lf 112711552835717)) (node (lf 1532077) (lf 7822284280641524072506) (lf 1532077) (lf 1532077)) (node (lf 1843297) (lf 111061009776666) (lf 1843297) (lf 1843297)) (lf 3260743)) (node (node (lf 7822230220957885309060) (lf 131951865233480) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 55530505183301) (lf 9372062987713613070400) (lf 55530505183301) (lf 55530505183301)) (node (lf 129207851638955) (lf 130855843250256) (lf 129207851638955) (lf 129207851638955)) (lf 3539321)) (node (node (lf 106113677893785) (lf 1144008871808401452) (lf 106113677893785) (lf 106113677893785)) (node (lf 112713499443340) (lf 9371972926716181774420) (lf 112713499443340) (lf 112713499443340)) (lf 991349) (lf 837769595577647158)) (node (node (lf 4228243495) (lf 9150539922645040398388) (lf 4228243495) (lf 4228243495)) (node (lf 46734814781461) (lf 7010483400919983849484) (lf 46734814781461) (lf 46734814781461)) (lf 3195157) (lf 9371720692151699734552)))) (node (node (node (node (lf 1335429) (lf 7822257240352062128152) (lf 1335429) (lf 1335429)) (node (lf 12550840499) (lf 9371981916323250487348) (lf 12550840499) (lf 12550840499)) (node (lf 1843353) (lf 8191246158425383026700) (lf 1843353) (lf 1843353)) (lf 3162411)) (node (node (lf 1187857) (lf 864790094971142196) (lf 1187857) (lf 1187857)) (node (lf 96114251522628260181950494) (lf 9150539925943575281722) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15504007363) (lf 12751192100) (lf 15504007363) (lf 15504007363)) (lf 3359067)) (node (node (lf 120409073901723) (lf 1117012564825276506) (lf 120409073901723) (lf 120409073901723)) (node (lf 12027628456416746422278) (lf 1144034160575987784) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 132507192090831) (lf 774702701744422923)) (node (node (lf 29140078338083) (lf 8634112148975479734316) (lf 29140078338083) (lf 29140078338083)) (node (lf 16040714439) (lf 9372063002007264231514) (lf 16040714439) (lf 16040714439)) (lf 206716307161204) (lf 1144019866924613643))) (node (node (node (lf 1613957) (lf 1008889885857742872) (lf 1613957) (lf 1613957)) (node (lf 12148162708) (lf 9150449851752004452406) (lf 12148162708) (lf 12148162708)) (node (lf 120410684874907) (lf 114359142055956) (lf 120410684874907) (lf 120410684874907)) (lf 3391797)) (node (node (lf 5570207763) (lf 1008906382558887990) (lf 5570207763) (lf 5570207763)) (node (lf 9371810785588751483038) (lf 1008911876090298432) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 13208400242012121219110) (lf 882809985133166630) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457381)) (node (node (lf 2214846491) (lf 1080992563899269226) (lf 2214846491) (lf 2214846491)) (node (lf 99740291179273090748661770) (lf 1144042956669141064) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 9372026984762097385646) (lf 123155772432480)) (node (node (lf 90068884532267569981440010) (lf 864790089333997620) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901350691461298454544) (lf 9372063007504822370404) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 140204243140798) (lf 1053965465221333003))) (node (node (node (lf 1400971) (lf 9371900836136794882072) (lf 1400971) (lf 1400971)) (node (lf 1414162721943142426) (lf 8486511180285328752694) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 123710025195679) (lf 6272613645666841002010) (lf 123710025195679) (lf 123710025195679)) (lf 3375425)) (node (node (lf 117108525670547) (lf 1026926278626541632) (lf 117108525670547) (lf 117108525670547)) (node (lf 15235326147) (lf 9150566950839874437184) (lf 15235326147) (lf 15235326147)) (node (lf 2040037) (lf 111063425695806) (lf 2040037) (lf 2040037)) (lf 3457393)) (node (node (lf 1318945) (lf 864785691287486508) (lf 1318945) (lf 1318945)) (node (lf 42336231399437) (lf 8486484175180238897236) (lf 42336231399437) (lf 42336231399437)) (lf 974899) (lf 981879282806915083)) (node (node (lf 1351106279510458380) (lf 1080962874132201524) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5704933443) (lf 13959602256) (lf 5704933443) (lf 5704933443)) (lf 3195149) (lf 954848893110747160))) (node (node (node (lf 7527046280383705464964) (lf 9371999915328597213208) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1581213) (lf 9150449853951027707962) (lf 1581213) (lf 1581213)) (node (lf 1585320401457250336) (lf 8781650062872800903194) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3162443)) (node (node (lf 10256524826167014998022) (lf 1026932875696308300) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 97926090784102505085681668) (lf 1035940071326974024) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 129207784521898) (lf 8781587032269226901566) (lf 129207784521898) (lf 129207784521898)) (lf 3391869)) (node (node (lf 106113677861009) (lf 8265096202707324796972) (lf 106113677861009) (lf 106113677861009)) (node (lf 5436465223) (lf 9371981933915436531796) (lf 5436465223) (lf 5436465223)) (lf 2023543) (lf 102263910105146)) (node (node (lf 16040452267) (lf 8634058110177997701172) (lf 16040452267) (lf 16040452267)) (node (lf 1531287650685190164) (lf 9395552268) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3227927) (lf 8043591147639215128600)))) (node (node (node (node (lf 1597579) (lf 864774696171208728) (lf 1597579) (lf 1597579)) (node (lf 12282388643) (lf 9150666023434607001652) (lf 12282388643) (lf 12282388643)) (node (lf 136354475966616) (lf 6272586620770541846548) (lf 136354475966616) (lf 136354475966616)) (lf 3309867)) (node (node (lf 3288604689) (lf 981883685282988084) (lf 3288604689) (lf 3288604689)) (node (lf 106115691372703) (lf 8486511182484352008250) (lf 106115691372703) (lf 106115691372703)) (node (lf 8634112179769926238370) (lf 13959299108) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3162463)) (node (node (lf 8043618172539944263818) (lf 1053965468576858208) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15503777987) (lf 1117015860944044104) (lf 15503777987) (lf 15503777987)) (lf 140203907735727) (lf 94568470110252)) (node (node (lf 55528894341157) (lf 9150666019036560490540) (lf 55528894341157) (lf 55528894341157)) (node (lf 62127843434573) (lf 9371972933313251541088) (lf 62127843434573) (lf 62127843434573)) (lf 3113076) (lf 119856096297032))) (node (node (node (lf 188423) (lf 1116976278525247512) (lf 188423) (lf 188423)) (node (lf 11437512784544503578662) (lf 1080963973643829302) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410617757850) (lf 765696601867108374) (lf 120410617757850) (lf 120410617757850)) (lf 3408183)) (node (node (lf 14161191059) (lf 1144014371380248630) (lf 14161191059) (lf 14161191059)) (node (lf 175926223028272) (lf 1144019866924679232) (lf 175926223028272) (lf 175926223028272)) (node (lf 16040911047) (lf 114360618450986) (lf 16040911047) (lf 16040911047)) (lf 3424615)) (node (node (lf 2080595991) (lf 1144046257217454192) (lf 2080595991) (lf 2080595991)) (node (lf 120410282221763) (lf 8412670172889455689804) (lf 120410282221763) (lf 120410282221763)) (lf 202317723713616) (lf 131951865233419)) (node (node (lf 129205167022243) (lf 8486367063997741006900) (lf 129205167022243) (lf 129205167022243)) (node (lf 132506252353741) (lf 9150666053121420951658) (lf 132506252353741) (lf 132506252353741)) (lf 3227907) (lf 1117018061242564708))) (node (node (node (lf 9887797105876965343236) (lf 8634058094784834912280) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550758555) (lf 9150611981338590085174) (lf 12550758555) (lf 12550758555)) (node (lf 14967070927) (lf 10335076378) (lf 14967070927) (lf 14967070927)) (lf 3506497)) (node (node (lf 117110136316053) (lf 1144019868938387520) (lf 117110136316053) (lf 117110136316053)) (node (lf 14161633475) (lf 8486529200181396406336) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 114362363281476) (lf 61030076604459) (lf 61030076604459)) (lf 3473779)) (node (node (lf 53328528744465) (lf 9150449846254446313516) (lf 53328528744465) (lf 53328528744465)) (node (lf 1495237412451287052) (lf 8412724220483030745172) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 13651122103079349665842) (lf 1144008871808172043)) (node (node (lf 1433647) (lf 8855355988668131672116) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 81373255860236) (lf 14295916739) (lf 14295916739)) (lf 3326221) (lf 1035913686403563544))) (node (node (node (lf 81605370723245044590002182) (lf 837764099160358956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 864793395117523100) (lf 1008908577555415098) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 15101206689) (lf 104464342564896) (lf 15101206689) (lf 15101206689)) (lf 3457357)) (node (node (lf 18143619768341) (lf 1008922875233304660) (lf 18143619768341) (lf 18143619768341)) (node (lf 125908377182403) (lf 981901273039798344) (lf 125908377182403) (lf 125908377182403)) (lf 69826572574827) (lf 3506557)) (node (node (lf 8265006124671624773784) (lf 9150539918246993887276) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 6375989323) (lf 9372062998708729348180) (lf 6375989323) (lf 6375989323)) (lf 8523800679) (lf 1080966174479351866)) (node (node (lf 62126769446959) (lf 8412724202890844700724) (lf 62126769446959) (lf 62126769446959)) (node (lf 117112082825364) (lf 9395634188) (lf 117112082825364) (lf 117112082825364)) (lf 3244315) (lf 8855247886883911794712)))) (node (node (node (node (lf 873787397950750852) (lf 8412580072309605793816) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 6863008549520194945170) (lf 7822257256844736544822) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 50033349713947) (lf 9932406804) (lf 50033349713947) (lf 50033349713947)) (lf 3457325)) (node (node (lf 10805715085) (lf 1053941279321047092) (lf 10805715085) (lf 10805715085)) (node (lf 140200551866551) (lf 9150620990736868098106) (lf 140200551866551) (lf 140200551866551)) (node (lf 13134604253569890156580) (lf 111055640854566) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3342687)) (node (node (lf 86322065875085) (lf 1035953269090599012) (lf 86322065875085) (lf 86322065875085)) (node (lf 1477224663142154308) (lf 1117018059967332424) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 140203773485263) (lf 100066028249142)) (node (node (lf 56628540203047) (lf 8486322028001467220020) (lf 56628540203047) (lf 56628540203047)) (node (lf 62127843418185) (lf 9150666047623862812768) (lf 62127843418185) (lf 62127843418185)) (lf 1720444884563640382) (lf 981896878281670732))) (node (node (node (lf 1253509) (lf 8412634115505134338072) (lf 1253509) (lf 1253509)) (node (lf 16510279858) (lf 9150503894947532996662) (lf 16510279858) (lf 16510279858)) (node (lf 69825498701915) (lf 311318) (lf 69825498701915) (lf 69825498701915)) (lf 3391803)) (node (node (lf 1220629) (lf 981886983817871418) (lf 1220629) (lf 1220629)) (node (lf 12953575585) (lf 8412670166292385923136) (lf 12953575585) (lf 12953575585)) (node (lf 16175128805) (lf 8781505956480817807402) (lf 16175128805) (lf 16175128805)) (lf 3441003)) (node (node (lf 6375596055) (lf 8633886968994110799916) (lf 6375596055) (lf 6375596055)) (node (lf 8043708269824413548682) (lf 9150566957436944203852) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16175194321) (lf 136349911965816)) (node (node (lf 8633913990596238000266) (lf 9371810779537410097204) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1080987069898670284) (lf 999883787524096026) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3318163) (lf 1144050654123114616))) (node (node (node (lf 112709673787525) (lf 8412724187497681911832) (lf 112709673787525) (lf 112709673787525)) (node (lf 102816351084699) (lf 9150639002936354357302) (lf 102816351084699) (lf 102816351084699)) (node (lf 140202699612319) (lf 8781415875692177211418) (lf 140202699612319) (lf 140202699612319)) (lf 3342661)) (node (node (lf 6641530511650192507012) (lf 123155772080200) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 46734143692867) (lf 9150620994035402981440) (lf 46734143692867) (lf 46734143692867)) (node (lf 1630361895557480490) (lf 114362765934666) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3424633)) (node (node (lf 87046201075363972919787536) (lf 1008900880974020652) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 112713566560397) (lf 8486529211176512684116) (lf 112713566560397) (lf 112713566560397)) (lf 1859795) (lf 1116991671687872519)) (node (node (lf 7449485359) (lf 8412670159695316156468) (lf 7449485359) (lf 7449485359)) (node (lf 1728659) (lf 7305604284502109274124) (lf 1728659) (lf 1728659)) (lf 3260687) (lf 1144000077460652056))) (node (node (node (lf 1695889) (lf 1008900885000749100) (lf 1695889) (lf 1695889)) (node (lf 69823350956091) (lf 1080966172667084858) (lf 69823350956091) (lf 69823350956091)) (node (lf 7181475939) (lf 114359947362336) (lf 7181475939) (lf 7181475939)) (lf 3244369)) (node (node (lf 1269787) (lf 1080980469271363668) (lf 1269787) (lf 1269787)) (node (lf 125908377182341) (lf 1053958868151468104) (lf 125908377182341) (lf 125908377182341)) (lf 62129856897071) (lf 3408255)) (node (node (lf 1335331) (lf 8486484153190006341676) (lf 1335331) (lf 1335331)) (node (lf 14027448523) (lf 8634103167064992415834) (lf 14027448523) (lf 14027448523)) (lf 2040055) (lf 1144016568389681163)) (node (node (lf 11215908654132681342992) (lf 8486529193584326639668) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 2023647) (lf 107761535320076) (lf 2023647) (lf 2023647)) (lf 3211553) (lf 7084369463003828371480))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9371765728147973521432) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3959857203) (lf 8634112153373526245428) (lf 3959857203) (lf 3959857203)) (node (lf 2040021) (lf 7231979437793722482700) (lf 2040021) (lf 2040021)) (lf 3227943)) (node (node (lf 1695903) (lf 1144008873822109740) (lf 1695903) (lf 1695903)) (node (lf 69823216705591) (lf 9150503897146556252218) (lf 69823216705591) (lf 69823216705591)) (node (lf 15369789635) (lf 311332) (lf 15369789635) (lf 15369789635)) (lf 3473749)) (node (node (lf 120407194837147) (lf 1035947771532460122) (lf 120407194837147) (lf 120407194837147)) (node (lf 1026937276964839556) (lf 1053962166686400584) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 110621361578709332299202606) (lf 85772107710471)) (node (node (lf 12013887651) (lf 8412724198492798189612) (lf 12013887651) (lf 12013887651)) (node (lf 14966972619) (lf 9150639022727563657306) (lf 14966972619) (lf 14966972619)) (lf 2023655) (lf 1008911876090232843))) (node (node (node (lf 4630683653) (lf 918817891968155672) (lf 4630683653) (lf 4630683653)) (node (lf 11363716796102272647188) (lf 7822284278442500816950) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245066955) (lf 107762072190996) (lf 122610245066955) (lf 122610245066955)) (lf 3260721)) (node (node (lf 1204243) (lf 864791194482769974) (lf 1204243) (lf 1204243)) (node (lf 7084410014100092207262) (lf 918839882200711232) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 65428391780423) (lf 13959299110) (lf 65428391780423) (lf 65428391780423)) (lf 3375461)) (node (node (lf 10537312397) (lf 1053968767111741542) (lf 10537312397) (lf 10537312397)) (node (lf 58829979623499) (lf 1144040757645852744) (lf 58829979623499) (lf 58829979623499)) (lf 9372026984762366017710) (lf 116558702215179)) (node (node (lf 58827831894059) (lf 8043618184630142189620) (lf 58827831894059) (lf 58827831894059)) (node (lf 101553310987325458780586000) (lf 9371999957110039068772) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 140203773386943) (lf 1080983764853276683))) (node (node (node (lf 614411) (lf 8486457120597125791768) (lf 614411) (lf 614411)) (node (lf 1414164371814629418) (lf 9371900852629469298742) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101321435) (lf 13959299094) (lf 15101321435) (lf 15101321435)) (lf 3162431)) (node (node (lf 10182981044251920580612) (lf 105563585839168) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 13356277955) (lf 8412697187890150195264) (lf 13356277955) (lf 13356277955)) (node (lf 2040039) (lf 13959299120) (lf 2040039) (lf 2040039)) (lf 3375473)) (node (node (lf 12819095707) (lf 8043618180232095678508) (lf 12819095707) (lf 12819095707)) (node (lf 1679437) (lf 9150666036628746534988) (lf 1679437) (lf 1679437)) (lf 958515) (lf 864785690750451723)) (node (node (lf 24741897609229) (lf 1026919677798449204) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080987069898653840) (lf 909820591069544490) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3547567) (lf 864776900563173400))) (node (node (node (lf 112711552966797) (lf 9150611964845915668504) (lf 112711552966797) (lf 112711552966797)) (node (lf 1532061) (lf 8043645209526441345082) (lf 1532061) (lf 1532061)) (node (lf 53332689952801) (lf 114359544709146) (lf 53332689952801) (lf 53332689952801)) (lf 3293511)) (node (node (lf 30238247673875) (lf 136349911810120) (lf 30238247673875) (lf 30238247673875)) (node (lf 55531042054213) (lf 954875276826345544) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857656139978) (lf 7674728344649111994430) (lf 130857656139978) (lf 130857656139978)) (lf 3187075)) (node (node (lf 123705863938201) (lf 7822338316140471222316) (lf 123705863938201) (lf 123705863938201)) (node (lf 114362968211596) (lf 8634112170965712289876) (lf 114362968211596) (lf 114362968211596)) (lf 958565) (lf 1116992771199516679)) (node (node (lf 7449468967) (lf 9371900851529957670964) (lf 7449468967) (lf 7449468967)) (node (lf 1531287650685304900) (lf 7674566187574735667212) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3227925) (lf 810731500642664472)))) (node (node (node (node (lf 1597573) (lf 8412553050711841521688) (lf 1597573) (lf 1597573)) (node (lf 12148170915) (lf 8855491096656953032756) (lf 12148170915) (lf 12148170915)) (node (lf 2039961) (lf 8191291194421656813580) (lf 2039961) (lf 2039961)) (lf 3195179)) (node (node (lf 2214731789) (lf 98966516072500) (lf 2214731789) (lf 2214731789)) (node (lf 106115691405495) (lf 9371900854828492554298) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504007331) (lf 13153894436) (lf 15504007331) (lf 15504007331)) (lf 3391835)) (node (node (lf 120409073868947) (lf 1144034162589548634) (lf 120409073868947) (lf 120409073868947)) (node (lf 98531217785703672605851654) (lf 1026943867054456904) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 132507192090799) (lf 1080947480969019399)) (node (node (lf 55528357404707) (lf 9150620983040286703660) (lf 55528357404707) (lf 55528357404707)) (node (lf 16040845519) (lf 8486529217773582450784) (lf 16040845519) (lf 16040845519)) (lf 206716307161204) (lf 116553870278663))) (node (node (node (lf 10000375941) (lf 1026904284635660312) (lf 10000375941) (lf 10000375941)) (node (lf 1499191) (lf 954863182198407222) (lf 1499191) (lf 1499191)) (node (lf 122060489244874) (lf 122055723565076) (lf 122060489244874) (lf 122060489244874)) (lf 3424565)) (node (node (lf 1812127763) (lf 1053942378832674870) (lf 1812127763) (lf 1812127763)) (node (lf 9371806279240076607646) (lf 1026926274868215872) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 16040911075) (lf 11408900138) (lf 16040911075) (lf 16040911075)) (lf 3506533)) (node (node (lf 2214846487) (lf 1117021360918298730) (lf 2214846487) (lf 2214846487)) (node (lf 99740291233317385788735498) (lf 1117024657037197384) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 9372022478413690945710) (lf 125354795688036)) (node (node (lf 129204361732267) (lf 7822284277342989189172) (lf 129204361732267) (lf 129204361732267)) (node (lf 123709085573325) (lf 9150639029324633423974) (lf 123709085573325) (lf 123709085573325)) (lf 140203706269886) (lf 1080987063388209163))) (node (node (node (lf 1663115) (lf 8265123213309972791320) (lf 1663115) (lf 1663115)) (node (lf 12819325107) (lf 9150593966940080570422) (lf 12819325107) (lf 12819325107)) (node (lf 17114603743) (lf 87971265249306) (lf 17114603743) (lf 17114603743)) (lf 3408193)) (node (node (lf 117110136283283) (lf 1035933477881299008) (lf 117110136283283) (lf 117110136283283)) (node (lf 13624729795) (lf 8412724209487914467392) (lf 13624729795) (lf 13624729795)) (node (lf 2040049) (lf 114361960628286) (lf 2040049) (lf 2040049)) (lf 3482023)) (node (node (lf 35736342749209) (lf 7822284272944942678060) (lf 35736342749209) (lf 35736342749209)) (node (lf 44535388872717) (lf 8855419056655101018196) (lf 44535388872717) (lf 44535388872717)) (lf 811091) (lf 1008900880973791243)) (node (node (lf 1351106279510409228) (lf 1116991671688036404) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5704933395) (lf 15972868206) (lf 5704933395) (lf 5704933395)) (lf 3244301) (lf 981870490875019288))) (node (node (node (lf 7527046286980976582794) (lf 9150666008041444212760) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1482925) (lf 918836583665827898) (lf 1482925) (lf 1482925)) (node (lf 193520556703776) (lf 10737713184) (lf 193520556703776) (lf 193520556703776)) (lf 3195211)) (node (node (lf 10256632912558071889926) (lf 1053954473460580428) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 97926681079912863791333380) (lf 1053954470104891464) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1071985919098699946) (lf 3416479)) (node (node (lf 123708011454609) (lf 8412670155297269645356) (lf 123708011454609) (lf 123708011454609)) (node (lf 6376005711) (lf 9150639019429028773972) (lf 6376005711) (lf 6376005711)) (lf 8523817079) (lf 1008908580441292858)) (node (node (lf 16040583343) (lf 8855419039062914973748) (lf 16040583343) (lf 16040583343)) (node (lf 14295916741) (lf 909804095509151756) (lf 14295916741) (lf 14295916741)) (lf 3277079) (lf 8264952076524132401176)))) (node (node (node (node (lf 1335443) (lf 7822284261949826400280) (lf 1335443) (lf 1335443)) (node (lf 12282388627) (lf 9372026952319524274228) (lf 12282388627) (lf 12282388627)) (node (lf 1794139) (lf 87970862596116) (lf 1794139) (lf 1794139)) (lf 3375405)) (node (node (lf 5436088337) (lf 1008905283047260212) (lf 5436088337) (lf 5436088337)) (node (lf 140200686117047) (lf 9150593969139103825978) (lf 140200686117047) (lf 140200686117047)) (node (lf 1876069) (lf 882809985133166628) (lf 1876069) (lf 1876069)) (lf 3211615)) (node (node (lf 8043618172539877081226) (lf 1080987066341130336) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 15503843527) (lf 1035953265466703944) (lf 15503843527) (lf 15503843527)) (lf 140203773485287) (lf 98966515908615)) (node (node (lf 55528894275589) (lf 9372062976718496792620) (lf 55528894275589) (lf 55528894275589)) (node (lf 53331750412361) (lf 9150621011627589025888) (lf 53331750412361) (lf 53331750412361)) (lf 2089087) (lf 123154631229512))) (node (node (node (lf 319495) (lf 1143997876692123672) (lf 319495) (lf 319495)) (node (lf 11437512784544503578646) (lf 1116992771199664182) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999919527894007962) (lf 10334978070) (lf 999919527894007962) (lf 999919527894007962)) (lf 3424567)) (node (node (lf 12013756563) (lf 864793393506025530) (lf 12013756563) (lf 12013756563)) (node (lf 175926223028256) (lf 7822338327135587500096) (lf 175926223028256) (lf 175926223028256)) (node (lf 16577781959) (lf 122057199960106) (lf 16577781959) (lf 16577781959)) (lf 3457383)) (node (node (lf 4228112411) (lf 1144050655263965304) (lf 4228112411) (lf 4228112411)) (node (lf 129206375243971) (lf 8855392030659290234956) (lf 129206375243971) (lf 129206375243971)) (lf 202317723713584) (lf 131951865454704)) (node (node (lf 6862972516324592599178) (lf 8633941016587685855284) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123709085556881) (lf 9372063010803357253738) (lf 123709085556881) (lf 123709085556881)) (lf 3252619) (lf 1117021359777448042))) (node (node (node (lf 81000834017446539126980612) (lf 8855419023669752184856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015911276715) (lf 9371972910223507357750) (lf 105015911276715) (lf 105015911276715)) (node (lf 17114587355) (lf 93468823470106) (lf 17114587355) (lf 17114587355)) (lf 3522881)) (node (node (lf 117108525670533) (lf 112160655638600) (lf 117108525670533) (lf 117108525670533)) (node (lf 15235375299) (lf 8855464081656258527296) (lf 15235375299) (lf 15235375299)) (node (lf 1630363545429098570) (lf 130855037943876) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3252619)) (node (node (lf 53330676293657) (lf 918828887084433452) (lf 53330676293657) (lf 53330676293657)) (node (lf 1495239061920055308) (lf 8486511196778003169364) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 2023651) (lf 864790088797028363)) (node (node (lf 3288719403) (lf 9150503893848021368884) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 693631310979350540) (lf 14295916691) (lf 14295916691)) (lf 3162383) (lf 1053928084913078296))) (node (node (node (lf 1187979) (lf 864785696924631084) (lf 1187979) (lf 1187979)) (node (lf 1564735) (lf 1026922976333332538) (lf 1564735) (lf 1564735)) (node (lf 123709957996704) (lf 107762877497376) (lf 123709957996704) (lf 123709957996704)) (lf 3490125)) (node (node (lf 10805780629) (lf 1026937273742819412) (lf 10805780629) (lf 10805780629)) (node (lf 125908377247941) (lf 1008922871206674504) (lf 125908377247941) (lf 125908377247941)) (lf 62129856929871) (lf 3539325)) (node (node (lf 8265006124671624773776) (lf 9371900847131911159852) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 6375989319) (lf 8412724223781565628506) (lf 6375989319) (lf 6375989319)) (lf 8523800631) (lf 1116994970222804999)) (node (node (lf 62126769446957) (lf 8486511179185817124916) (lf 62126769446957) (lf 62126769446957)) (node (lf 1827027) (lf 936825693676109836) (lf 1827027) (lf 1827027)) (lf 3277083) (lf 9150395792063801491480)))) (node (node (node (node (lf 1409392645) (lf 8486367048604578218008) (lf 1409392645) (lf 1409392645)) (node (lf 1482805) (lf 8412553067204515938358) (lf 1482805) (lf 1482805)) (node (lf 1558297154224275530) (lf 9932423188) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3522861)) (node (node (lf 14026940557) (lf 1080962877085319220) (lf 14026940557) (lf 14026940557)) (node (lf 140200551866543) (lf 9371981919621785370682) (lf 140200551866543) (lf 140200551866543)) (node (lf 1603345245796859940) (lf 12751192102) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 3408225)) (node (node (lf 10537361557) (lf 1053967667600113764) (lf 10537361557) (lf 10537361557)) (node (lf 180325276262470) (lf 1144039658134208584) (lf 180325276262470) (lf 180325276262470)) (lf 140203773485231) (lf 102265050841099)) (node (node (lf 10846928735012479320070) (lf 8633895980591412068404) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 62128917192781) (lf 9372063005305799114848) (lf 62128917192781) (lf 62128917192781)) (lf 1720444884563509310) (lf 1008918476045942860))) (node (node (node (lf 10201727108) (lf 8855355973274968883224) (lf 10201727108) (lf 10201727108)) (node (lf 16510337207) (lf 8486457137089800208438) (lf 16510337207) (lf 16510337207)) (node (lf 69825498701903) (lf 111055640854550) (lf 69825498701903) (lf 69825498701903)) (lf 3440955)) (node (node (lf 46732801122323) (lf 1008908581582143546) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953567392) (lf 8486457142587358347328) (lf 12953567392) (lf 12953567392)) (node (lf 16711999717) (lf 12751192112) (lf 16711999717) (lf 16711999717)) (lf 3457387)) (node (node (lf 6375858207) (lf 9150395803058917769260) (lf 6375858207) (lf 6375858207)) (node (lf 8634004080183119200394) (lf 9150593979034708475980) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16175186128) (lf 139648446849150)) (node (node (lf 8633913991695749628042) (lf 918833285130944564) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1008921229322190992) (lf 855771897982861344) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3416479) (lf 774704908015599640))) (node (node (node (lf 112710479126669) (lf 8855446045267516456984) (lf 112710479126669) (lf 112710479126669)) (node (lf 855786745484361882) (lf 9150666024534118629430) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 17114587343) (lf 10335158298) (lf 17114587343) (lf 17114587343)) (lf 3162439)) (node (node (lf 7822122132367603810436) (lf 125354795368520) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 55530505150531) (lf 9371981922920320254016) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407411962059) (lf 122059347443786) (lf 131407411962059) (lf 131407411962059)) (lf 3449251)) (node (node (lf 123705863954589) (lf 1026915279751938092) (lf 123705863954589) (lf 123705863954589)) (node (lf 114362968260804) (lf 8634103163766457532500) (lf 114362968260804) (lf 114362968260804)) (lf 1859763) (lf 1116991671687872523)) (node (node (lf 3154468903) (lf 8486457135990288580660) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 8191048000041778364428) (lf 14698569923) (lf 14698569923)) (lf 3293455) (lf 774702703623634968))) (node (node (node (lf 1302667) (lf 1035922482765021228) (lf 1302667) (lf 1302667)) (node (lf 35738356211759) (lf 1116994970222919738) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181492323) (lf 130852622024736) (lf 7181492323) (lf 7181492323)) (lf 3342673)) (node (node (lf 50031738740763) (lf 1117009266290393172) (lf 50031738740763) (lf 50031738740763)) (node (lf 1026937276964839618) (lf 1080980466318344264) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 69826438324327) (lf 3441023)) (node (node (lf 2617548835) (lf 8634058105779951190060) (lf 2617548835) (lf 2617548835)) (node (lf 14027448519) (lf 8855464095949909688410) (lf 14027448519) (lf 14027448519)) (lf 16712130743) (lf 105557948628999)) (node (node (lf 11216124826914795126800) (lf 8634103146174271488052) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 2023623) (lf 108861046964236) (lf 2023623) (lf 2023623)) (lf 3244321) (lf 819738699897421848))))))
set_option maxRecDepth 524288 in
private def p24607 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x186637786188b6b1b5c2da46038dae180a2f3c6d70bcd175e37385d68cb31b9c33646578cb2195a322c6590c8918ce32c86328c3f196430f46a38d4a1a8a349c6a50d251a2635286888cef1a9433b46b98d9e1afa35bc6cf0d6d19d636786748d5b1b3c35645bb8df616ea359c6fb0d711a7637d86b28c97192c34e467f8c9619fa32ec64b0cb91a6e34d86c48c031b0c30045b38dd216ca2cac6f70b291b5637a85948da71bcc2ca45558daa15522ddc6d30aa9001e2dd80068b7316e400345b58b6a001a2d9c5b3000d0a26121813703c20a2266fc0371ba9333605780351b3130e60968c38996315ac69d41b9809a06e264ec04d1a8d31860518d18867b013c19e4071809201c2036c04900d90cfe027833e8687013c1a141bf809a06fa0dbc04d036d06ee02681ba837b01340de406b809201aa034c04900d101be024806e8227012c089411180960442629c02d1a45183630681aa987f15e46854c39808602ac081461d89220072303c6310b6f1b3c30e443b8876337a0d6cccd035a318464e8cb1187e010c09b8243015e00dc0f28185046616da0d6cca51966076c0d68c390466061402280371afe181c36b86110356070c62941ad830a01140ed8243035a184436b8607006e076c6ee8d7e9b2302bc01a8d908b6f06b42db86109bc302941e24ddf88c6372e1ec84348bef372c2fb46498d3619226eecca504663112305c1d9012235fc0e2860a9bb7010404881c90042014a684c04d1a11345e0168d169bb307b429745dd883a342a0d0c037034101d62ee80749baf36b402b48a5914a0a0c45b43a98a660ea26eac1df1afd374e330866f8dd219ba1a0c04f06810d1602783449b1b363403a45e18bc201d26e2c2451a15175e2eb80749b07360c0d0460b80a637143054d919b221842100c2b30401365e00380751b2e16ca30ac69b0c29374604483c49b5b36b403a45d98bb201d26e7c27d0569373637e863d8dde18f26e5c6c30c25372633f864b0ba9371e30a8dc58d36174a6b1c6dd0ca1163e2c786ed8b2a1b6c37786ec8b2315941e585908b8b1714344468f8dde1a3a36ec6df0db9177e2ef80748d071bbc3414d3b840e0892306c60d1a7607f231dc2b51ac618ea6e1c3b50a7d370610382238ad6088a157c147055d36fe2b2856f0b1d33de67b85949b7b11ec6824d79813a35e26d4c09b1b5136ee05081709b731b9c3064629808a01d43148d7e8c471b5c30345ed8df618ea2dbc5b70bda03c2307c60f0c4607fa69bc02b1a6d173637485cc9af735ec0ff4d0b8aaa165468586d29b6f35a42cf4d6f8aca35ba6daccfb0d4d363e2aa8d8f0d4d36ce696849a9b4b011401b81851b4a06ac3028db18dd2183a314c6290c0d36be096807500aa36b62eb86e70b9536ae04881c903fd36a6024802900d1369e27a892a8bb7176c03a46638dae198a6d2c1850341368e02981fd1b431734311c6e90c45367e027837d0115367636b85ec8c531b5c2ed45bd8b7a18a26bcc049024635e22f4c6e70bd1366e36185f69b3304d407545f38dd217ca32fc6e70cbd365e37485d89b2b17ec0ad4d8d9b1a177a08ac04b0229364e03a85db1b2316dc2f680ec8bdf17bc36186088bcb1ba42f24d8f8df61b4a6c0c04d1b0134a60278d289b1b067c6c5c5bd0c15362623e8d8789ae359e6b386b89b0b1bf435dc6ef0d75360e30580750b7a177a6c0c1eb037535fe0c2819e9afb07f46bdc0750c421b9c2eb4d79805e01a26bbc07900f60aba366c5370b87170c36645c98ade17242ce4d758aea35ce6b4859c85570e441af41178096045a154c2ab010a0aa26b8c087055918e628885aa8b8f171c31c4d5b9ab618ea37ccd6508d116461f486890b2217162e286e28b931be42e486d90b1935be6b48d5c9adb017c1b34d6b8ae216326aec56f0b3d18b6377862c88db16542368d5d0dd935a637c8d678b921bae37585949acb16fc34f4d638b9219326b0c6a30b8a195415b4d5f8aee167a342c157056d170634285c10de31bc42ca4d5d8dde1a7a6adc6fb0c5534ae112862f8b2a34ac3174d59856e355e32785bf8b7e1bb42ca4d55862a0b626a9c3b90a7d354636f86849a9f15ec2d54d4d8d261a94321468d8df61a326a5c6df0c5d352600b8019092906e60c481ed0371351e0f581b69a8b0bdc1af4d4386720d7a1e3c59b0a6a1be437d86c6877b0ef403e83c69a8315dc14182349a7f002c00c83009a3b0b3c68e4d3d809e0e1416783449a771b9c31046478dce191a69cc07d010e05ca69bc0a101ee00fa69ac6651a671b0c2f744b7863212c425b85629a63020c00e4d2f8ace127c696c5950d5634ae36f86f09a530e1c1a24695814a1a52693c38f011534961b583aa9a47028434ac0fb007d05ee373869482eb05ec03c81749a430e041e24d1f8cbe1b9c33c4d1d809e0e1419e4d15809e0b2468a4d1b858e0c6268cc37f0789345e051803e9a2b0d641be833c9a27165415a86ed0dde193a67bc6f10b8218bc37685bf0db633da688c3271a1f107c686c5950d1a342e37d86ea9a1307b40dd4d07864e136a682c5650b1e126c681c6db0d531bbc3544d01839633fe2ca861d0d9e1bca67ec327084933ee37d86f899f315942b9859087af0f541eb801c99ef16442a6822299eb07dc29d4cf3841209e41234cf183ee072a2c6c5650b1933be1ce83a3167d) (q (ReplayFast.packedGroup 6 0x35d627f8d749cf7069437585ed048d39e60c381890ac50cbe1b982c50622374c1974e779be60d1273ac5750b3939ce0a1808a9ce313e45974e6f88fa1272736c5651cd71bb467c4e6983ee344a733c5371ccb170c3704e639bd633e2730c38d0b5112e61fd82d30b5212e418c45d19b36174402a4e5f809a07ac0454e5d816e045a6c9c0351b251bee09a86fb0bea040a72dc44f055106ae0eb8181038606aa723c3851c8d39660a3825b03d60a9a72bcd4b0ca139560d284f51979394e23d849a9ca311ac727c6a30e050396058811081c3039400580e09c9b15ac3754e4b84fa1654322824a9c93027c1e14e47859e0c62722c5690da5390e24c8e418ce61af271fc5690b820fb271ec2270aa21272183c56b0da50bfe17f800f060d38ee36985c30a7538e604f806c9c6f00c41ae82c9060138d631982229c67157c2514e31887a11aa717c3391b1938b634186a90932153c1f34e2b87a60fd2714c27d0495389e02080451bcd389617b83f49c471bac35984da9c43162c2014e1f840a0a0c11b4e1d8da61ae426e4e1b841608b270cc2f70945385e21c84309c2b15bc709c5650b1d384624284e69c1f0ce42174e0d8d3e11a2705c43d084538266a883e89c0f07ac1564e058db61632701c6dd07d2152c2c64e0182ae11ba6ffc549093137de6fb82249bfb0b6c24c4dfb81ae0fd26fcc489090e00726fbc54d0b1937d60858df387b210c26f8c44f08ed37be28a8513011637a41dd84769bdb14540454deb9ac60ada6f4c16902be022a6f3c1f7039937962db86409bab07bc29447718b0616b23acc2db06bd1cc63988dd50ee11cc63ac856b0e611d6602180450dd617b412682070e631cc413887589bc715ac37582070bda09326eec2070499375e36e86bc9bab099c39846918d221b742c6442587961092157c1eb04b60aba6e3c049013a022a6d7c4ad0d6e15526d2c341068a0b241b34da38bd2172a6ccc48b09cd01ae014806a9b2b11546c8c3d9085d363e2c185aa81d704ec11980ea9b1b0f64223842e9b07024c011834f00ad35fe0888115017210ba6bcc043006e079409b8d8c8c3b124c30e4d478b0a16a2168c2d305a2158a693c2cb06010dfe1bf83189a33144c2d44ce186de175a66fc583089e16b2666c51d0b5133162f48d949927142c2754c7b84ce0ab2622c47b09392fae0a582a68de7090c09b81028c2b052c039419b830206ac379819a8b73056c30085b88c2714b429585ef891613b2286c2c106190e56286808a800f001c662439382b601542e685fc800f001c65941ad85960c120c2c38f035901ce0f78d2680b31214276400798ca0e4c0798ca5030a076403981c5035618542e98091008a00dc003812d17d6177c02c802319a6345c66e83950bdd0e4e6328ca5030a076403981c5035618542e986130c0202440228037000e04b40ad85df00b211941b483470726337405183be80e73194600809b005201cc079803e835b169c0d64073988a01cc652800718f607040938da880e7026c0394c7b825a07640c28d91035530e6103824698570d3c02a4beb812a071468c46f7844618b432782b48c87190c349841e8c47082412486118bda1baa240c2c7060110ee00d83028443175c6ca41ad83de14b2039c007012a32940c281ad090201cc0798221012a04b40c2803703ae011435a81ab0bde18443098db10c46366c30085d91856067c61c84fb015608bc1208ce102b6041415485a70875183637b82a681ef18bc1114007994a06b4003860d01ed183e2d382ac800f31ec307800697970aa415385830def07bc2d4460f813a03cc039c029007d001e00380730c190c3e160830e8c1b02446004073800e31ec69b8073038204946d4407380e63292301c5830b5101ce0c281d7035618446ce80731856311405580ec800f32940d6800701ed048e09a80af01d903de13b81851a8e011437b860d038a2faa003cca5035a001c63d8185008a050c04e8d790246070430682b101ee05c22f7c1d70c1e06aa240c045056218340e0826d1b51001e110800685c334b424e42218386324a0ccccdf0bde3332003cca5030a00dc0eb80450d6a06ac30886150bce180c311819f0af22f2c61580ab1926009400381990336031c240822105c212641e68d8e9a8f0adc5e58d569a771a3420f4d1980a6371c0d546fb9b3a03b237bc0450386060430642cb859a0b2c2b146f58b06113c2d446f38c061842377c6a308d11ba60ec86cf812200840e486ce8dcf02941df46df8cee1b52304c09103b200840bf81c9033e18142e6805281e3182469980f08daf162c11d423f824a01a211cc2390ab608fa306c1d70c191b3e0208da28c17010430546c58082375a361c0371b051afe0478dae8403076c10046b583be369224ec5670939040e0218102833f00dc0cf40578082015a02dc04100b506ae02281aa820b010c082430f80720c3a029c04100a50cb6023832c861b00e4186431180720c42078c03501e103b601a80ec81df00d407740eb806a03aa195c04706550156020805480b3010402c46ab873e0d42113c56b044d08962b58224845315ac11443ed8ad20fb21f5c56907d50fa62b483e8865f011c19745938aca164a1f3c56907cd127e2b3849e8933159c24c449b8ace126a352c6df0d6919ae36f866a8c6f1b7c31b46738dbe1aaa336c6ef0ce5) (ReplayFast.packedGroup 6 0x8a27b2cd670e5d3d8e1d18d649ec315ec2d64f5f9b9a167231fc5671c39182e305863e9ebb352c6a883e90aa6089270ec47d1c393d6e0f6852a8c171b746df44b987fe12e201bc0370c153c7604a8f1c8727023c1c94f138aea3c4a3b7c2e50edd06e62af81b880e7012403940578042015a615c09318551bee05786fa840302541004f3382923cca7acc2831abd3d5e25487308173052405c4f5586820cfc1e98f5385920fd27a8c10b0865377602180451bb93d3e1c781ed01153d3623f8e1c9c4f0e7c2344cff99fe389a7a5c675060d3d260b584769e77042c79d4f4799fe07327a2c56b0b29097e109823a847f0a5c77641b984be09940dc409d813a08fa7a1c38903da138c2944f41871e052c2d384629e7f115c6f94e6f85d239ba79ec429164e13cc596442989f213d459040b9817210a2039c09b00e5067e0bf81e5033d01ae04d806a9e770f4c21840e58292039279cc48f00393cde25a8ef49e6b02e421681169a8f0ab46a382a69e670e1c21584628a4f124419b84e68a4b149404485269e6300c40344d8385820db46c185cf0cc60c32797c02d007d3abe2b88eae9e5b08146854eaf88f63abc2c64f2b87960f9a1c9c01f07253ca6302819e9acb35942374f25825e3c92793c3f70ac52fbe020804717dd3c9604a8d929e470aec23786a30ca93c8609780ed815203b278fc13d01d93c760e480529e3707dc15d4f19803e023c02a4e659e1a1052325ce650a69015e0e480568bc3178432584409e2f05fc0cf4f15834a33ca789c4f9095517162e285929e2315842ad84029e1f0654114849f982a127a786c3d107e9000633286631a66176c00080ec8d7f010c35f4f0b8c5a08a2712c3d11c493c2623c84989e0f0ce42734f0580ce0d9a361c17f0d853c0e2b7858e86570b141954ec79d8e164a780c195093d03a623d849881cf03a40738d968e4b03041f646f7840a1bda381c7251ca50f1e2ba84f9078d1bbe2cf86ef0e053bfe1418d5f056a1c1632b87049dfb3ac46584efb841608f277cc7931c191b0e0ec86c283cf05fc0f381a09def00a404d803e9deb0e3418c4ef3891613ba778c07d00f6169c2974eef85920cf20bbc47302ed3bb62c285aa885310a408b4eeb84ce01a26cac3db05ae158a198c3311b293ba617e84a29bd737ac2c94ee782de0edc23b44df8712137c16b833e8c87122c2a6854b0c8537a66f484768c87366427483230346190c1234ed58d6618aa762c32309ad3ad644c87d3018223da757c6db0d521262749c5111c8716042d44e3d87a2162c2b14e3585ce38d41f5854f0aa6127460a82249c6b1a1c34586ad0c6638f2625c551044d1e9617387a388fa12623cfc54b0a9a3ad23cec585052e16b23cdc3d9085e391c201479785ca12623cac1431cbd1e4e1738e2c87cb153c1f2849c8eeb0ce41b2476f88f612641a886770d5d1d96369867506ad1d1623e8e4309ad1cfe21e841e8e6f11f435386b309ad1b7e36f86aa8e5f13cc23f84d68e5b0a0c15b45ef809e01342f7472b8ad63b1226acc99194a135465546cb8ce61b2a394c47d09361c9671a86b08e47352c1114007800e1c8c3bd8e6d0ec91c8e003840b099e1d143ba876f010601dc3b683c5074601240268c03196a07146634007800e102c1368ecf0e79001e76780071d5d1c762bc847f1a1518e62c086388e2b09dc2d5470b8ad208241438e7a8d0307245f94007810601dc02480150012001c2038e9318960efc180870b0f461e5c3d2879f07960b8c1f38bfd0d021a3420f834b19a91c2e003870b080e00540048c4b0602020c03b83bf1d261c743918ed50e2a1e72391c7950e2b0f2c38a471d8f261e6c1cd84690d3e2f342df47158ad201240258ed70daa05343448129017a0fa2385c407000e020c03b872d0e16312c1df470b8e5215a437c8723009e012400a800907460e6c39b872509920c141b040079d261c74136873f0e56013c025804d000e01fc03b80110012106c203840f02e6037c38a870b04d21cba39fc57d0e56101c38a820908721cb4394843d0ad21cfc2d68ee584ee39ea771c2e91a5d3b861ce85349dbf11ec2b38d0a9dbb0e8c7554edb8a7a0f1276cc39f0df1312e0278049002a0024625808300ee013c02484c91d2d3b5e6b2846a9dab0e6c1718cd49da70ba424c471d84da1c72768c4f10b393b3e2b28ecd8b7e3b2e36d85929d931634763ce7d0db53a0613b8cde98970c141b24c359d020892619c49b182b1ab43184c13840a0892399cd4b1b811cbe027804d00961cbc02c8733034a30d460a80f518991cbe38d804b0e5e06546098c4b01ea30ca762c62f1b813b0e0278049076a0d8a760c04f0096112c2194e038daa1bc43448e029d7f0f2c1f44ebd8e161c6c06087289d7711f40d28eb9864e137275bc3cb01823ad61f48eb3844a3ac6319868a9d5f09b439e4ead895e158a755c6d30b8614d2754c1a5049a1364753c6b90c813a963698ea38d5a1262366c6cd0da53a8635c84d89d3f359c26c4e9d809e01346494e9b88fa126a2e3c5730b8d3a662b982090b8d3a063198e808b8f08dc2c685c70dc93a5e1e283629d2b081c6954e93809e012c6e54e9184fa35ba747c2791ab13a3627884ea9d170f2c704ce090de13a262e083e69d0f14e4742c5bf0d913a0e285853e9d031b942c64e7f806201b273ec56b0b7d))) (q (ReplayFast.packedGroup 6 0x24c42658265125e3a4c48f888110fe249a498c09d0dba3cec497809d0dba3cec7b889309b0b15ac781892e8dbb133c36e4d2b8ad634aa686c5671f8130ce6a58c4a8dbb3b3c36e826711411b76767826704ca132c36e4b89832a375a5bec5651bed2dc62b28e6b14ad29061cd846893bf36a41b3424f868a16b41278d949333152470946dd8ad61b724bfc1570fb525ce2c38562923b02f41fa44bf986608a204ec4cb099e027425f826513c22dbc7b88b711d263b244b948fb8506344a25fc4cf099624744bf809d097e09947498a41133213c447d49999aae2e224bfc4cb12fe027448e899916ea15ac1918d8909fe277a4ccc09d133224724bfc09d12fe24724efc4c516d52666262856b1f923dc45b6497f96ca3dc45b1491d813a27944bf891d013a3b244cc8e931fae277a4bfc09d13ca279c1918fca923b132c4ee45c79f86361434d409d8996133c25f809d123a3a4c764897f0646099c2c185c70b5925fe4ff8a11140e3f5c4cf491d899602745be897f1d2615a41918b8909e2099c6c4891c9713013c2d7829f0542354c0454b7d813a12fc520c34112ff160c68c49098ad216fa42ac1951a5d0276267809c8b230ba41738aee813b132c04e8a41097e24942c88265124a21541e585691f8a2844497847702ce1b54435868907d303041f4485592fe27b45be8b87121206542b7847702ce21540608f0a8b232e245098bb7126211dc0b385909483027425f826509960c8c6de8d0d1d6629045cd4eb39efa099c48a4dbd974e15a4509899319ee2eda686cfc5170d29062b48f7d1f1d040e17383e6813b133c25f8103124a099404e492586fa36f204ec4771aae027236ec8851f9a248a04ec3451b4a003c04e469b89fe15d42cd41038996040a2fcc3cb1d11141e1748fd50d0e0f9a081c265097e0c8c08185070bf215a47b886eb0d1a1cfc13389188bf30c8c2b48f7113063f3452045078a0e15a42fc8d0d13f517e67be8267112d141e2b48f0313e1040e1918eb31f76040c133893682070f2c2b48531048224946c4863f0f3e1bc437581e3017e1b74346841f084a0dec09c81030bf21a6c6b58506924b099c4924fbb8ad22e345c1898519ef065467b4eb384ce228a720c0c10f3d36f61da8340948315a45c98d0d170125ce4b989e116be2d9c5208b6f032a15e46de4dd7840a361e2b580f69a0b3acc1f64b5d9f761aba4b8c5691f7923ee19189710ad6341447d8b5c9a0b11f40ca84d71c823a6a4b8c96f12ea25c423e8d6b1bae135a25fcd05097d1b6634e86d89a0b160c128cf3f04a216b248ec569123a23ee23f8d8690ff065423d85711a0916ee10285790b7512fe25f887f04ce240447d84c911fe0c8c2b7858d0db61aec7e184bd11f13f460ca856f0b1a1b6c31682230aa234127e5cdbf0db61aec7e184c513bd21fe2678265097e21fc7e88fca9fbf30541144fd19fa23f7c2b58f711f9a2d8a7efcf7112e93f2e4f28f6f1e0521fe4f38b7112ee3f4c5b244bf90fe132425f492b82ae359225fc4bf10fe099c4958f710ad20c8c49786d30d723f0c25e8928925724dc25e892a897f21fc13388a304ce22742b483231f961b4c35c8fc3097e226a7e5c56904ce3c0c45047a58ce61e92744c5691d1121fe767826510fe3f7c6fa889d110224bc0ca8fcb05ce238a7efc267123d21fe76782651fbe099c1918fe110fe06542b48fb290ff15a444288871b1213fc261887e9fc315a445088a31b1213fc261889a9fbf37d426789228c5f15a43174fdd876a11da7edc19508fe38727ecc57b0b5138766198e1c9faf15e42b3858e9fab1ab43d14fd38ad63f327e8cf7116dd3f3e1c884f10a7d3f360ca8fb29f9715a43788673093a11ec2618926925715a44958fc98ae2163a737c1951c3b0814111435585d215a436a86f11c3a19dc3398355038e39ba7e3c0fd08613f162b48f029f8711fc27f84d69f8311f47524ee3832a3b8a7dfc58904bd3ef636a862f044a1a242a983ea9f771a241f64fb981fa37ca6abc37d1aad3ede1be833e9d930a742c285ac8f3f1e7c7644385859e0e1419f4fb589e236227d9c47d1b653ec62c185629f5f0df41e24f0b9e1616327d6c34506fa0d9a7d5cf0314253d4e027801d01ba3d4a6fdc2f91bf53ea62b2856714053e9e00b8019037e02241a24f91810a021c7c84fa583d638360a382ac8d1f1a3c7064fa38032003c071486d802e045a2c8c86d018216427d0c3db003916463cf85909f3f15dc141859c9f3b0b5c1a24f99853a3e627cdc58709753e662c285b09ab7356c61c4e958ad63a527cbc6890d5d3e561c481ed1f213e4e2c084ba9f2306fc00d8344915f0b6c25145c7925e24241208277053a22bc1028cf90b8e1b6c316868f084a089406086fa9f1f2edc6868b869bef16fc37886db1a9637da7c6c3891f1736541a24f8988f63a92686cd0d0e7d3e1e36485349f0b15d427c859a9f0715f42b14c31986214cc6164b2389ea13fc5914f8181821f727bfc4f509fe2822785cf0b0db51cfe1e5873e9efb0f2c39f856f0d213dee00e821b1ef30f742b14f7787ba38827bac0c10f8d355e1c4853e8573355c15c4f73810a05e2594c27d153110a62148b28985f30946188599185d3dc62b58f029edf15942b489e49edb13e473a4f6b8282022a7b4c2fb06cd1f4606087d09ecb15947b24f678c5e) (q (ReplayFast.packedGroup 6 0xa5415f50f584ee08ea879c6b70e0136d67b68db51ca543c60c98dc0a1df02641b78d7c9c930d6c72450ed88ae3642750c5671d4143ae0a08110875302641d450e9827a03b2873c373058a0c32872c0ab025a04120c4c1bb036e0624273507d814611c483e50e3890a13a2870d0d50c9d437e28584e8a1bb09dc7f050db84f60ad286cc32309cd435e271833ea1ab18f486850d3832a394a868c2070491433e3718d6aa19b0f6422b84029b4b157c2ab823c924b24946d24f1d803e3c72790c0f51e41019e03383649f2b138c7ca4073829601ca02bc09100ad3ea62b58fa89e5b15ac79640e7806a039a000c0350001432e0198d3f01bd43262bd85a903de3d82863c02b007d43162788534a18700cc18050c188a611da6f6c16f0531144e2898dec85330a6c14c808aa17f112c23b5013a026424a85ec049009e0d9285dc04b009e10d285cce4706fe0d7a7bcd07f1ef14186025804900ee01fc83050b78ac21b5a85ac27d1a251fee13e87fa855b052c1564f7380f63dca859c141022d42c601980e2a12b425457250af828604a27fec58b1ff94206840853e839706940e550ad888e37ca76aced509b142ae17b8366a153070c15a50a785ea0f541fa4caf8a1213a2340ccaf0d023222436c86d036d4276027909ca14b09f41244ddf9bbe10ca851c1a5048d428665f8bfb0392323284fc5f9171930ae0118c2aa13b0b2400e509b83d606fa84cd087127d41ce16a833c8b3f167c6af9072a12f09dc36b4f6f8ad63dba297c1ef0a5d0e2e1c58318a10b42144cb4e1f8aee387a84acaa504f22982849c27d056d02ee1ee80baa123041c218508f8b1241ee83f8562a0db41b483d4a1b84fa286a846c1bd21063842845c2071cf5422603d80790559421e4d581a5142142165db81a515493de62c58f78a10713b428781b68b1f083c108801c8adf15942b7858ea0ff085483f508180f601f4297507f842e007283ec381077d41e60ab9078a0f729b41438a2ca0f30e6c2374dcd84fa167c6e6824aa0ef162c1ee82170ac541d62c5823c9ebf09f47af824aa0e715d452c507184fa091a409c279102541be5328287144d41b6141827d14450cbe20d832ea0d7041c21a506984fa091c6e685a096932cc41cd8b48a0cf18dc37f5065816602d42b1506380fa021c0bc506182f204a282fc27d1ed941761ce8e3a93ab27541cd89cca0b70f7c19f44bf832a12fa82cc3911d0d127e24f8222a0af263c0ca8a0aa0ab13c437a504b85d2412a829c44f1d253ed62b38fb50de937266e483aa9c6b030471a5051932a065450a504f850635a47b6504d887211da825c2e715e53ffe17482e715d137be6f785a89f6713cc7d943b7876e0ebc0454d5585e2355269ecfff1a7903de2b380f6a093161c2b18f39891a3ce2823c2f107e933de2b38cf6a08b159c821c195093a1bc27f3c4391fcd12763398d4b0452088c05e8551093a0fd218bc3170975186630c864ea08337241d3461f8c3e33c281fc5671d9940f622f85a89f67159c2df86eb1f661b2435985370386408281dc43909e216c2681c58d1a063a6a81cce6916e540de75883eaa06b0ba41738af09a7734ec35350338ace39a2350c6730d413946728859ea0630c9c1aa502f873e3592816c467057540ae0608f5d9eba1bc2814c2771cd1407e80f8536a04f07dc7eb50258b7e193c78d449d85b61272811c5670b7d408623e84d88c3f3a6c30f86b0a03f39f43644729832a1ca280ec56b032a406e3788d4b0ce6088c80cc55109353c8e0ab8f22a02f07dc67a86538ca60ad248fc1f71cd216fc13b86c9123e353a77cc3a31df13e1e1d187931f0d40562b3892b874624aa750c6d308fa3a82809ce57044940466a7838f1ec103de0ca80f68f4b1e94378500f81823f8a806c5671f65402e1ce8350a013030468246538b86194a803c4f108723f62801c1f7200540162c085aaa0073a1c68984f104ee353a800c3db1f610aae19182aa8d1f1a3c20f4fff870e0d027fec3db0ac53f2e7e58e128d9b07dc3664e8783ee3a1a7fdc1571dad36161cf8d849ff32cdc1d18ae69fef0e7c1cd8afe9feb0e6c4954ff389ea3e7a363c4f310fd1a7634e86c69fe303046954fef8b7e1bf42d04fed870e0cfa7f5c391087211a27f4c39f19e93f9e27885a89fcb030475f4fe3840a34aa7f0c4390b593f5e0ab82ba9fab0f2c19382e307360f9c1a886750d0d33f61e58cfc9f9b003400d83009f97152c7444df588ae37d27b4c0631ed135d65ba8b6f1aea2daa7e1c1f71c753a5e024804f00ee020c74b456f8ade15cc2b88a5a9f7b12242514fbb873e0e8c4df4fad870e0e247ec4f8f88fe13cc26c4f7d87a23ec279dc2190436007269ecd3d08053c2e1d18cf49e073eb41b24eb3813e0f12735c2910b59399e375868d19f937de05e8d2a986b15bc61a4dbd843212242b14d85873625822cdcd690b352e9e2668b8a849f0f242a9824e9427399c6df499389f214d2391c5510e4524c627a84d70a921672493c39f1c75247e2788536923b13e443fc1f70a6d1bde0fb81950ded1b762b88e12849f2474112409d8dba133c265809d14223ea42df86db1ad63c0c5038e931425027604e887f0b063464127487f84ca15ac26586dd099e099c6c28bb7174e33dc4c9409d899e027479d86dd10fe2272440c5651f5521fe04e8f3b0dba) (ReplayFast.packedGroup 6 0x272c17191d70a263a4c503875b0ae2160c2c686db0d063cac4f690ad113a041c6f745138a2622064408a108a27057c4e989cb0992130c4ff8a0702d3159c23d8d2d0f2d057e2058a111102475c7ee83b50eb622740b4815f0a2614fa7cbcf97093147661518eeca3af133c5088fab8aca113c7d551d5832a1c0a8e0c49b182a47028e9d1d3176213fc5da51d389ea13e45d751d197662ee42798bb6a39f18142e68dda9f3311fc27f84ac88bb1174219842f028e15642d84e6b8116116c28e8433085e35fc2ac855d1cd63e642d88e5909dd473622d8ccca397159c2b48af8a1e711ec7c290f31e25472627684e703da14b28e3c4f90d95470e1f991a68dcf11d4373514980664522168d14505a13d768e18f5ca383081c1134f5d880e24e405e895923823d728e2c40f0fbd470e1388878a383159c4af8565099a258a8dfc47b1da546f62b48e08a377159c6ac51b989e244fa509c4f9142546de13b85b0a36b0a1c4a5518584ee46128d9c45723630f64707465d8da636dc3568dfe85db008c176865d00a9406e2b5901a9da311e42a48ed109d146be8b8855d220940ae2b5902aa06b18742764b37a06a2bfc1728b3698f707bc0a585a704da31ea8d6c0c11191127e103849e81cb0f4c19c80e507e946ae14c90f90a2546a62c084510a4216a28d3c0331f460c128d2c051038a1a028d1c0330359468601881aca33f142c11f479581421e528cec5810b59183630685ac956b09e41438ab4a3370d2437c5199834a3e3a7d0c0b51f41465e14982389d4f13647538246832f15ac1d182e70f263e1c6978e891aca38ec34f91090322065c1e683cf02b205440fa8d9697cf320c1a68be6a32b142c6c75193a0da2982226c44d2121149e00d81b7037a07b429351918672324a8c7c49322e11746011808f0ba204128c6c0f922c102e612d80b8a3170e7c29a4c4b9896126a8c4c50b0b550e562878394a30f0be41fa51858346091a8c1c54b1c1146061059074a2ff194c29b517d86ce0d8c1648344a2f7006400780dc913f23f4060889ea16f42dc71051798282448a365c47b0d950b3670882cd09cd181e3038222a2ef13cc29a517589e2438a8b9c1a5195d45c619c84ec9ce70d7c1b28813813e01a2404c1ef1ce51fee3fd881305060a1c40450af828e42ba71cc35b1c72003c7db4ce1812e338273fc5250a5a0e24276435d86ba39fa221c46708853abe0eb8eae861f0db418d830ea2df1214251516d858e3cda186c5a309c2158a000c001061945ae007803ea2d30c6c286419f8466067a8b3c2cf1e6d0dae73c81be85870dac161832c871b07bc79b838d002a022a756c53303fd199e09881db0bad079e75684a90cce362c0f350958016348a757c1c303fd0b561c382d49d5b12a4160837906212ca62398402953f12cc7564a9b96522b62514ca2914ae28ac7579094945728ac54f827914b5295e52b8adb04f22a6a514d06d14423abc50fca1f14520a1c5344a1f850609f450f4a2194560a0c13e8a209b270ffc1fc856290271fec40988248ff71fec40348f9a0da42523fec2c9060900166c98001000a0c323eac7d511f2030444d47fb8ff61ff2231cf81114501fe231807f0115459605b8110a2c70f2c34751618146431a50dc28314352a3e5238a8f04f22b12809c1572025457e006801b060925ce1e88972a2bb195c6e7515b841209e473d5159873e11ba31dc1f70c75455e17b90bc9bbf081c75b47058e0a3d6203fc08300fe013c0258dde9837071c0e28c1aa2ab0a5c66f4d898ace3622779c04f009a3bca309c61309d5404e1039012a2a715ac68951518ad639a2003c08100fe001c153514f81f2037a8a6c1a50d01452e027804d09d945261f98304a28f0f6421b51458036006410e514380320f7c889c435222610ba467c8d111aa3db44675141809a013c02c513f88ae180a870c27d21c2424a89ec861073e210289dc26b000d03be05480eea27334b472941a183b2068289bc13b01d9346622f8d18a26b1fdc0ca8866a26723fc06088a0a263081c0d2824ca25f122c274512d8916145c274512b84f2344a30fc1a50c3d0b5616a8427068944a6832801ca24f159c69640e5886a0394217471589e21c52702ce2d1c0910ee006843aa24b00bc0385123814205ca7bccf7900393d4619c8f50a1f3160c23085ac8d9f0acc0ed86ce9ad343e414b8eed057e05b42894d3b879611f41748499064e34ea657c2870412091a313c38f0c4d2b7e2458cae94d70ed41af45098a123662515cadf14d60a1c51549318a4a14a41c785ac8b3b07b40df44d78b3a1ae426b89310a8635a22cec7010da615042ce463b99e609e431d472d853216b2382c7050e5944863da8753032a1d82313c1ef0a5518063008626a23f005c06e511d9cf206da88dc14704b635fa88cc3871ddd0c0e20b8112859b0b3418151179cf232721e0c079010e0f02888c00b222144561048248a22705240884bd9808a010c5ec45fd8be617f2888c0190605443e00d8019043a0b2a886c04503ae070c6be465d8cba1752885c9130faa055c46740e38056038a0bcc0a102f13d163198f449237235448d81570fb944261bd837108d1441e6ce80eca20b0ce421a5103889610c2880c55d086210d416b8feca1ff0e1c19e50fd873a0b94365c5350d96126287dc3c506660d9287cc16121ef)))) (q (q (ReplayFast.packedGroup 6 0x226c266888f080e22644498a418ace0b9c7c4492b84de09cc480cecf11411ce60a481148cab353470545119fc6288a25ececf00c209cc25e84c7121912f6767814f04e62df4135826f04e63b3c5208a810ad612f4263873b0e72239c499892b0fb6102447f81970982248a25ec4c304ca09cc767826b1482195446187db11ce102447f83cb097a1a7c37e8901126e14447f58e92920310f413e85a11f9e11a225ec683020612f4491465582ae195415b82770c72130c4619093126d22ee45d90931201195632a86a31c6211ac21c8e93098624da5bec4c712312a0626388a09483131c46942c78b060b1c40483188a770e7c29d497f80ae36846d548d594362a0245bc323114b145c6cc45118a2214fa451d07f003a124c71e48978b7e222e34f864f02ae222c34248918a2e3bb48c2912e911743742354889828618323e0c27d1ab1118e23189008f3f02f474a47598022037238dc1a3225d053e206814e8e2f1714452460b9cb62f2a0fec09503fa18040ae45c5912e235414388a6829f0184139826f04ca102c202814f0b8a3dc44868b9f11fe078c46145c59c2a22820a9c7f70b2e2df20a7c14f080a102c030827304de09940a9889511462284449888b111e160c22785a90b5a07bc30585c51d7d182e3e088930b2609dc38d86db0dca1a0c32b8f2b056e0b8c0a680f5112211dc1db82a51d3222220a9c26f081609cc0a7840500c209940a985b99d9e23fa0a9c15305bb3b3c486415382a6385c461415383c6054c5cf41e39dfa3afa0a9c20708ca1e7c7c080c3018202fc2c1844f0b5a1c2438387c904ee164c36d86e50c5a1a0c32b82231e560adc15a82dd012a18f4124824701fe06042dc414f880a102c139826f04d62324469888d1c821f1a030c27304de099413580610f96078c202814f02a6235446988b7111a1f1c10391ad1869054e20681e2829f078c2068265080a42b407e846504d609cc3e5841704de25fc0a98c41029e381c060860b1201054e4bf81e300c209bc13284051ede09cc13587cb1481053e451888b0e321c5c6df827d1d221d6437285c906f6053c0a986570bc207746e74c418fba1f0430587c496fb38543fc4a41880a2df470a8e0313cd25fe139806104ca078c202840d04de42b413587cb126e25fc2c58a40973f44cc3ed4a41847a45940a3823892ff0384154906d0fb6309484a90ea83c70184135826504e61f2c0f1854d9d9e24da0f1ca4100c209ac1398e1511a6078c030827304de0f64218843912fe10242a6497f8ad622822a6c91912fe3b5a0f1c3d9086209ac132826f04e6018421c84171ede1bac2f688c311a62e7c13e8fef1b6e152c2a6824703c6246402185bf0d3e3b5c884815102b21ce447f80751c12366c8724b9f84fa1bac6db85ed0a9a4292520cecf04d6099413987cb01fa018413788a1126e15ac37585ed11a6357446148e984f2445244bc27d04f222d23e5c4571e7e160c3e5406184e60994135857d0816018422b8f3f0f9716b47248c4080c30994137827300c209ac3e5888b04d60994137827300c21f2c20388bb2056103c3e247cb880e1f2c44989090c9e103c44b47cb880e0f64207856b11d2081c2b586eb0daa34ac2f686a301823e043e887cb0f8e1f246ae8d83148123a647488c911ea23647fa87cc912f1f044518897111a09f43424065840e3fc2030c4cd04ca09bc1398061081e34642be83d9098e1e6c22c80651dee074c73c84951c0a158c005821c80cb42ec032823c9737333c65f853319a101862058407066215f41ec90bb04e609947079105067211648b281110ac6002c24281ad0eea350c0e8806109d60e541e2406584d609941398d1920fe31d403281d28d372e5c5cd869b173d182e3058d5c9c930f6422b913f14ae10bc1c484b91c41385e3cf8e07917603043e24deb9bd6295a63ace07047131060a3860c984b309463a80f5188138160e981bf00f600fa6f6d11107e937ae26f842e94af0f6422b8f3f0b0616b47d8814722c9287e50f8a569b0703f470b4d638a1644fa6aec27d21a10dae2ad856106d5202622f8e60814b02944044d298aea3e6268cc33522850ea61b883a886570dcc19542c386920b0a5ecc36d22d1284607c90c68c4f169c3134a0f86fa3922503c5831a3127fe0208bd8857315ac15c49f98636360a2cfcd5d0b3d27b62b2856b13e1278677b84091c6d274e0a38e5e939710ac69449b781ae033479c493d85d238123adc5650eb522762b286f11c2619cc2a487968eb70f2c36a85f90d26466c20f4759a126358c6df415f82be3b3c50844fd83ea13f429b415f9396057c44e84cd13fe159c4fc875b136e16fc3648759141e0e8c67a827312791d6626689ff0ace1b4c35689cb0986281c23d87590931267e3698e890d5a153c24c48818b7e0e8c34f8eab1fce11a23c9c4f91d551d6e136889c8eb30b9c20389e08a271e4c765415f8a263eac0af4483890638620afc15f08162202325c16708ed057e289815f141e192c1c8847719be1bd420289cb13c20e744e9875b23521d645038689219d1d6e13b814d0eb637b46f589b68eb30e2419889ed0eb23caa325d1d7133e16142d484f102be283c3258592a3af057c50786f509e2192c67c4809870620227eeccdf10121bd26f7c3890de9057e0af840513c1057e0af8513881628420afc15f13a6) (q (ReplayFast.packedGroup 6 0x29c207fc30d01fe040457784c715e22bac5768fb315d1040618691cb034e040457a8fff11ad04060d380ff0352040457f83271b1213cc16fc4c715f506a60d3830d01fe2bf42c88dd3098e2c820d3c30d01fe069c8e58af916322c0c19383cb16361bac68885ed0d6610e439788df1b562c5a0d3ca7b14ee29c4539810185d20c9c69d90070e8903fe07f8af3207e2baa07fc30d2396141c57a8a710f222bf457f878f15f22c04193899915f6160407f8aa90c7e0694135895881ff0c9c3758fc10c7e362434685ed05be0bac0d481a709e213dc1d080ff1cce108c2a98439236e092207fc0ff0202365a1d0c3a103f638ea4cccf6515fd235e7e08b068a0f472c18689990a0e385c1748fc116561b4c35688d69c2f2c6458183cb0dd634442f686b30872237c6d5ce17034a3336139895e8a0f29ec53b8a730796141a4ccc99905d2374c7e08b2093332c0c58c8b1d16362c5c1938f6492af10e472048d793323b4a186c30d14d622941868a6b0aba235c57691cb199a2a9c1358e8d12ad333657884e709e21b34574cf5112ad235e574830d0792472c46b8af515fe2be457d806112b23dac6e9900306923de246bcccd05d23d3c46b4ccd9d962ba618684d10a2e22942ae8d1d1f2529ae2ac9073084e333246bcdd316090c368e5830d064629ac2638dab15d22bc457383cb1ea2255c7bc8aa704da235a7bcc6cd200e343a7a8c27311ad36ae7d6833d05ae36ac7a88aff00c225648e584e909e21b347b5caa904da23627a8d1cb1ea22c0c5828fff1f113d467a78ecba3962c6c7a8895f1d963d5675b8aae9ea309cc46f4dab9f5a0cf400d84e31a9e018464e4a6b861a3474268848b0a2e3e4a186c30d09de01845358af112ae2bb46d58aa71d1b2bac8e586d30d5a394c0ca8269137d36ae8e58e8c94d713bc0308a6b09de472c6d58f4f15fe25647468aa915f61b4c3568e53032a09a44e04e8d8b7e1b24746887e9e9f0ba42fc4dab9b56257a798c40f105d3bf628e8fd89d97400c1cf8b0f1d7f16fc364905510fd36ae27584f11b563ade13688de9b572c6c8e586cd155d13be245851709dd0c361868dab0af6353c73c851f00c206da6d5c8a509a129ae5818af5160a3ffc6e9430d83d601840db8189030e0c320daca6b0ab206d2535c339090a13b412a9104836744140868e0f067229ac6a183b91b560e540d984ea9d6344140878e0f0672096c81a84eb0c2a0ee402ec05d06c506160c2825b2209061619c917109d6122c0c243e19c1e3d442ae83e0836b450424281b522dd0f8619c9171223610ca0dad17105f606d412983e09d472c048258b1c9d33223c0ca88de9d2318742b1465390fe07dc3294e6190fe408c3644e5b892243fa724c1a322e91e6e2c1879a9c83145c7214e318af642443064d619ac211ba70bc581233a16a413b84f1048e154426c4e0ba24e394a704c4170679381e223879a9c0b09e48548cf29c0713cc0af4dfd88f63a8a6fbcf070aba383a6e9c5671f1109762b1825d223936f658c8e7b12bd36ee27384ed03da44721b5c1eb06d52a165428a6f073e29f2542c39b07462a126d5c3b1077201fa6d0cdbd1ef5360e15290f89a9b46ac14c8d8e9a330a748c4400580963daa001c1c317d1000600280030001109e213838720e5135e27a84d698eb159c2b48b6298833ff47bc43e18ac60f841ef801c986b297c57182791545306e1b8853307592f2e6c0823a96fb0e2486b4a81809a3d3a462c14704b2459238bc079010e0f122e2c7170b8a2312495cd431fd6383a45fc02b2251227e0ca872a90eb35bc6db865d0aee412c5224873913e1f622f3c4310aba13a2224cc1b17a90716224843281d707146638c2d1806179c1388263045a156c2b0826904de386c64a8c47043e0724075887310ea21dc45f82790286333a45fc0f31b75179e6168c470152087c63e80f5038a300c00f80c50bce173c64a8ddb198d071613782711b5103ae0548091003e03142f185e70bd2173c02981c5196a445c65380eb199d22ee8e991d091270cac6e990e68f8f0ba45ae8ed28f8b0d8c798835e8e0f45ec7aa45c188f61e5a25ec3391b31065e249818a829f19ac378406184e609940a78ecf097a224c2e081971186081c030870711fd1c2628585a88e0f24642b586d50d461c1c49188e71a5602f42048e250fb641e447847078ad61bc433989291bee040e23d83d11bfa0fd2030c19704e63b3c030890d112615ac1e586f11aa21c1c491810311cd1c1e0cb82731d9e01844868707032e3b3c139870911e20184486814f123245bc4978fd511cd1c26449856b032e3b3c13980610dd61acc25e8929121a132c499870722de24bc279872f05563aaa383c2db0bf1078e74a88c2832f1f1c0f1814f04e6099413784070afa1704449826b081e05d4070856b032e1f342df88ba832f22fc0cb8eb7040e1f120cbc7070e12133c3ec84cd032e1f4a3e2c7c51c0e055c60b48bf8f92377c45c48bb82ae193c44588ba8f8f17040f18061029e09cc1378407112609ac479840f02ea03843e781570182305a0f1c061029e09cc13288931206101c45f88f503c6103c3e845c180c209ac13988cb04d609cc76785c10f8d226e1d191768f8f234c20388c88b833b3c139826b11a609ac1398893081e15ac2e08fe50f8d22667588ebe912709bc13984bd1256) (ReplayFast.packedGroup 6 0x33323d1c40901fd1db63b689ce8f23183485785ac8f1f101407f477f9d9e273a3b6c19512c51d16043852888bb281c6a641c584ce239a07fc0ff038a236207fc1c501fe117420787448eb711b48038eaa8e8b223c81587c881ff098c07f4703898e20c2353c49120011a46174882688bb071434888e68867084c14e86d6838b099c07f41a98896440c82d843281ff03fc0e281a8835f142c74e8339232218fc22e81af1aa639aa31fc50b0672464478381890aae15260f59188838b115c749879a835303fc0e281a90a9246cc22b8331227e295c86484af0a51152613685490f9603fa2a4c0ff038a06a41ec845723660cc489f8e31219214a425a8e208537082423e8249834a3a9a0d4c0ff08ae06a40e280ff04da0f646f58fd8848b35fc21941a9838a03fc12281a915fe2cdc124840f106640ac71f89cd017a386a124c4571ec244fc1ec857b0c1a051c21b9167080506a607f8457038a472c7ec84f1081616fc36481a915ce462c57b41a9a39606a40e2824508161bac2f686f11aa219cc2df86c90d3e3d8413b8249154e1dfc55682e90a76389c8ac8e8907da1b7c04a81330aa60f941ba910d048d092607f81a9038a09148e58f6104ee39a457486eb0bda3d8413b82e91d120f242a98fc7049109160e280ff2396115c5758b1b0b7e1b247ec84f10816462c58741c5835203fc8e58549038a0a6c122845704d618fa122cab308ae1bac2f686a7048a28da31fc96307b246cc2178b2b0646069431f42458b0a16a42d684f104ee141c61c90d1034603f48d78433048a2caa353c6eb0bda23a4345c0fd1e7d0aae27891b6853740fc2a44245864636220e2d1cb038a3b3458041c58a9207141228b2f166e3f2a122c0ff23961a445798ea3162a1b7c19190ec838b15248e58ecd01fe112c8e58ea31ba61bc459286731c821e8c59541a98352133c12241a9848a15ec5388a770eda03fc53e81a9055629bc0e28269134a09ac4a281951fa634bc53d82db1a861dd48e68eb2838b15ec22590c91ec23b9c14d872d076e3eb40e28f491afd0aae2058a7505d238b434f86c91c4e401c8c541a994fa091453880ff2396298c15581a913490aae81582aa835309bc4a291b90d9903fe0d484cf01fd15562ad855f041e126e8c48c9d21bd06a60d488df207e239a0d4c1a900c21524138903f139e227c4b141bf837e16740f585aa85bf122c25d42279d9e239a0d4ca7f207e29da07fc0ff035229c457c8269138209ac44f8958835306a420782df035203fc2aa86a70e06126c4e1895b1056081c0608195044e18c43568e530d15126e07f86a7079609b424d47039606271c6ef882e8d4f09a407f468b898e2c122aaca7714e625141e58269134a0aac0ca80c107d21a1c34586ad0c66312a24dc88f0f9203048de42df84d603fa155c40f101503fe0d480ff14e22bfc57c82ab1382081c46c827312b2065438182de8557472c1378959123e2aa207fc1a901fe472c2aa82ab0e8a1a9c5818b091556270c4ad81950d9a1b4c7e984f109362c1a353c6a71636258480e89cc8d4f0f2c353875b129a40744d6475b923e1b5434483cb12720fa48e246a7955e257c4e38f790d9a081c375832309e217b46a782771b7a1a9c61c474584e6236c8e582ab0796472c139888f0daa1a241f4840f0f910aae13782ab04e2236a155c2ab04e22392353c1a309d50aae1e582710bf221e446382db20060aac7bc455594ee29f453186d30d5a1a9c4d288b904e6251426381950aa91a9e137891f128906a60d486910c8709b447345559ca629e20d4c0ff03522bfc5548a7115f2472c36985c30aaa2bf47e082db00c225640d28cf5055618fa2aacaf923961b4c2aa89590d9a13c424d8643032a2702321c27111b1126e2db86ad19e2126c0d1847909d115565808e6d145e165432285bf0db609bc4e082071ad6224457d41a9835215243488b2b0aaa40322a4cecf163909168e58244835306a4186cecf161506a61e591cb0352091418685850b2a19143218691164a122c452851709d20c8c0d18d0f087216c413b8549048d1a468e58ecc8c871b4c3568e531f9215522c8c9cf032a152a2aac4f7139e065426e454b84e6258a2a4c2070a0f273c27bc27111cd13764b1842384e6239a186c3cb061a16fc2ca86db0c8a108c26e8cf91565137667981a31cda44b459244239466229428b83230743343c21c8e42861b0f2c23d830d041230fa186c6dd146d09167668a7e83532c0c0d48b17114a0c8c1e589571a1d06a636e8b1c820307ac0c48a6b222d03fe08084cf01fd069e6498e5b21bd040607f8101098a2bcc36e8aec820304045818af516163ffc7e54101820203fc8e581a70352091457e8b01064e1b543498fc915f63a4c21c841f0a96384a122c2451d2610e469d8e9308722cac3ad9053162109168e583cb05d20c34193847d1a761e8c17584390d4e1ab427885a90d1a1acc2b68cfd09ba09142aa430d9f122c82175c3270e8906a608080ff239606a458085950c8a3f2457d8e930a1218e456f8439064609dc0d18d0f0aa6091a0d4c0ff098a069c8e582e90de219cc76980e90a9224f459241a7820203fc8e58af9163a0f2c0d38b19064e399c68884391d262c5c2b8847f1b8a3d320d3cb1d0796142c36e8b171d26142431c8439064609dc20f86430d21040653b8a731e9e))) (q (q (ReplayFast.packedGroup 6 0x2d8a5b8cce719de24ca59dcecf11f22cea5afcb5f16e22eb25afce1512452a3e23d8abe943b2a3c837827d050628724b7c569178a25bc5af4ab58ad22ad45e8492d8e0e287c510912712592cee54c8a55174a082459d4b1985fe0ef46778ce719762c646b78b4112dd369e2768b2d09cd2d0617182e7168135be17282e7167135ae3a981a50ef52efe3858ba496772a6473d898a947728ec4ba46db99de20b22b2d16f213a36ea2a0c5650b7e1b6c44e858d1c2a15045b2489d913a2be470a8b3a923705d448d4807900e1f6a48dc5670fa62efa403cd6f104a246c731880693f342844fc4a3b96de39ec546492d88f612642e082e7125a28ec13c8ab69aa7149476788f9117633423fdcecf102220141048ecf0ff61f8c408886710d6159c73d4cfd899e1052106c20d0b1e149c67e4d4d8ace36ca6a4c3191dea391c04481889a77420c27342cda13a420c1664ce180323382688c51d0b5d340e2c1851d207933f62af8ccd0b1d33e63399018966b06dc59a4ce18676444a46cc8d911e131a609e8c6899a712445918d310a59333619b84ec98eb159c2b48b6098972d1c5d48bb10f8e2dca5acce3f16b130fe4ca8bb51546297c5b9870b17712e465c882e716b12c5637a838314c52bce77791c8907f0064182482d965e2bcc1cf8b14904f20cc413839f105920ee41f885f073a20ea585cb11057d10a65858428907f0e6c1d1883e983745bc84e8058966b39fc2744b2d83da06da591c4e909d6013c30e4b21806628c258fc03306092c665b782e316892c5e00c800f01bd2c4603d808502e51cde39b8e9a96173cf45854a8b85ee0ef20d0c17f239e06824b7ca8b034a25ba585cb2316612c260d28974960f0e6c5a34b0589e6369a024c049009e0d82581cf871fce3be257ecb5d01d12be6173899f8ad2267a214c42916591f1e23d87c695ef37e457ad07f1c791b6636c858c95e3006408840d389e21b32065d1571c4a386406580d31bf12bbe719822c95db0a1c7b64aeb82164402574c211041e128c17982fb00392b9e2258e4295bf068c6574ab5966a0e7c5aa4aad85ea163a40bcf75235a205a555ce251c32270e06b80cd1bf126667128e1901ae03348ab8df8923f35247d849158b063f82477c99901bd1f5e47187d7122a41e4477491788c2247a453ce1922ae270c71247c38f86229a468c8d102ae245a25cc809097129ae7608a6a91730a4445c4aa78132306a221c36f088523162ad88c495070ed41b348098b06202253dc0ff163d0dae2b28c7484af095c1b54a7987aa411a2a0c5412305199e04a866694e704cc67044438266110a2ddc56b0b750aae21c82aa8fa723343e9815712211f0e45681570f8529c61ce8cf48b13161c2af85890b1d23162b088c5220520e617382e510710fc62b182cb07e2430a49ac561045924b617382e51505220e460892d1162220c8b989348b130c5425d423d8416162411e4a6f8ac2411c107888f230e163a45ac1f71b9d15ce2b285bf0db636fc70985731169222644485ac8533363c22f829894d7112c8d48e430a4637a2531ccdf1baa1bd24fccccf199633244fc8bfa945711843014a21944228aa52bc4391b2109261048248918b112c46285ac9467337c2278ee7053128c683280de945f00746fc8ffc944b0a8c28a8eec94370ebc23b49c3890e122444743c380f602241e1417182e211da4d2c48520ed0ec61dc83b1011526666a4906491231614152889092bf13c4762495d87a2100a0c4c18909d5256e1e9856291bb00ac1fa48d58546022a447c0db111d231e1af91a106c50e4e1c981ce912f1e741c7823e911f033c00e4879842e08f23e4cdc11cae373a147c28f1f7d1e8e0fb90b48eff2e244b0476d891625ca2c8c3cb206e32c227bc76d11ce1db427b8a37163a273c2c88dd689ef13dc3b6ce1501fe39b451c454b9cd2152a28dc5190a36022a383c707144a1c1c55a8a628e0f235413c8a1b14711b963838fec8c7339e40de44238ace3a92080c50b0202462207fc6e5099e108c07f88e688bb142c6a9845c81ff09b407f44238eda03fc211826d0dca03fc135829704d218e48cf88e310f2238474c85711a05108e07f876d084609ac3bf826d10f22e24447477f84da22a23b6ceb701fd108e13480ff884603fc0e2442381fe2c743bf89cf14fe108c3b6478f8e5629fa07fc7a30efe03fc3c787df04e61f223c7c7e719ee20ba3bfc0ff0f4609c43e441a7834a408207fc78f034e3ea407f88c711ba160c44b40ff81fe09cc7d4877f0b2a16fc31986db19f2258c73789ce8eff39b458e40ff81fe3ea44ad82730b060f444af895d208a1dfa4afc94d208a26b24aec89712b9256e5578a31161e161444b41a784e2089a080c101034d24c649885aa92b33b3c59746e581fe101c37282268c1b115c3cd43c188ee0f04306495794fe2acc13c8a36928b158c7c683ef06bd24f62c085170b6105c603e808702e1247e22f808a8e53081c39448d991b2236e46d834b06922ff246dccd3069e300246ccc0319ba0d3466a48d783ae326245cc297000e0a62448c4530b591b9613686e48e8b065424f46518af63f6486487450c19127624e86508dcb1b9420380fe8edb1db4395482ba0fe08f2372c7a304e21e3c07f83d10dca09cc76789cf208a258a372cb1d16362abc587882f0b26055c37286571e36) (ReplayFast.packedGroup 6 0x9bc10682db145209c43fd8807087208b42ad855f1b76391c4ae41ed829e132c26781ec862720a4348882e83db09a4131826f041a07b427b831f04e2053c67e82a91b522a0c664831309ed0c7e50e8a1f05ce28a20f6c1ed0493053c265824904e20c7c1c5cb17163d0c7e1f98249829e133c18f827104922c5c0a784cb017a08341348263055213dc69b916108ee0e2c1ef8ccf19920c6c66543df9442287450f847b05ce2d7424c431f84920b4e67e814e8493036c106814f04924584840803e8493053c267826904c609c406d80cf04560aa4137824911f236a48b0803f00ee18746c989f8849315bc106c4c5029d07c6249848e829f07c4205831f04d2098c1068707029e09bc1698ecf165610a45928963146e29fc23f8248863f07c4205826904c60834383814f055209bc27b916f1d9e14942148ab312c62cbc5e986cc841b07c4205814f04d2098c154820d05a6354a184c2fd15590b4e137826306121214169822d0ac2156c107821111390b4e1848485029e07c41698e1123920e0c1c78d3708ed0b4e0198309090a0b4c0f8827105920c041ac8d3708ee03e41fe8b208613053c268420d829e09a413182a904de08341848ecf0a4a22ec47c8bd319d213442518fbd0abe121c0de822d197a2c2484282e3063e33ac85c8b4315722d1c8278a3c863f0c6c8c68cec841b053c134826304de07b406d80cf061208342688df909450c260a7916f09a1053e263814f098213da106cecf0102020c1ef414f8982131c169814f1d9e09c41b5892f12461e9447f41ed926a0fd20a7c4c105a609a413184c70bde09bc1388541045a156c1078573041a0c2401684f70b8a0dac26984a5055232b46d4852b06ce06dc0f68391029d0c266d482db06ce0e4427b85c506d60aa42e4814f891612ec184814f063d172627885c912460b9c47f45c98b924284443457384c613041698269098e09c417f84f705520c4c2e28cc88a831304169826303e2122c13782710a82149c58f840d105915061348263098e130427b82d3017a1b8c15482ff0a823322295c52b0d6a32e22a0c4c7098213dc05e854116810c4e2b98b4085a710140f8c2d31d2e0c4c116855f15d222a4189822d04060b4c74b8a6f115a14942ad856104c609bc31c82690422083c15482710fba25bc6d481f111620b6c016909d06c61bc42df83910cd61b2419088e311ca45dc47048b186ce0d9438b80a31b3d22b613182691d9e09bc26384c109ee0dac5df88f915f228ea454c313045a0b4c74b826f04e20834246cda9005a00ec246488395f223f2289c8f9143e144c50e47d79f5e0d92189c22b05a609bc13887d7062613342be840f234620b66d4916106cd1f763838a1f15f22872189c7d7062609a413182a904de1f747678525117630fc47c8bd31aea1bac2df870b19f61b2473a853715ca07dc4cb47dd84e21f5c18987dd22de02f416d8e3f0ade23fa3eec31309a11f5e18982d3114e1f0e20384d0891b43ec1b3431384d2131c18980f908290c4e115876d09190b4e134826f04e2098c18984cd098e0b4c20382a9077a24b43e185bf0d3e1bac2f68cfb081e149415488cf11061f5c5828cd08f87159c55a8c74891f1874669804d16450b4e1378313099a131c1348263055209c4203857d081e0b4c0ba8bd112361bac67d848f045a158420184390fba1f0c45447dd9abe30943ee47c38f8622b47b188b0891f09a41388313099a103c13182a9098e101c5e8857d04de0ef405e8da90056037c01f80b51b56100c21c848f21423d72247c91b091e20ec667448f9736123c4688ed6891f2e445ac431384d2098c154826f04e20c4c11685610ab6123c767863911f220b426084f712e62c6461f49739d9e23e41548409123622cc375892f126e33ec4698ff3126522768b7802d0ac9123e131826f062608b42af855b0ac236ec108820f113a123c20a84d1007a159244ec26304de0c4c116855f0ab615846dd8211041e0ef413482a904e2130427b8973091e0bfc5b884c104c609bc189822d0ac2083c108855f0ab636ec27b848f04e222745af497389ee23e450f889d091f0fd4016909c862709a413182a906263b3c47c848f105b3b3c1de852511762f4c67686eb105a33bc67d8ae317723e7c52f448f84d2098c76788f9077a0aa413784c109ee123417f8c3f168233bc673448d9d9e08ac137826312e6036c067848f1e721234698808107bd0c4e131826f178a3714268848522de00cc1808fcd059236ca169ce471a920b4c18991c89b8b2f142688c9787e645ba5e2cc97045602f41348263055209c4260876d09ee15045e24c97845602f413182690e0e325c2b788f8992f13043b686e2980f371454347bd88161342295ccb9192e071c60343df8a561ef2085c10b07be0cec21a47bd809a0aa43db87530ef61ef43dc88f91ca9371655c8a3d12d23c545a2470b953a263c5d78bb30e1629626decd0d175d2c265b78b0915192efe54c8bad14aa262c5df8b6287cb1b4c71f8e890d5a0f92666c4910a4f149c6664db3a392022459a4dab80f601f42964cd38a4a1874270808119a534ee2488d3a9adf38fc522496f8ace25ba65dc4e303792d9e2b38d0d1f122d9a5e8ca1f143a1c1c5208a208dc7287c47c8a1d05ce0fb434386890d5a1b8c6ff858c978b0bfc27b83bd16e32dc45a0cd6f1682)) (q (ReplayFast.packedGroup 6 0x1e921f5c50b1d3a0f061d8853e8457386c067c00704d208ac1f580cf1d9e132c1e043eb8a16126c35a43c186d624b415683c101fd08ae1348ecf000e132c067892301fe08ac15683c185ce233a115c3c1000d033e0038583006618341e883eb019e036c11585c91f6211cc1f983f087d700cc767822d0e7a29ba1e0c55504590ab61b58a8d148a2b0c584848e800f09bc8c082690f96001c11582691d9e0ab40198409000e02f41e0836b01a21b4c2e18933104e160c07f81ad0a9225d457c898a8783032406880bd081210341158ecf1d2e37e42518fb105b60f241e0856911fd0f063788d5107d623fa003c4d1006608b457785610ab6157c107821105e60bec2b28006855b13441e08585006609a445384e91c361f2c58b82ad07e2128a156c585055a2c821e0c3c109a115260198cf50722277a1e0c26900663b3c45383c089d3229c8b7848522820bcc17d8a31045a157c2c782fb094512264638549102511ce74e84930ce50f7e46987db10ea0f7c46843c18b06105466f844f08e609dc23b888512660e4480b88d2806709c40194309a19214a2019c26300650b8677d814e806700cc0b8d181029d01de03b803e81d72d0475140df8ace0b8205aca9b175900ce137918104d23b3c01984cf0202132c0b8403381be103c20384cd016a160c019802b11dd00ce06f80b50066133420380ff01d6248459b893081d70ef447580ea81bf13448c083091d9e00cc05a80df0e7a105406880c91bf202f42c18ecf04d224d4251430984d21f2c116855f01be128c16d8ecf11fe17e448640df9d9e02d439e803301be082c71e84790612248c07f85671a5a16fc3cb86c9168e2cfc5a1889b16890c262438489111e386a06fc033077a183476780b504d2037c0b8c5c11245037e767873d07a2037c06780db1bf220a489285831a7a236206fc22d06120fd205ac171078202d420784d0816b05c42c18d0309d22c5c18c90cd162e09a41e080ff0b060cf43e188cd0056037c01f80b500f6447427584f112111f0e1e080ff00660ef413485830056037c01f80b500f6447427584f10f8605d447687d31242246c1ce8bc089d309a43e58171078223dc2c18269006605c41e080ff045a15842af8dbb110e13a427887c7121223323e3c91b0f87247c44143c18b0609a4242916f0ffa1fea0b8c7c3090a45bc8a08828806709a4227803314c62c54206817080673b3c20583c1006610141b5820b0dea13c4134822d017a312c41d87c6878309a4227858311120f0247bc5670ad223da49ac2db1a4e35bc71f820316de2dac5618a8d16122dcc23f84f304f23a9a409c50b10264622498caf916cd24b656c8ba5153229548ad898a91d70e8c1ce88ea92132be4560890915f22a3a48fc56715f21b3475589671b0a25b248dc5bf0d92248429a86cd0746261a484caf921fa2ada472c3d11bd9238e1ee891e90eb356443a8c348b83170407f447388e62222470c2791295001e00e8081000e24c2467cdd31b7917062b385950da619143568c070f2e170423e8bae918f34246c085aa915b3b5c59f48a9854e24c244ec1430b59209e5668e8b15850f7e1ef88268f8f25a44c789750f8e262a413ce6911090f7e43a83df104d221e88b8f950b5521d62ca8d590cae3c6c4a58279128120ee36688d2892313a427584910679209e40882791009204e5f585a88dc720ec41343f19e0600bc409806906be01f47ce42ad8aba161420a84b9162a2ca46f840339c3645bc0198263055a03540648fcd0dc6306a156c20b1c3645bc24283f10b0a00cc265914104e2432c1568af300fa00fa414c3091ef9201e2248c188ffb00cc24291411f9a34fc7d085648ff7160c11685610f9636ec6818eee8fbb0cf488c8d108f4b09c42c5820b144a281c6c1860d1f160ec46d483628e0f162c1058269144a281c6c187cb1f16231c1d880090e0d1c2e1ca84e8855b386c06780db0c3a082c138826304d20f4c670888f031606c415686d68e0f005418290bc8a4f1874293801c8dc7327411c42ad9c1a0ab4218456f8ade452a19dc01d067640d235ad1610a7d126e0a7850b1b1e09a451582a703d6437c2498263093603e4116449b8ab6157c24d4691a1ea36d211dc585054608ea339c61d003a365427384ed0a3e06da335c15710f917261788d951ce5171623d84ac8ae70e3c8e4456f8aba42ea080c50b0b06358c08045418a16040608085a88a57142c37a45138a2e1bd2247c61119e510a646983df82ae24621c5c1571ac10cc62b486cc85a70cc419c91c884932424327420d9d0a1b1a0f6c3f30715053e0f6840f0492053c137826304d2132c27b836b08520b4c7678bbf0de219cc1068d750e160b9c07442d384c609bc1ef82d303da08b42af820f0422149c8a5803d003910a628984f685a709a4124814f04c609bc26584f70a26083416983df045a0924131826f029e083418f827104d2132c27b851306d615842ad8403087215bc4918875126d0f7e07c81ec863f391c6a4801b1a750b4e1b58ecf16762be46ba4249881207b6124814f09960c7c0f6826f04e20b4c1da8da905f300b43fe836285a70b4c124c1ed04920c7c17c8a791e5e01dc2c7822c863f07b40a784cb05fe101412481ed029e132c1348263041a133c16d8a2904e20aa40ba8c25029e133c12481ed09960bfc49a826904c6) (ReplayFast.packedGroup 6 0x2bfc060848904d62582284c175182d08d62bb823520ce357a270c26b156112f6060888b03e318b434181f087d339c459242df850e3a9a0f8c2250aa60fa20ddc1a51daa32c20dac5670ad6271a03bc00900ed06c62c68dbf036106ce5998ab304fa29fa0d8c571164d06168da894081cb076478b4067961e055c557406384ce06ea00bc7690672018c52f850914b2019c0c280611282005c0da8a5508f620ec0d880df148a0b6c1e981b2802f01840318a5f00ce0ce40728a4503622954372805909c2005c1ec870a836301844a0806314be0ce42848a5908f620ec06f82e7146d039603380611282018c52f83390a12296407282db05ee295423d883b01bd019e0318a5f04ce019c139863e80cf09c44d18061128238bc52782671446081c19c806314be142452c84cb14aa11ec53085751076408c76f80df0d3e0f2416d892a80c7018c4598267097a09b4516406385be018c16d8a550ace0ce44528f8914b1018e8d98531116638bc19c806704ce1dd402f80631a861da41ec906b03e2122c0d842dfa3660b7c51688b304ce12f216fd1b3067201642428531116609a413383d9220a0b7c2c381090ac639e410e45558aa21554768482b8ad613d426b85bf0dd61bf42f685a10836357225ec2b123262984511882d097a10e41ec8d911c1e0c8c26b8a5c897b12f400389a3040e41a42d081a30dfa18f46ae80fd235e20aa416ca23000e268c2b58a61147a20b421c84471db2293a416c007134615ac37585ed1f723572415ca5d00c222cc416856b1282099c51186d3034a1cac35c883b10551b468ae86d0907b0f4417a82fd1b4120ee0ca882c9073065462242a38b7e1b543648677054512f627884f509f2297425e8a58905f15ac7b3461f832a187a416c007134520ae52a84cb0982297c7c78a5890531f8c0d28810904f01ec03c82a68ffb028c04d836084b3096410e47fb899a03fa3ebc143028a3d823e5cd951f6d1f1e005883e8f8b418c6f047c39862308a3dbc02b22f620aa296c3830a591e9689a87e28f2f21cc23184f90fa91e5601f8f2f11b917062b385c08ce735ac3db460b8ad6422a28cc51921c5128689e886e86130c247ec4359894241da16cc58b10f1085e1038ea6842b1614250860a8177085c05d418b890a19cc8b7401d84c209b48aa858b090a269416c801d239208547de819703161b5c1ac879504751cf65db90850e0e2eca385c33922251c1e23f8e9e89c334242708cbb21190076666801d05f645ba372c4851e0d1b6e2b4856b13811ad62348e4f1f0909be250826e8ce73f3459a465185e60bec83f460b85fa0fbc17a907a8a3715a42b589dc87cb159c1f244498fae0ef21d7cbd5089207246104337828a42da199d17b14f10c5e04583951aae0622178c51b062d0b6603e8333075e1f120cbc2151cf2065a169c48b062a0cdc16c41f185a6441408481f085b30bc416c45d188f647022e4c6db173a2c1c59745c19a1a34bc7c4815f032a263216fce0f06720b7a2ddc3a3238d12260ca848887ef465c14b889721f20fdc045458f86660622244c5670911162610a90748ae713c46cc45599efe057a0f6c8910b0a07b2152c2a50761083e2ac855d041d139e016830485bf15cc27341718a2e05c41fd82de89131bc46198d4c87af122401f413987ae3a4209ac13518d230da09ac13502723122244c0a31ad906c650784ed1b4e139c0d883830a3614b2107c48921bd06be23d85ba830b3a7428581af1e0e15742ab81852311058e0b1820e88a3018413a414f912216140a785a91dda114446a45658b0a34622aac1a320e1152604281eb0e1513a623d81951a99126e41e884505c620ba189c8390625123e01f8f2f005638aa246c95b12890f861c386e4830b3ac40c283e088e704b42e843f782da0afa1f8caf11f6d0fae35d84d887bf305478042e1a28a3652156ca251b06022a151cee1201613c486c422da28245bc24282fd04590a6e2c58e06852302246b8426f8aba270c1fa423d85fa0bd457b423b87ee11da116c2f515e908ae1489194841f05bc1ca416182c205b410741fd83b60acc0fe4211864613c4708420fa282053a105c2a511a907b623883b7054616b20dfc859064e21020b8d12d222e24f20a7c51f0a3a022a06ac1a501a339ec38a8e9e819339e40df403d8a16324c27385570911001e131800680672d6c1748b3e800f001c2638007047a09c41378ecf04d200cc01e80c901aa05c410540c9819203440a780070916145c7798f930b1241242008e42807b09a4767803304de05c40f6803d0417248c1568af909ed00f60a780070a2e3bcc116803d0b1107b62048033800e131413780331d9e09a40b882711246159c1ef4033829e09a466f860b028609dc00386f50a2e13c420290531d9e09c413784c11be20dac1c88033110a3a1c49941718982001a019c95515b228b4536829b15c1001e1388263000e00cc2be82e0806709bc003840f02e213340f6882d006505c670d800704de15f4267840b006609a43e581710ca2117c2308da9115245f403d83c482e3001c13784cf081600cc74b822d0422083c2468526800f098c00340db876e0d8a067c3d91f61004e2798e9e800f09c40b8826f0066001c067820b047608ac6c183eb00261c1c2658006802700cc105823b1b060fac2c28e3d01b6172445384950026))))) (q (q (q (ReplayFast.packedGroup 6 0x7740d6423b80ea028463880f5027b307c00380b3053501d609e82571946026c5f6807500463282082c66317b1008e0518ca7069e326c0bd802319560ea433d85cd0475008e01c80a3194e0db41a78105193e05ec04680231e821194166c3a71a3e2f62082c0a118e2326c02086670b9608ea011c0a3194e0d3c160836d007205ec20b802318aa10ac4498ca48047008c0518ca7069e02846388c9b02f6023435f847305da076c05380ab07c6327c60f8c7b0056453a03ac0a118e2326c04d8bed0082028c653825719460db401c813d011a01f4016833f068e0d2c65282c922320b34180841718aa0fcc0968c1f21ca04146cd8cab00ea0eb446b433f9936026c5f680a3194e095c651817b190e015c2ea867f075206b60d68caa84af0fec09ec13d0146329c6548467058504f665482571946026c5f6813d05870284638413d827a010401c80a3194e0dbc0bd808d00fa04cc1618a730bb219e46d883a7068e0d2c1a78ca519420cfc64d42c3827a028c653836f02f6326c0eb8c99058619f433d86630b9a110c8738ca48887028c653823b075b0d1c1a78b7d05923282161c17b0146329c04683a7075a0d1c1a585310586329209eccab027a326a165c4171ddd04f602080390146329c1b7817b011a077455386790bae04f461e42c396fa3d0c2598d9484af0eac6548257058632940518ca706de110c2ea867f0596326a221cca904ae0b0c65282cf193607740eb8cab19322df41a3823a8587028c653836f058619ec2e68c9b0146329c04d8bed069608ea161c17b0146329c04683a70692328464d81dd0585095e12b83ab81362fb2165c17b0146329c04683a7068e34740bd80a3194e02341d68aa70a6232ac25a84df019e36aa12bc0a3194e32a41b7817b011a010461e8035027a095a161d16d1955095e2eb85e10cf2105c1d3834706963474652417b84ae028c653807d059645b425a8ca107f6391c61e8ca90136028465288db17de00d464d8bed18e208ec2e5865902f629cc161844303ae134c2cb8dd919310b2e65583ab195212346508c3d006a04f40518ca706e2023404d80a119362fb463881dd008236b4165448d875632a40518ca706e2023404d80a119362fb46388533069e08ec2338dc887570fec12bc0a3194e0234651809b014200e41b6831b19362fb46388ca100820b2c2e681ad1956077436b85d8835b326c01c80a3194e0db40508c7101362fb402082cb0b96199c64f85d50cfe19646dc808d091a06b46548257194a0b14195832d082e134c7a0862708ca14c4692425799360284638809b17da01043338c9f0592095c64c84af190d06b664d809b17da028c65380a118e20b2c2e58db9091a175433f836d011a119c09983ab0a6206b212bc4e304ae0b5454f8ef0895f00846dc80410146329c03e81d703561afc53984d318aa32a42158344891b028c653807d068e0d2c652833f85922df419f8c9909a606ac64342cb805a08ec1a3834b194a0b24165830107e6307a11dc057190d06b60518ca706da00e411d81ad19490b2e78e8c86835b00b404d8bed008202846388c9b190e06b42e58dda835b0b24051808d0cce175c64f81d719322df42718f4304ae12cc25784c1091a06b211dc02d01362fb402080a118e2326c0518ca706da00e4046807d00f60d2c1628c870042015c0e485cb0d8a196433381d7065a327c64c84d31eb614a412b85a309822a7c165823a8e1745b465146d7825e30f2316c57b1fb22fac2d541cb83961ccc30d416582ca00fa128c45108ae094230ec8d10fb1122e13e882a802711fc009446d9d9e2b8452e827915410ebe494833b8676099c54e433b867624a21bcc2770b5a16ac21c84f108da0acc29c433b84e6001c505833b1742415c395433b89960cec5d98379131e001c505856b075e2b7475f8bb086f3263c1bc84cb17610de61d78b97000e282c2b58add0b7e1b247858b2486770de410f833b0916370219dc3af15ba09f419d8c390bda393219dc33b0386263c139892886770ebc56e827d22a5043e087833a8a370b6c211448b9e8a282a1fbc5690b290fbe2b586f0875f09b44944379800e282a19ececf173d0bc62bc857514c10b3621590fe820b007c055804300720de40ee80750bb2366c2e6810500aa105c1a3833c853703e41f990b0852f159c28d4295936a1fcc0ab89f684770fbc182418b875e201a01dc00d223d0076135801d090a450413084cb232e0fdc2c484c1166900762668011045a1052008c01104720a4c14b8261080a0a6c01d84c104d600740c5403b84d600442c58239052a0a4c01d808b0476122c178423b85361ef201dc007081a09b4008840501c2162c2058239052a09840b780a308ee08ec2238197022a02ec166803b0a4d0b3607082ff0c590a6e13584cb000e10341368011080a03841308239052a131414d81150176162c2058293062e0eec0b7823b032e001c01d80e10c3a149c166862d9d9e03ac5cf8c2680231034003826b22820024008840b04da101475e80dd183a1636767912089c313844ac45879ab632c2270c4e1099a161c58d44e188162c4c20788331562055c2668b1b2376133458d87fb1662163451a8283156209a44e6877f0ff62cc42c68a35050613822c6c2770b1a29f410986d68b1b133458d87fb166209f4558858784d227342078833080e) (q (ReplayFast.packedGroup 6 0x13345aa405ba036065402bc96d04e623d2025c0f907e6001c8d384cd082900a60d2820905bd008e14c8602803f15c41784001800201a463880fb1dee031c5f64001800201a4638817308ea03ec629807518c100060148173183e00046528ca300d231c402585eb0cde17341958417004632a420d8c55003e01a46388141212a044a011cca3000232941628373187a00a40368311009617ac337832d08fe134c19584170be219242e685f3094a01a46388023028a016c5408c9900ae01ac0398c9f01163154130873881170ac42788001194a2f0c20e82890af208c46d74073871e169c297405780d231c40a28023150232640b98c1f015201cc62a86f300ae327c0b58f4080e701a46388173183e007e08c8bed1936007c048805480af01a4638814500462a0464c8173183e02a402b86fb0de6090464f81ef0c1d016e6518001194a0b141b98c3d005201b4188804b0bd619bc196847f065617c43248173183e02a401c8047178632ac26a8501094e13fc64380250b66060c02d85dd18a901ae0348c71028a008c0bb405b80720004652804702e6307c05482c5004a16cc0be806918e205141b9866f065a134c1958417004601ac64f813b00e605dc0b98c1f004a17942e6806918e2015c08c80c517da063402d407385620a2c12090b3022a002c0b2406b84b6426a025c001194a328c61e8029058a0dcc0b98c1f015200e40348c71008e015c0778f1f024644dc1178ca918aa327c643802500960cb433885b50302326415e8e588097008c02586150002134c035406d82e6307c0548001194a0b141b9805700461984332866f1a660cb40778f1f024644dc269822f1952315464f804b0c2a01ae26a80b9055e096c2d280c880530004652806b194e01b4650834d17da01a463880290d2901b60348c5318e101ae0008ca500d231c41a48c53194101a661e806b00d2329c23380970266015c66281731e42307a035c06b000232940b98c1f00d20dd40238057187a02a47928c9a80d7326c0358001194a008c0ed81d703ba327c64c8cab014a0e0c23283c480d714f40bd406999520004652804702e6307c02b83fb194600e41b9806b00d2329c063831b17da1b5c6508c9b190e30f4054806d193e01cc65581dd1e4901b604b8001194a011c0ae83a30402199c31040699952000465283fb19460b141b98039008e05cc60f8023070211c41df83c5068e14c436b853d193632ac04a81dd0bb2177c33785cd0b7a0cb478c84d309aa2fb401481d1040201a41338d81193d01ae65483fb194600046528173183e439c14d8c3c800300045f6810518e2031c036806a800304146388001195204cc12b835b194e022c000c0010359022e0828c71012e015c09e8ca880030414638825706b6329c1a38173183e03b465080571786000462a8043015604b409782c30476013c01181d50116052c64f81db19350b362718d08825f0c6c1b682c10072025c01385d70bb6365c2f1865b0cc60314177830f032244e2000c2c30476095c1ad8ca701da328418d836d020a31c404b804f00ae008c0a4808b03aa30f409780008587095c1ad8ca701da328418d836d020a31c404b83471952119c166423b84ae0d6c653810518e2025c02b83870475095e0358ca7020a31c40768ca102e6307c12b83fb194630f41b6831b0a1a0a6e69a8f2084af0414638806b194e025c02b823b995204cc09ec46702b604f42fd41fd882e0d12082c0fb020904f60768ca10cbe17a45ec8ca307f607f46544105827a03b40b980c701f60df423a80751bc1031e0638ca702e6307c6298c71187a08ec049801f04ad031e6538ca1020a031c6514105985604142e7425786963c846d18054818f024c0b98c1f003e015c1fd8ca9187a07f405485eb0b9a17946158055018e32841a383e3005a120211dc0ed194907f60b98c1f00ae07f2076c2c902e6307c011802d13c2314c797840906022fb463883471e3230f42e78d9d1e4101b611d85cf1b3a05cc60f8f21187901ae1be802320fa0efc65480ed17da00a4036827300d508ee0b98c1f068e0d6c78c8bec81db1194076847518e103b60b98c1f00ae04cc047815b0bfe36740768c3c814b008c0268615195205cc60f8057014a0e0c63889d3012a04cc62a841b02b617f487241fda1d230f20aec05700461b3c15981fd17da05740e0835d047617ea0bdccab03ba326a0b9c023142104f677b8bec80af015c653813d18e203cc0118d17231a11d40b98e6508ea133c13687c482e711d40b9871700eb133c732405780ae03cc77b405780ae328407980231e5d015e5f6809301e6008c1a780750636328c01f8c87001e326c0e480571e6e174c65585bd03ba3ab203acbed00ea003c643834f1936015c2e785d50cc619fc1d48cab1e6e2f64651407581e601d209ec0f3004630f407a90c7183d01d601f80238756008c65480a118e2028c653846706de05ec0468075074e19ec2e680550042321a03ac0a3194e0d3c65080750146329c03e834706963bbc6524075882e0b0c04d8bed0146329c0118ca906de01d40bd808d08ce04cc61e82571942110434c8d9d1e4204f212bc34f208230aa11dcca5008e199a011c023035b0fec6514023835a328404d802317d906b60518ca7035a0dc41b6870b195506b61fd8c3d0476328c0bd808d0142326c638812f0002) (ReplayFast.packedGroup 6 0x2e6023857b04e60b5446384e31fb2353c05c911685ab0484020804517e5011e16a8121008e010c63242d58082011c60042d38f121eec13e8772858b15a430842c38086011c02287890f761dcc3d386551c510ade5f88c1109523032149cf911f4e045a0dbc56919fd065e6f386191e35062e1308007031609b438f418b84da058c38c4183800e1d7c0b182670ef1058e02180451bc50456044858e80df14d481d8468805b0e44741401184521cac40880c11519003613082b7005a004403784cf04d60032037d13b1d0614fc0b182bf08ee35dc30a400d856e00b42658011098a03cc13683910a7a0ecc1da83bb1d9e0ebc373803f001a3b3c863806f09ee0afc64e84eb09220c8c247833d03160452016c0f304da0b140c180770059060e1498b0a805b0b1415b84c501e609b4267826b063e060c2c5801d082a0f440cb82c3062e00b48c382d90a4d00b647280f304d60f441fa807b036e00b47a9903485870b0c2c587b68307060c87b42c581e60adc2678415058a0f443ca42c5814602847418d77057d0b0e0048758856f133c0798ef704d60b0c15f826d1b020ada161c0f31dee09ac050803f001a06f4267826d056f3b3c4978885229a230a12bc26d01073b3c478408180da32c4118404f84ae054a026c04d009e0204041861282cb05944e7412f800e04ba157cfa91a590ab616d8dd2854b2e7c60b429b88521f6a14cc01906b24522145ccc319960acc63c423b84ce2e7c7f140238476160c39680230a3e245a0a2c14522450a2603d8dd084c70f7c737425b85ce16ea12cc00702f5095e658810c84ab114c44e90c084a71f5c0bc42518f7e19ac43b4245818225c211dc07d0106147401142318462203c0e88407036a2be44064231899a0742113d0c51c210806267830883db281c15641d19d9e20420dfc15d1ed906d60da81bf09c106d60da84cd03a209ac3ef8261101609a4036820700ce475438141db899a019a0e8c81503a21fec41b800700da15ac263904f1061074640a80610fbe07dc003806d0ff6076c40587ff042620dc2bf8165032a07420edc8370fbe20543e4819502c9075621e8fee83a31a4438141bf899e06d6767883482d716fc37e864f0de218dc14188fb056e07ec0b541b384d201b20d8cfdf107106b644c8c1283533a7422e40b7816e09620d3c3d105a5060e0a18336830302042a4417d806218fa0bdcecf142905de3ee834282df09f42aa416580ce05bc0b24173956607dc4b1416f82de133426082610ad6132c13284e11d9e2ccc559896307d21b320b7c4cd02e6239c26584e102de05cc5958a7f0ad61b4c35c82730982258c8cc833a82e715ac0b9416f8ad605bc0b9c4c10dda06c20b7c22709960074270856b156606cc2a5416580ce28e42668f71146d019e7aa8165000e019c13388de80cf29dc53d827d138e06d41588d591ee2019c7988b1c82d708147cf8f591bae35041bd81330d8505960b2840b1639059670a8a7a82bb11ec27c86fd0dfe1c0435486a50b8603a4789831b0a69054e4e28ecf13f6101c02b8af9099a27d209eccf11c9221fa09dc56b0da904be8a286a68247069c38a90a2823f11d43e2411d909617e442c410d821a3b3c54b410d899a2a4c00389a9021a2a5c08e8cf7129209cc228411d821a2a5c0038a93135233dc1358948821b131c54a8a751526101c520805681f32ee413e8ae280f303e4086800700f21604128410d81f22b9c291844b1c823b04535810d0ac210bc22683b7070a3c42086c10d01f21604760826714d601e42258d8d023a07b41ad8790823b363407c8a6b089639042c087ca821b001c07c8ae7081a043446280e107a62a7a08cc94111c2255208ac9690ede262a087c99109e62652086c3d9023e440a082c7e3127e03044ba40f988961e6a064c817111901e6760810500f205bc7ee407984da42fc08282610896032403c8ee70c1a390407c81a88193041413580c8820b112c1308087020a42fc1be826d04890416043844b04c205ac6f7824481db380c50a408b81da2502036c1050fe2022c03641059d9e13343fb406d821a101c03640738d3a14d2036c7e7021e1fc476787f70ff21fac08287e905d201b43fa839d238e01ca087c4cd021b054c3fc4105820a1fac08687f10fce043c20587ee821f01b43fa87f91f0e3be427884f5087210f40af8df70fd9043626681058fd61fe47e287f681173b3c3fb87e7011615ec20587ef1606101c3f540f987e235fa077c1bf10d5032645c8cde818f057c27f8a18818b121c251405d9296265c13e89548063132c0628031067215bc8d7918f09d6043c086850f072a0ec402e40319d9e1314063826501920d8c1af803101de420477540ef818e43b2076c83b14a90326063853d227e0ed41c884cf04c63ea42628a570dd633ec37c869a818f1314131809d08560c8c1338ecf0872133c1d78f3f125e171c49b40c5818a0ce419a80c705aa094c26280c90ac639e424a40c9818a0ce41fe80c784c60272062c2551b9502ae204833281533dbc74f4017802e2922052cf3b019d024601780b1023a0372045c4cf0fe901d6512853f054a3bb2036c4cf00d901ce26387f280db3b3c3fb405b8ae21b64256405780b6015a035c20723a901a60a1912280b701ac00389db00b601a2035cb5b000e276c67b8b551c2615c42608b5680d3))) (q (ReplayFast.packedGroup 6 0x51e0a381491ec105f62cb84cf00d5058e035814b899a2dfa035c06b080e052c5a7406b80d6101c0a5840b00ae058c207884282c74054090414b95f20482074c4c713d501ae20380e902c60484003806b157626c44a882e7032a3c0435786b10d1218cc00389b11576088c2a983e680d7001c0a589d912d6131c1308b4d00d62a220a5c121021615ec0038b03081e05f40a58121030638d20bec121021615ec581817c83070484085857b16060654205897882c72b2c136890a81d303a41358aca81d3101c0b1826b02422aec17384c7159203a43578689081e1c9440c417d8816213a0b1c121021615ec00389d91606052e205815281ab081c06a41418c0e33c2090c10b0ff60c32085c10b1619046e1d18f2282173b3c5c6810b099a2e0a085c11b000e042c4f9411b8236216c20384cd1706001c4f98b5305ce1c9426386871bfa2e1208ec0c103e1046e7678b8c8217042c08d8b8c8217042c2088b528237243c67b82731309042e085800713e5042e58682e71a5e06544c28273121d041e34091a5038e322a077c2cf05ae12ea067c15700ad02e61bf80a322d502065d680791725018e2b5805f873e45bc16d86df04223aaa022c7db00230044136882280230184008886f008a21ac26587e3000e01b47e9886680230114435800700da004403087e30f4a07dc0e5811a8023001c036856b00c600443788d4b00be0204132806280bf09cc05e8e25173d0046022886b0022001c036856b01de017a031c7e3008a21ac003806d0ad6130410683ae80bf1bac359872f008d0116031800700da15ac420805f10de16fc364804503a209943f18a710369017e26283af00c6132c420886702d220d2022c00700da011402f872a808b12140318841000e01b42b5916f05b606d4151804480c701840838231000e01b40318011014a45bc16d811c814b121470c405f80c21e92022c4cb10dd004602f887102420744008803110de01e46fa806101721f8a008c05f10e204840e8801110ce001c0368711008a02940a080cf0406156c69580bd107a38aa052c04502420744052810b02832bac3ed40a5800e01b409081d1042608ec402404580be21c403c812103a2001c15880a51bea0112085c05f019e21c2052c05f10e204840e8801110ce121400387111dd20294853810b22f50486008886700be21c4003806d02421e7c0a04121800e01b40908e94828301e4430800700da38ac16d82f7036a2104876839b06463d2c1a8412184820044433805f10e2001c0368b9f024209cc0a0886b10521a2c6f1414184e61f8c003806d0ad61b940be84f10d9a21ba090c05f10e201e40088867000e01b413987e31cfa1b24265886f094233d2008c00700da00441e9904500c21f8a008c497000e01b42b585950c661f6c133801104e61e9202fc05f02370744083c2670fb502e6003806d056215ac14d902480bf001c036806100be21bc26580638f4a1caa02fc7e3000e01b40fb8dcf0f9219343d28cfb20be011e26083ae808b03840ba829b0549010e00d83e7079e0f346cb401b9d9e006c0c5872100c21c4c02184cf0e6a01140db8726808b101c021c73b0037060c0c5840b0035010606080568037099c023804104e6010c003804500361d0c3a0806321c101163b581630ead006e020805f00363ccc21c8043099e02e43b981f718bd0106139805f0f1a1d543be8041008a133c3dd8de70c2e17b41388ddd0ec502e602280431b9a15d417440638e9e1d1c0ab840f0e19006e00d82d5003609cc0318293085a15f431c406380360484139805f059a018c05c84cf00363e940208c0b1822303c169853317f102e603184e504e60b3400d804106fa0bbc05c84c30e62391c15b40b984e61c5c1de80b90789018e139801b00c6133c38b8f3509ca0b340838f071cba3e0a083cf3509ca0f0c2be825c80c7133c0cb8063003609cc02f814b1f4a010416f8467020e3cd40a0853302362f8a0a0c04105a615f42078be51ee64472083c041020e0504161853317c50b7e0208bf718121664169878d03ee1d520cbc1210035018e00d812104e60b3403140b980f63c1c43640638082301200dc27301720b3413980b9032e018c0de8089003639da0cbc05f008601040cb8bdf177a31b417682ef18d6133c631853305bd065e0cb82ef008601045ed42ef86fa0d6c04f83be832f065c0218c6685db017c176419781721394139805f032e052c26487ab0ace0bb20cbc197099e0b7e6f982c2832f119c1cf82df032e1e343c0843d1e0e1e1216fc74b0eaa3c1c21e874c832f010402281968297010c020804505e102e6021804513fe316c0a582df05de02e462c42f18f0e1ecc086874f0f5e38a46f28de6817301140218bbb00be02e417642ef86b60df42f38490817327fc021804501710bb602180450f0e1ecc725810c85bf01140218c5d00be0b7c3d987ad09fe0ba6263873085bf010c02289ff04e638e405c8c588297010c0228c5b09e227fc02f8273008601140928c4d0296119c62c853d141d052e0218041008a1e1c3d9810d0e9e3d7c71485750c821cc42db84c31bce1eba05cc467024a313202fc2730af6011c05c805f1fb2052c27188c680bf02e4139804700be052e022804318ad017e7d6857b0086010446384e509c6353c0a591171cbe109c02f8bd717c210047cd8f5717b9) (q (ReplayFast.packedGroup 6 0x5520aec1731d9e057408581db121a232c0f1826510f63efc48384f91cc205520f1c277000e22542b581731196076c1328e6910f5076e00389ef04ca26040ed901d16fd076e7678ba682bb3b3c0ae890c82e7076c767817283b7103c3e7840703c6076c02384cd04c20794482411d823a1a7a0f2caf91d2a2a220f1c0071129076e06088f282e709ac130817317162a440ed84cb1701076e4c18007113e27c20b9c983000e27c44f681730dd6076c3598b81003a2e1c26083af2332098454841db8de2352c0ca91391b820ebc1478a90838b001c4f8901d130505ce0b982dc836b05a402341738816103c4818407000e05cc44a8047115623cc0aa820505ce40220b9c165080e011c42184c719fa1334429885704b621420b2c10b02bb05f40aac4cd1209026604c815508dd04fe05184711a4104f60ec897e815b015c3e8815280e7028c1c18eda80cf2a9455184f51541011e0ed804700e6019c0b28afb2056103c0da4073808e001c03384c71391019e030813d00ce05cc0e2807309d22592039c06703c61d240e2813f0ace011c2df86d30d921bf405684cf09c201cc27c85371eda13f40fd815d050a362c11140ad8ace165431985bf0dfa18d42ba847b1e5a3e7c60982831c3e356447d80ad0a0a140c07a829283c7019c27481c5827e001c0b989d11272408c3648047099e2474270413f82e6011c0e28269027e27440ed86db138204f403386d30d5a46fc4df8dd305b6133c2708793072209b44ef41db880e011a09fc047081e07140238269036a00340ed84e103c61d240b989650ad613e42ba86f11ae6408c755859b0d4a1b2409f85c50a6e079415141e3808e13a40ed41c5929a04f4033800709d226b20b9c7fb008d01ce23d84f90aea05cc87984ab06de01ca0b9c36d06ee0f1a0b2c4c7008d04f6266804681ff06cc0a940479d9e141c4738273008d006e2b5904f0035011e023806712c6065407f404791ce09cc4b18643059a13840238ab3043e04f459581c505aa29fa07fc8e70e560b5a023c8e705ae011c59980ff09820ebc0b98165165505ce473827312c615ac16684e1034a004a0b2c0471666190c120816512ae161407f8799090a45bc70c86511602158c1e481e282cb190c16684e111ce09cc4b191511565011e473821f059a190c55984e10b2e09cc4b181731b9e1f24326819502ca33ec0338aed008d0b5e1338a7e85ab15ac169c6d30d72466402342cd91ce099c26e8007139e132c03381950f1d0a5e16680ff00ae3b3c5b18297099e2d82166cecf08162d8a14bc007052e0b262c188808587001c22842bd8a3a163a092c3b71bd211dc1c4812506c5036e1da8ec300f214ac6f88dc7124a036a152c50b1b8507a623d847f1749078e4578e88802f005c52e416d975205ec55190510ba1041e0f188a08047041c05080770045041e207816d020e3b3c003802304d61d843da9121203506de54c81951355041e05091410045000e340810700062fd20bbca33089e337c15e8a1a827b45bc0fb8531056204f40f486cd0b7e38ec278864f1c2213041d784f905922ccc0db85c904ee01e40bb41e98ad6273a09ed16f05b604f416181e90a8e15ac4eb839d19ea1b2431e866d20160c8c4508059034641c413389aa83d304f416186cd039b13e4023413d83ee121400382a5068e38647b786cd0b7e1b4c71d86eb09e2193c36485b707460dc43468e1121c63c1c09e83230346073401082170dea1ec45bc8e691e3610940f486be854b001c0fb82a51ede1b3471d84f10dea33ba152d16f03ee0a9416686cd1c7613c46778e1100f239a413b8176859b001c8b782db090a45040e0856b13ae0e7467a86c90cda402c191858307a220f46dd42c383ee0b0c5a5905d0ad628641388936858745bc16d84851c322dd42b486cd09e23c1c84f40758a7a01d212ec2cd00b7016c2638abe80b70b3402d84cd1579016e00389af00b63b1c561405b80b62b1400389af05a616141618ac10ace09742788d4f053a299410391d5129e2aa416b8fd9000e104c139847101c2205c3e1425d85862b042b38aa90816097202dc05b155105762ba84f908f61ab435b8e5301ca12b202dc2c3158213e423d85670f06001c0ae81bf135e3e1409f82d508162b0c2c9805b14263f4437081e50b860a8c4c942d58586097456042d3944e001c4d7820511920b5455f82d3157a4754139894e85af220402b42d385a6133456142d5898e0b32169ce6d144d0b367678ac28587131455f84cf0dba2b0a15bc46108050ad6695855323790a9617a80c4842f23fc152821700ae2b0c003858313ca3dbc15a8b6f04ce2a342df82070e5639ec364819516c6132c5808b7307460de215ac2b5000e3dbc2df86c90b0609dc8c48b73042e015c1528ac31e162c0215ac2a51586001c7b79039000e279426284cb075e13a45b1421791fe1bd42788cdf04ee0a9456182170a16194c5b942179586001c4f28f6f0382085c5b184cb2071085e5b7847d04ce2a345848216854b09b447f425d9dba015a0b5c25d1e51006e00d816a8443006c11042a3803643ba149c01b1e49039e00d80e684bb006c2d9423b80361762111c01b0bbd084600d85b4841b006c6bd41f1803635f20e8ca850219072e5a28969034a2a1a0dbc2b5156506ce7dd89d4832f44bc1d7418b881e06ca0c1c1951c39) (ReplayFast.packedGroup 6 0x36a1e1c4cb1c1600b21cdc39b008d0efe265802c877734340af43b7805a03ac6864109821200421d9c4cb0763407401643af89820ea2040cecf010100b6767802c81db3b3c07643ad9d9e14420cbcecf032d03a676780e880cf3b3c033416d9d9e05b200bcecf002d06de76781b6820f3b3c08342179d9e085a16acecf05a9072e76781ca87573b3c45640459d9e011207ccecf01f1022e767808a82333b3c08c41059d9e041214dcecf0535031e76780c680bb3b3c02e41859d9e06121d4cecf075d0e9e7678672873b3b3c39e43959d9e42621c7cecf20a100ce7678032870b3b3c2e440eb9d9e03aa1bececf16110dee7678b4086ef3b3c45d43759d9e23e21b9cecf210d0dbe767876086db3b3c3ae436b9d9e1da21b1cecf0ecd0d76767875086b73b3c3dc434f9d9e1e2a1a6cecf14d90d2e7678ad286933b3c57143459d9e2ce21a1cecf14790cfe767896886773b3c4eb43379d9e2ae219acecf168d0cce76787a0865b3b3c48c432b9d9e24ca18fcecf11090c5e76789ba86233b3c4d5430f9d9e268a186cecf13c90c267678a2c86033b3c52242f59d9e25d2179cecf13290bc6767898885df3b3c4aa42ed9d9e265a174cecf0ea50b9e7678b9c85cb3b3c52742e39d9e2b9216fcecf17710b767678b4a85af3b3c55242d39d9e2982166cecf16e90ac67678a8685573b3c4a542a59d9e2a8a151cecf14450a4e7678a8c851f3b3c3bd42859d9e1dda138cecf1431097e767894084b73b3c52f42479d9e234a11dcecf118508ae767893e84473b3c45941f59d9e2dca0f8cecf040a03dc01641e98d1600420afcecf125e057c26581f482bf3b3c1368ae1000e057c13381e903e211b20facecf04ce2a84003815f04e6264401681951b82352c00383ef02bd07c61338ecf154207c413b823883e3001c0af81e91d9e001c0af82730e5626442658195005907a6767856b176a39a4139899083cb3b3c4ca899109ea265a090cecf143204840bd40c585e6031209ec13d0001077622b801083b7084c2b1414b8ca2052a02dc39f1c02016a0e2d1b1002106fe8a3801083630e1471041718646058e217801082ab07d486d414b8b12310206acaf9008d02d617180468103057c49f89ab05a605ea016c92302e205544918267005a0ac405a8a990ad606fc491402d9246052c0168597080a0202016c02d008a2e4c00381b115b2055c7d48d591ff609dc48a402d881a07140168267124500b6491806102c60354204801103622e4c5b1858307961c2421c81db19260c8c016868e83b7160c8c49117193a162410740d59532001c5018fa9174a160c139898b02c6035426281e9075d06c60d889228353160c6b181a9045615020e2c92304da2b640038a031f5207146fa8457153206fc13b8770838b2eb41338a9904da2b640038a031f5209f40dfc2071a261cac72685ed048e070c139898a810305c45d684650102160c1b582b11d0209cc0038a0315b209044c58e690c162ea45d282a50a8106c61588170834f16fc2ca872b0c9e1914702416393162ea44918267153209b40b1417d9e7e00420b8c26d15b1058e56c800714063ea40fb8e69225609dc52a8eed09e2407a0aac0071405052e1338a98823706540d8405b9c4e462c29d837b03ba016a087c079002103b6551810d14da252c0fb8195093a3f5a074c00702da03b408784f3203a2e9204ccdcf038641c2035c58307a217bc0d3876d1e7605c202dce2722b2026409981f0802300442668047038a03a456380110236016c035826714ce09cc4a8827103ca26c208dc4070021042e17a82fd20fd03a6003811b01d2058c4f440e9800e046c00880e90236052c4cd8011099e27bc0be810b03b600442bf811b04ee09f412f89a68297001c08d823b13de00440be810b044624ec1419032824313d40af411b8242407408d412182c6088c4bd812104b625f411d8981008e01ac0df827d02a90486008810b02fa046e0b1806b023609cc4bd411b8ad6046c0858121029607dc0b18b7704b62dec2ba84f90b2a3a1c2cd86572059096e263801082c71334008414b8476052c00841218816004208dc01108160044266823b0b2e058c0fb812116ee046c20788508477133c008415584ce251a06fc5cd047500467678061000e27c40088b3d02aa2e044c181951b0e15440e680de83c7159c378872301bd0736172804682ab088c2658b8b00222cf40b9898309962e2c035826d159a07dc0aa810b03c62a443688cf482ab001c4c184cb1716071456681f700222cf42cb8121073a27b471d4011802205520e2c26d00d5004603581c5170209cc4c1801103c62a441368acd03ee09f40e6917e838b01ac13981c4844709cc03541fb88f2108a0cbc4f109f2065a0aac1fb171500460aa80111702001c80e89f0802300443d48aab00d50046035800713e2088c008902b16a1088e206812116f207ec5c583a30216160c00389ed00d609cc1368983159a39a474382ab0df107ee0358273000e27c44c184c509960ebc2748b8083cb0b9c3a241e384ce01aa0b9c39d008d059682e804682bb0b9c023406b85ba133c48581731196001c44a806b117a057413e8165121a131c2668907120a076e0df804682cb38540aec1651d8e24320aac061130501ae0ae88ab00d639b4486406b82ba22ac003889502e6232c485801b00d6)))) (q (q (ReplayFast.packedGroup 6 0xc6e1158241080a0292125c061045609c437585ed068e0c6c26583ef005a240413384110622057c1b9903106aa092c19183a28823132c1338311005a1b4c35686eb0bda33ec136831702de1262200cdff00590ff632e802c87df0fbc1f8c107062d0fbe480827d04ce0c421f5c30d016a3a221f4cdd300590f9e05a85f88387070c68943e386963c6c17343d387a20f4a1ecc3d900590f7e822817a8237030408d43d9a0461b2480e817b062e0dac67a43d589f20ea21e9c567208a05ec18b836b1f850f0e00383168783403c02243bf805a13041d481730f2506be0d783a883ab10f439f81d50b3e0c8c2b9405f84b6017c17243bb879609d202fc05f06850e261c28e3a84eb085c17a4253859a09740fa801b060101fe11f801104a609d403f42ad87120ab2190c32119b90ee617984bf02f50e9616f82e306ea39a21d1c0fd037d0e7e260808a8733001c4804107881609b4003813904c2041a1cbc3cf1a5507160e2849a8273102c003840504da04e21b5c17b02e60cea1afc38705590d066018cc70392325219cc263044503d662380f518f90c86671841b18cd06160c282ec863b10e40b141db8b16076a18dc33b099607340164139881a0cf2090c12102710c4e27890290b5d0b861708e08808f0c74023430b8642011a175c30b008d0b2618d804685870e5c02342bd8732011a15bc3a5008d0abe1d18046855b105c1a04117882e045a008c43100210a8621a8010853f10dc008429786720042147c45b002109d622a801084a71164008424f888e004211fc3d90021086e2c182b68113022415e420f8816094a006c0070019080e14b8b6483db0f546aa41c5892e0c4a0d4c439087a0712052c1a9014a07b20f8d1b3002102967d480a51edd07b60bd81530592011a0d4c17b0622057c0f684f109e604841d4858103e208fc2d5830f04ee082485185ed03521baa0f8c1ed02f6057c27983a902a605ec18b81f7008e0e8c0d48e3a83db07041ca815f02f6054c02383a31d5614d42a183eb0d9105262c281c1072a057c0bd833b080a054c1cf814900220f4c31c83bd196905260bd8d07064e1b0435d8e230d261b242a2841f0a7210e40fb879d062d04e61ca815f027205220dccea10e0e0ebc016413982be0e542608138835313047d44181898200b20a4c4d302420ea42928bcf0e0d049e018826d00b9040e01882ed1aba034613682ee813b15ac4804075a08a00b201ec1951cc213c489781a319e2050467c861a8063133c26283a9099600b4018815d1ba500c626283a9099600b406882ad0292027401e800706de01d40188d6d03d903460188149013a00f406884cb005a13141d48007030216340ca807505560bd408180bd024e32c41b3863105b637f2081c4cb005a13141d48103000e132c1574181898a0f0c1d4414981a2132c0168007098a0ea40a48169867613a419f4149899600b42628123836a0ea2068c273006102761338031800e00c426789008063132c0308123007a027401884cf005a034423d81b5067e060c1a1411384c60b92068c4c5099e0ea204ec4cf0996131402383a9005a0344089809d0b4e048c01e829f054205a41e0808281a3048c03084c5000e3a74068409d8996027416d802d0776160c384409d8c06001c091803d0a160274278850b0a7a057c00884cb06be00b404181cd05d5044e3b891950b06044c03081230b5614f42788011000e13140a482030302101c26583a902be00b47d4900d0b821bc46c4808b05b6352c19183270e3a0d7c127833a8303133c265815f00c2001c262802d0b82362416d832306be03aa0a4c123007a16ac0dc8f2682733a840164113a32a132c091803d0292044c10d84c511c5048e0308123027209842658585000e133c080800d1ad2011209cc061000e10cc13a412380c2001c2b2919f04e90406003815f005a0ba4147812306dd03461d4815f005a0ba41b78fdb06d501e61688ef4807b133c068815f1ac60b0c068815f02020b0c068815f035203440af8e83058603440af803d0646083c00881f1099600b474e84c5075201e400383910772345413a8583232a204c38481810872157c24983bf07ea37ec0668138877f13a4178916305e907c60f882c384d609cc16141f181a2057c0d4800700f2054c0f8801101a2057c265802d06220c3c10484c5075215e423d8fa9062e408c2ca8d0b0d3e191447484191d060e4423441f181a2358c0af40d183e203441bdc007046f09b448041f18b0608dc265802d03e2048e0ca8dc10c6218ac35c85ed040e048a11bc06101a2036e136831e81a301841bd84cb005a0efc10380d101ee097a068c37b077e001c2658fa900c213141d480790a62034408c82ef05e215e410380db0e5616fc2ca912b1d1e18d4322815902ae054411b8cf31d5e441c31240d1840e001c7d4847f034a160c06843bf800e132c7d4806103950dee030800706220aac1bd83be879f081c10282a286f72e2415141f183e20a8a0e5c30f062208ac8ad831681b708ac7f1825e80f3036c2058583099600b400380790676018419f852b02be11f47d4808304ce0ac40e5820701a101e6295840b00f200440af83270816057c265802d0dea0dec278873686f7057c0238497000e01e437a8405002213c403080db06f60bac1e3c33b032a0cfa06dc6f50a2a160c50383b504aa) (q (ReplayFast.packedGroup 6 0x1c2027c00d080e006401880070a6200a4016837505523234030808b080a00ac77b8bfb027a32fa015c1cd0736054c13182f08053001c204802b012202040148407003200b420280610f8a0a6c0278c6e8057101c0408091005600a400c802d076a10240ba829b18de018402740918102024478680bd080e0064016826b04c207ec24489008123020416d8019080e09ac016804f1a5d02061e8802b1bf610240148d1707ad016e28b83a880531024014404f863e06544804047811600b40c28195036e0a1c1384029808e013c1368047009e101c014404f880e001c64a804f04ce101402d404f880a0034203804f003200b4022806101020bc417781190715020601881950149011e003802b880a011c05e802a80eb054c08982f08057006401588e5080e099c00683d107ea10ec10e82db005a343410a876d02bd011e00c84070056099c030802d0ace003403a831b0102343410a81c9094a0c3c11583110412408c2ca86d50eca1be469786690c8a19dc0e3804706a20cbc126408186860cec131833e80eb0064203802b04ce00b40e683128057101c00c8061005a0034041831f039a0ce44804019880e00642028e2509960e141de83d107ea1024022802b00c23bdc629834118fa0bc40ab82ee805709b420380190812101471284cb070a0ef4014cef704d60d0418f4019899600a4203802b114e0bdc06584831c3203148b783a908f2155c85c815f12ba10e400c90ab1a8a024419180d08033003420382f7080a42e4038815f075202f46908381013e0d9413581fd139605f41308377063e00640dd83ac80e305d414d8c7718f20b248c6805a805710140158029080e0ef41c2840900b705d414d8c7c809f0aa41ba8cce805709841f9916f080e00341348029017a09ac04e8397010100a664b8999080e102402284cb00c200340af8267080a09b41de84cb13320e1406c80bd179a016c0e5401982be0c3c11582710622031c014400d809e1334204804f00560bdc03a80450032162c0308107001a09840178a8b070a32d41d38359047900ae0158071000e0f441fa82d901b901d600c801d009d01c61368018805f2f2c0c381bc805700ac038804e8033013c0038061003210142048075005e035c05883912156049a058c29b099602742ca8657021101d6027801900e30bf47864019809e102400c840500e241841e883f50216162c137856280e3013c003840900321014712829b09960274041832d205e0caa00cc04f0982018403a80cd01d201c42048299080a0a6c0ba804f134a02c400c800707a203b415080ef07f60dfc080812789960e12080cc851906106c62840ef853605d47bb843909960ef41c2809d19022f9c1d540ed87a20f840d840e980ea033414c804f0162018473984c10646013c4d2815f00320ea485c8f77087203461c385c703fa05f42a640758812013c00380dd1332013c1168409000e0374133804f099602f4202806108120114003858b07a20c4c1de838500b60c5c0a9839502f6055c31c8bc9205d016e2b58e950b2a0aac086834d054a195c813404f800e101c202802d00b602f40688075019a035c09380e902be11f403082cb0812011402780ed1f52054c1888317031209c2076c4bf05e20bbc155901305d903a60308ccd114642f4174836f05b63c3a027c1270596016c03a80d7019a1024068858b00c20f44018804f199a3a5c451404f806201147d4802d017a057c23e810101de0ea4074816d009e13640768394809f1af435d8d4b0d920d5402740ef9ace035c4db908f03da257c0774355855e14d2076ce9501d9049e03080d1005a016c05e82cb080a0c4c0e683d106360724115812707a5072678781c886370bc4787815286270cec74a82b0859709b403a421587d20ea203ac05b01a201841e8807503f702f411581c99d2a0aaa084cd6507c60bc2068c26712023ea4068806104ce0c7a068c02d07a2410a02dc3d1080e034402d807580ea240202dc0d1080e0f441fa82db080a099c02d802d02a61d14086405b880e016c018802d01a20f441fa82db081201140938dfb14f209b4822826705b600b42c5836f04e20c4483f831702ae424c32785630d523c2205dc109017506260ab87c0824f00c47d4807504e20cec1cd86d30df219d421c843d02e20d42068c40700c2062402d840505e210240228fa904ce165432b81270d0a03420c4c40700c20c7a02dc189080a0184016858b07a210241fa8007008a0b6c0e4822b05d20d74178831f04ce0aac24f90230d3e1b2402d83c71bf629e483f81fb0ac507261e883f505b610140c4800700c208540a982af0392099c48041c9805a159c188812506761d9449381c91a5d08561e880748313018401683d105e6001c1ef4177913e00b20a7c10f029e12148b7807b00fa0b2c0c484ed165a08547e64123824a0cec0918125067605ec11590230d92159c37586b303ee05dc29d815282ef043c2898ebb02bd0496092817684ab16041d441778ace05ec1158271046e1e8c18b41258456090405283f104560904052844f0ace05ec18986cc802708ac12080a502f60dbc009843906363dbc2c185a90b5a13c40f7890104da049418b905904a9004e1d7822b048202940bd831b1ede05dc0af8395002505de08783bb1ede08ac1b783550646384427886cd02ee0c5a1aacd0f021d) (ReplayFast.packedGroup 6 0x18411582711ede16fc327831102a609f436a8689061a0db43e08dcf012a05440f984cb005a0ff471f83e5087e00940c78042808f02740038f6f00c202441208e7d0dd6165432785ed0c66014c023831e80a70274003809100c2018c7b786eb0bda39f4327820700621cac02982cd01320bd2029cf6f0e56132c01681911d2a02fc01286eb0bda081c01885f91d1203dc1e682ed06ba040c10887c10bea4392022c04500a60114003830d099600b40318854808b027403180071ede00c404f827100760c4413e80ab06760ed40188271062209f426586d307fa1ab421c84011202192c0418044815700c413884cb049610e41fe409f8c5e132c01680310122027c6e0854d032a09cc176409f813a02440038f6f099600b423285311962370406081950b2a081c32b86452126373c6ae9071012a04b40eb81ff0c02056a048c4cb005a018c04f826704e60aac2658090813f018c0f1823b032a099418f409d800e3dbc2ca8633099600b401d834d000e0c5c6e08247032a01aa048c855005901ae13982ee80c7001c035826700c60a4c186827305ea132c0bb408384fa1f040c48db7029a41340a940478062153411d8047040e0262035c5b900c7132c028c15d0059011e6e0823a806701148158062804700cc135802306f600ca011c033008e095c0358007001a3dbc37585ed0066020c2dc831f00a2057c01182bf04ee434407e83e702f901460358007001a3dbc18386b90b06134c3058277018e0142041c26d006700340194063842e014e03082f480a307742d64033800e00cc7b7804700a20cec18683eb07ce02d41e481dd02e21b7a028c05102be0edc03580071ede00cc2328597008e00c41c2805102be018c02985b905aa09cc17a40538dd617b4369867507ce02d48178ed91c7e1b7c1ab8e890266023c21c80c306460c9422283c90d2e0a7c2e680fd2262014a031cf6f068a01bc36985c322ee0eba028c06b040e00cc2328031070a001c7b786d30b86011c02883451a5602f4041806f00c6089a037c02d01d6267a031c03308ca00c41c2800700d609047b786f90872160c8b782db1c6e3a243c883c91c42390416340518066011c03180330062001c7b7804701d61b7c45b84d0808f001c035803102f615ac37585ed008e160c024c17d03ba03f486882770b59011e0188335001a0f9c0fa403380d600c40038033066a05ec173810f001a07d42068049016a1642019c0510122057c019810f00de00b40238273010501be139808304e6057c1d7810f064e001c39786b9060e2402019c00702a602440af803100de3434006803280df15ac01684c1075213cc04f40518122057c0358007013a01440a982f101560b54016405180d6057c05880cb067e0c1c74a8675001a02f408783270ad6001c1dd8105063e399c0b380fd0252014403740cb8162043c0af806b034a15ac1838e7d1bc6182c2ca85b70d72193c13b86330196341c26d8333066e0ca413d8de71e3643c435f40b1800e0c5c087815f06760c9c0358241072a08ac018863b061e161444888c701623dbc5e38149055a0d7c06591d91a8d02c67118e6904ee032a04ec09101620272065c4f109e609542d540c782be0c9c03581a523323ae468383a90a9e13c41d040b1800e057c06d823700d6069409c810f1962161c31882770d7246641d4900509e2341c12b40ab82a61ca417840a58062001c0918316813f0e14755409180c20244083809d84da0cb2048c091000e00c418b822b03ee0dac71d800d1edd0246048834b05e207dc2b5803107110246048809d066d0246048809f03ee45042b5806b048244ac027814f0685027e19f809da0aa0c1c2e181730a690246003802d0a260ea40da8168810339bc0164075851e058a035c061003201aa038d0d3005901be0b9835280d708ec1368007062215ac030803100d61b4c2e182a505560d340868fe9056101ae11d8007062215ac03082ab00620a941368ebf0699013e0fb8164809303040224047864e3ed201dc0610033099c00c4029800e0c3200cc01907320c7c1d9832a8033098418f801904260e642b58247212e39a200cc39904c200642a682230036091a00cc31f0732098400c8247065a07dc2c1856b02761b4c8a986a30b8609dc157806e803f06540c0401999be09dc2b5801904be39a4184401999be09dc2b580191cd20c7a00cc00d04ba10341e0400d80c2101c014801f000e0034083801900570bcc15782f08033006400384070052007c00681070762054c157817a801b1024030800d080e0064015802d003e00a401d840500ea05d414d82af071e31ba01dc4070032007c0158029005a0034133840500ea0abc1c7817b093e0a92015c01f00520e442038019005a00341e882db080a0e147868049017a00ac6fd80610076011c23e847b02be01ac1d4404787720abc178815303060b9201dc01f05b600a42038405070a0e44024802b00c20064133800d059200b41ba82a9191a332c268838f062a3cdc5cd402b880e102400c8f0d080a02ac038803b09a20ffc25888be803f10242038031000e0064015826b00520e44016800d04c214fc27884c50752007c705804704da159c6b9854c8057001c2038029009e099c2028175053631bc0308407003200b400684c5075211ec1e8808b00560f1c05580810a360fd2040d1c32172))) (q (q (ReplayFast.packedGroup 6 0x7c00b802904d60aaa014c2610021007e0e08019002e007c11d40178ad6081c00b85950c66089400f801102720cb200bc01f043e005c19e8e94802f007c015854d002e00ac0128241003e15ac008831f00661cac0ca802d055e00740144033804a007c2b58223050e011a015c01104d6160c2b586eb0bda012401584390022160c2b5801f0dd617b434686d30d5a0eec210841f06460c7c0198277048616ac278803b005a00f40dc815e807b058415f403b89e23a84869805b02bd00ce103856b187239ec0d1815f09de016403883a88057160c2b580250b5213c41578eaa80531304012853107520ddc3c9839c804b00942658029002209ac003802d061a407417a4029804a132c01540258656007e1368010802f09ac008c007002200ec22840118022008c00f82e3002e0b3416e827305da39142e18024803f001c014801f04ce005c7b7803302be00f403082ab05ea08ac10383f71c8a34ac2df872b0cae191435680c30dfa05bc7698050807b007c008803c8067005c7b7801f002200cc01ec273067d00ce27a81731d5500a6035801f8382006400f825d00220cdc2b4801707860d343958195077d007e1338017003e00440fb915304fa0ac42b5804e804b05cc67a401f84ce005c0298029049222d2008c017004a00cc0038f6f00c2004418b82710f4608aa008c043004a007c026803d008a0042028c2ef02aa066c838403d8066018400f8025005a00f40ca82f505da0bbc73e83071c9a1bf435685ed02de057424c403d8e5600ca00fc06102be001c019802504ce005c008822f008600f40d28121040e014402a82e3003e050202ac05508fa060202ac033002e13d400381a501510146103815f034a0ea41bb847f23323a9c75486bd0d76352c35286c91b82063429b85350d8e07e415e82e31af234a201ec15f004a010c0f280170066009417682ef000e08ac245826700ba08fc73e84d70dfa0c8c18e85a08067001c1338293004a010c00b8273055600cc133806706620d32019c2670556099c1a68311007a15a416b83a909f21b32012c267002e00441178025069a09cc0038311006603cc1498f6f0b2e0aac0fb828506220d1c2df8e690c9e1b2478d813100a206dc26083a909fa33d404b82af057a0882028c1310da616dc4178d01039e030c0f0808f00aa0a3432385ca804b010c0128273000e0294009802c804b1cac012827304e9009600880071ede09cc00b86eb0d6600941a782ef032a00b426083a92332057c022c48522de0bec0a54025800e3dbc00b8011004a39a413b80d31dd9009600b80071ede16fc32781551d2a030c02182730066160c012802b81aa00b2012c6eb0bda16fc364849709820ea420682f100560de48bb819b1871005e0218267054a09cc021800702f61cac0218017000e05ec103824105e60b7c01981f50b06008c2b48011071e00b420682e70daa3a5434480bd004a0e4437c843901460f14044838302be3b942d84025818a0d6c7b4907f004a0b6c79580bb0b1228ba012c4a310f237e200bc04304b2010c1a4859703ea099c15280f9054a081c13982c520e21cac179856903850046133804500860094129802506ea010c031804504e6022c008808104b500460218045079e018c012837504e6022c2b5809105a6097c0fb8e7b02be1bc42df86eb0da6019415c8d4b0dfa1a342f685b720be42941d4812d00220d1c00b839f03aa0e4c114401180c6010c022821f079e00941ba827301160244169856b04be39ec37585ed214a03f483881a30b7e1bf482f83a90da619d40af8343010615b400883d900b214641704011868608fc00882a1049e0c8c172805f00a21aaa048c375011615ac00d83a505d9022e2b5834906120b8c023c577008e0f546b940838ad60fdc6b9864509e230e40d190e31dc600b2012c063008a010c012825b069209cc040c2f30ad6069a012c063008a009412e830104f209cc17a81f70c761bdc0d1837d005a438c278917e804b00940358045004a0c242b585950c6602040128063008a020c0af802322de0b6c2fc81f0810715ac37586b304e60bbc8cc83a91fa60602012c0450ad6018c36985b70dd61acc1e7808307960094030808b0e3a0ea4260802d02ba3432045c25f034a33c40e09199075e022a012c3cb008a15ac36985b70dd617b42df86c900460d1c0af802506c602440d18de3187204dc13d809504e6097c0fb81931e8e33d4366809300aa0dc406f409599e209cc12f40918e5615ac030825f0116034c871402582be15ac2ca86330dd617b42df864f04f2375c6798c1302aa39a401281a3033644b40d74083808a15ac03185950c661bac2f680230106005c13c86231bae33cc6098d131ab243942fb81aa8107018c02280910752060402280630ad6018430f8082812315ac37586b3233209cc041c25f023207a43114063808a010c1a682a500c60a8c041856b043e09cc155809102be16fc6eb86c9036e130436383a881230aac048803d807a0602048c2ab006603cc15182850ad60ea42df91530d9a38ec327827f050213ec15782b704420aea041c1f704e60aaa031c34d0546006c16b4045808a099c029c007062101160038044808f15dc3758d730bda13c427a8caf0e36057a022c061062e0c3c021817b1ede09e4734822a8087001c031809d008a011c48082670062) (ReplayFast.packedGroup 6 0x1c04c8033013a024c01180508067003404c80430006004c00b8033004a010404a901d00c201a2020c02901ad00f60678c168067001c040807501b201fc014815d00660abc365401f82a6008c7f14003801a0154018804300ce000c023801f007a099c00e403d800e0abc0a9805701aa00b442e80230359007e02f80048007011c02a80c700c6010402a806b000a019c003809f002e00f4038800b00f2000c05d8a108017202418c400380023bdc002804300f202ec01f807b03de07ac0058085003e000c0e98117095204a40618c7880f7001c04890af016101e614582c901a501c604f8031001e04bc16883db007e086c03d80b280d7010c02f805480cf015400b809f000e08fc0ee87710c06100c72384b91b2601e414f8219016d017e018813f00e6180a02ac06b00c6019c0218055002601c45d582af001a017c1014071808201ac033847b001a01840388943148e057408d40718306403c4bb405980aa0ef402c800480d701ac023886880d7011c00680d51099019e02080630086001c5028067008e01b2033c47b00aa001c079800d19fa279c50b815d055e12643508e008083005c0208065801a011c42380d510c5010600b80070082296c5d18a0d040a00345b6815d20110106006803100c6005c021806500ae080c5b481570081019604f800700ca2e3c25e89fc80cb00c400380f302ba01940a980bd01a211bc716869e80cb027c06084bd1a0a08145264063802e010c003800d008e02640098063010201ac037815d0489018e0068099008e001c041806300e202bc0334063800e003404c8047017e01d4060806301c202ac026406384ce019403140bf8132001c0ae80db02a601fc1578051000a1b2c05f80c881b70264057c0c100a1020e04c8007011201b4041808b011a0abc028815d000a1b2c05780bf851213c413380be803b001c00680470039036600383bd03660012016c0d514950096016802481af035403540d3999233041598c7681a3054c1578a088057028c1e2401980560062064c02b0191033e015910a8023051c00840cd9dfa0042065c02b0521031e015820f00210316015811e818700ac12840bf805618b400840bd80560a5205dc02b104d02d61008010816700ac45440b180561142057c02b102d02ae01587d2815300ac84440a7a0220042052cfad002102862bf8010813f15ec008409d80562b4204cc02b04b902560158ad6812700ac567409180560a9a047c02b02e90236015881c811700ac41040898056206a041c02b1049020601589b480ff00ac4dc4075805626ca038c02b137901be015881e80d700ac56a40698056254a033c02b15b5018e0158a6880bf0474700405d82ba471a010c2f906cd0016008840f005600440108005081605d2002c011099a00ac0088c9500ba00140068cd5038a3c142678021000e01b477b820f18060004663834103b2473c3748f170fc2006c3f2405d98a60086008840b002231f40068021185a001c002805d0f9a017c66a815d099a3ad202fc2db002200ac26684c70fa6374c885405d98fa0084003800500da017416d8ef7180604a407e8cc70616325413386690d9e4354118405d801a335400880051dee0d9c26681c480b7004450884c700fa012e18c800d1f45008605e8007000a01b477b8c03192a331c00091cf1fc60392002c011000e03cc00280f5185a331c77b8c03218e023403e800d01c602cc1ee80a71f46102c6238035009612dc0008c9519aa33640bf81a103b2008416082eb01ce05aa002c011081600040158c4701e605e40a18ccf20c602847b9800518ce02bc0958c95046603c40cf4059855e2d2202ac00d0022133402b8b9502ba00442638dd317310136008802b08161422020c0110ace0abc3ad401d805621cc00e403da21e139a015c0470022098401e84cd099e0034136800701c20104616802b055e0132015c00d0082010c01582b500ad010600884cf001a010c00b804104da00ac2b58007015a1f542318873055e1e4a029c2c918510136008802b000e0034460892111fa081c207815d10e63412020c011008a0034130803104da00ac003840f0082230449088fd10e6081c026404180a60abc008857b005615ac020405380221334263802b08160984086820704da244c48891d504d621f2028c15d15f9013e0088fad1d1217e41e48074809b057468240499fee3fe2023c40f0021011626680108087102c00840419d563f9c37c402b8022001c205815300560abc006840f099a133c2638a0113c628240ae847b1f2e001c00683ed04da21ca01ec011081e3bdc267840b1a2e00ee0518448806706a42ac402b84da00aa016c43d047d00ae008818b0022103c003800d01c2102c0158ef7005a345c05184cf089100b607a8c2c80570044207840b1a722c4477b806922f2314c0a28d23224602842678771001e1c5c03f88b11c120c82014c2af0d690096008857d087210f42018e4702c5008e0208152803f335c67282c919b5007600381750c3a038460b401984ba033c3e64017898e0042009c4cf002300340308017004a14c400380110046004c00c83108027004c092802c8023001c03080190022005c0128531005a018400c8311061a0494037401180c2001c00b8311004a14c409082711ede004400e830f0aee0a1c3758d730bda2b7c0cb40178022)) (q (ReplayFast.packedGroup 5 0x14105800d05fe026c01040058472000a000c00f08be000c00780a7053a0294003800b001a457c30180cd0b3a06fc007860307060014053808700fa0e3405283690016000c1178f2f01f603cc01481350002004404b8013196632dc20d8c568027077c3144011800608bc61d8c730332313a003c00b001a1f1c00782db0b2e000c00880150026029c147829d0c060334088852104e6001c0278202800f001c2e04013801e0044005800d0f8e000c00980171d92044200bc00f0026002c00687c7002a457c13382730032058c2ae80171b4e02d200cc00b001a0bfc00780130f8e005414b80170169004e007800b001a1f1c00980158022045c13383028027077400740098016002400a8045001a0c12005c047001a006400780430062000c03b805f000a006c404800b04720b3c10587fd00261b8a00dcef70002003c021805f000a0074164801a803b010c647801d1981006e001822f198632443048bfe8033003c0218003000e017c002801900360b64071401b80a6309a00ccef7000e016c00c400b801e002c25a83fb0c05003e021800e8033006c000400f802e003a009c00700460ef406c800501820122007c047001a3bdc022800f05fe345c010400f808e3bdc0018001001a001c16c80e3008a006c00780130032007c6618cc1059200ec002401f808e3bdc0068003045e00746488c8f17d20b240138037000a32240518073077a09cc012401d83b2011c77b8003045e3c5c30285cd1bb62ffc5fe82c903ce00140398c048037000c1178c2317aa182460e4019808e003400f801b009a309c00c80aa8037004c00e8047001a001c75a8463015a1e5c157801b0d9600660ae8018801f003c6d28002801f0fe400181db001e000c0658238801f0c640078007008e012c68d8e4707f6004c0068ef7007e02e469183611b5602a400286e300b203fc0e88c25185e030413e8098805300d401c8c42804b000c0508267004200bc08a83c4803f023c00387d50079006e15784f9000a0314144852d18fd000e0228047001a000c0038013003e01b401480250132006c4244025803e004c0018017008600940378089011a022c157805c804b001c00f806d000600340218013005208142bb801705060194016885f10ca1c3c012901d0e0a08d43778eff02a205640ce82c3041900b600f800700da000c006801b0053200c06a8800803f010c006801f005200b402b4029803e00cc0018013001a005c0038157004a11ac34f868300a200a451f8a5100822672028c00714862684529804182ba1c9200fc0330006005c2bb8283003e055c0128e50803f001c021800d003d00ce021800d002e) (ReplayFast.packedGroup 0 0x8a00040078043006200ac00580030012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24607 : (runProg 6 (evenMask 217) (s24607,get4 s24607 0) p24607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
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
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h46 h54 h61 h64 h68 h75 h84 h94 h100 h107 h108 h116
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u84 (R u68 Z1006 68) 84) 116)
  have u82 := (R u116 (R u84 (R u68 Z1012 68) 84) 116)
  have u88 := (R u116 (R u84 (R u68 Z1015 68) 84) 116)
  have u92 := (R u116 (R u84 (R u68 Z1016 68) 84) 116)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s24607 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z4803,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1207 u20 20),Z5405,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u107 Z2226 107),(R (R Z6995 u28 28) u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3472⟩,⟨⟨(R u71 Z325 71),(R Z4933 u14 14),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1559,(R Z5531 u100 100),Z1559,Z1559⟩,⟨(R u57 Z2521 57),Z7463,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3707⟩,⟨⟨Z618,(R Z5020 u14 14),Z618,Z618⟩,⟨(R Z1760 u100 100),(R Z5670 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2838,Z3884⟩,⟨⟨(R u1 Z817 1),Z5289,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2012 71),Z5826,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z3055 121),Z4427⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4835,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1296,Z5426,Z1296,Z1296⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7107 u88 88),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3545⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4950 u14 14),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1595,Z5582,Z1595,Z1595⟩,⟨(R u116 Z2589 116),(R (R (R Z7589 u28 28) u83 83) u92 92),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3760⟩,⟨⟨(R u94 Z686 94),(R Z5044 u14 14),(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),(R Z5698 u100 100),(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,Z2868,(R Z4071 u14 14)⟩,⟨⟨(R Z940 u20 20),Z5324,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2046,Z5855,Z2046,Z2046⟩,(R (R Z3235 u61 61) u64 64),Z4545⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4857,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1447,Z5469,Z1447,Z1447⟩,⟨(R Z2423 u43 43),(R (R (R Z7248 u28 28) u75 75) u92 92),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3594⟩,⟨⟨Z456,(R Z4976 u14 14),Z456,Z456⟩,⟨(R u1 Z1663 1),Z5614,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R (R (R Z7689 u28 28) u88 88) u92 92),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,Z3808⟩,⟨⟨(R u71 Z733 71),Z5220,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1921,Z5741,Z1921,Z1921⟩,(R u57 Z2933 57),Z4191⟩,⟨⟨Z1076,(R Z5353 u100 100),Z1076,Z1076⟩,⟨(R Z2079 u100 100),Z6329,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3333,(R Z4735 u14 14)⟩⟩,⟨⟨⟨Z289,Z4887,Z289,Z289⟩,⟨(R u126 (R u94 Z1530 94) 126),Z5508,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R u107 Z2446 107),(R Z7347 u88 88),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3644⟩,⟨⟨Z489,(R (R Z4997 u14 14) u100 100),Z489,Z489⟩,⟨Z1720,Z5648,Z1720,Z1720⟩,⟨Z2758,(R (R Z7758 u28 28) u92 92),Z2758,Z2758⟩,Z3862⟩,⟨⟨Z790,(R Z5255 u100 100),Z790,Z790⟩,⟨(R Z1973 u118 118),Z5776,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u121 Z2963 121),Z4308⟩,⟨⟨(R u7 Z1143 7),Z5378,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z6931,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3390,Z4781⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4813,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u57 Z1248 57),Z5409,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z7004,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3503⟩,⟨⟨(R u71 Z332 71),(R Z4937 u14 14),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1574,Z5543,Z1574,Z1574⟩,⟨(R u121 Z2542 121),(R (R (R Z7502 u28 28) u82 82) u92 92),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3713⟩,⟨⟨Z632,(R Z5032 u14 14),Z632,Z632⟩,⟨Z1765,(R Z5684 u100 100),Z1765,Z1765⟩,Z2852,(R Z3975 u14 14)⟩,⟨⟨(R u65 Z856 65),Z5296,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u71 Z2019 71),Z5834,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3059 121),Z4459⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4839 u100 100),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5437,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2334,(R (R Z7130 u28 28) u92 92),Z2334,Z2334⟩,Z3550⟩,⟨⟨(R u1 Z389 1),(R (R Z4954 u14 14) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1601,(R Z5588 u100 100),Z1601,Z1601⟩,⟨Z2632,(R (R (R Z7594 u28 28) u83 83) u92 92),Z2632,Z2632⟩,Z3776⟩,⟨⟨(R Z700 u110 110),(R Z5049 u14 14),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1885,(R Z5702 u100 100),Z1885,Z1885⟩,Z2874,(R Z4084 u14 14)⟩,⟨⟨Z1041,Z5333,Z1041,Z1041⟩,⟨Z2053,Z5860,Z2053,Z2053⟩,(R (R Z3258 u125 125) u128 128),Z4644⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4865,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5486,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2429,(R (R (R Z7254 u28 28) u75 75) u92 92),Z2429,Z2429⟩,Z3611⟩,⟨⟨Z469,(R Z4981 u14 14),Z469,Z469⟩,⟨(R u65 Z1692 65),Z5627,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2703 116),(R (R Z7733 u28 28) u92 92),(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3827⟩,⟨⟨(R u71 Z746 71),Z5228,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1925,Z5751,Z1925,Z1925⟩,(R u57 Z2939 57),(R Z4205 u100 100)⟩,⟨⟨Z1088,(R Z5358 u100 100),Z1088,Z1088⟩,⟨Z2083,Z6473,Z2083,Z2083⟩,Z3341,(R (R Z4739 u14 14) u100 100)⟩⟩,⟨⟨⟨Z294,Z4893,Z294,Z294⟩,⟨(R u126 (R u94 Z1539 94) 126),Z5515,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z7359 u28 28) u92 92),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3653⟩,⟨⟨Z499,(R Z5002 u14 14),Z499,Z499⟩,⟨Z1729,(R Z5655 u100 100),Z1729,Z1729⟩,⟨(R (R Z2767 u118 118) u125 125),Z7775,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3868⟩,⟨⟨Z799,Z5266,Z799,Z799⟩,⟨Z1977,Z5780,Z1977,Z1977⟩,(R u62 (R u57 Z2971 57) 62),Z4364⟩,⟨⟨(R u7 Z1149 7),Z5391,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R (R Z6949 u28 28) u82 82) u92 92),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3422,Z4788⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4824,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u121 Z1271 121),Z5413,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2284 108),Z7035,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3521⟩,⟨⟨(R u7 Z337 7),(R Z4941 u14 14),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1583,Z5564,Z1583,Z1583⟩,⟨(R u121 Z2550 121),(R (R (R Z7524 u28 28) u82 82) u92 92),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3737⟩,⟨⟨Z646,(R Z5036 u14 14),Z646,Z646⟩,⟨(R Z1791 u43 43),(R Z5689 u100 100),(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z2856,Z4044⟩,⟨⟨Z873,Z5308,Z873,Z873⟩,⟨Z2030,Z5840,Z2030,Z2030⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4475 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4844 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1353,(R Z5448 u100 100),Z1353,Z1353⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R Z7136 u28 28) u92 92),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3568⟩,⟨⟨(R u65 Z418 65),(R Z4963 u14 14),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1606,(R Z5595 u100 100),Z1606,Z1606⟩,⟨(R u116 Z2642 116),(R Z7637 u88 88),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3783⟩,⟨⟨(R u7 Z713 7),(R Z5053 u14 14),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1899,(R Z5706 u100 100),Z1899,Z1899⟩,Z2878,(R Z4103 u14 14)⟩,⟨⟨Z1062,Z5344,Z1062,Z1062⟩,⟨Z2059,Z5866,Z2059,Z2059⟩,(R Z3263 u125 125),Z4665⟩⟩,⟨⟨⟨Z247,Z4877,Z247,Z247⟩,⟨(R u94 Z1476 94),Z5494,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2435,Z7302,Z2435,Z2435⟩,Z3616⟩,⟨⟨Z480,(R Z4988 u14 14),Z480,Z480⟩,⟨(R u65 Z1700 65),Z5633,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R Z2713 u100 100) 116),(R (R Z7740 u28 28) u92 92),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,Z3832⟩,⟨⟨Z768,Z5239,Z768,Z768⟩,⟨(R (R Z1945 u46 46) u54 54),Z5766,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z2946 57),Z4245⟩,⟨⟨(R u94 Z1110 94),(R Z5362 u100 100),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6581,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3376,(R Z4744 u14 14)⟩⟩,⟨⟨⟨Z298,Z4903,Z298,Z298⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z5522 u100 100),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R u108 Z2485 108),(R (R (R Z7413 u28 28) u83 83) u92 92),(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3665⟩,⟨⟨(R Z519 u43 43),(R Z5010 u14 14),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1743,(R Z5660 u100 100),Z1743,Z1743⟩,Z2825,Z3876⟩,⟨⟨Z805,Z5272,Z805,Z805⟩,⟨(R u7 Z1987 7),Z5785,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3020 57),Z4403⟩,⟨⟨(R (R Z1177 u83 83) u88 88),Z5395,(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨Z2171,(R Z6968 u83 83),Z2171,Z2171⟩,Z3428,Z4793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 Z1279 121),Z5417,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2308,(R Z7083 u82 82),Z2308,Z2308⟩,Z3528⟩,⟨⟨(R u7 Z344 7),(R Z4946 u14 14),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1588,Z5575,Z1588,Z1588⟩,⟨(R (R Z2581 u52 52) u54 54),(R (R (R Z7568 u28 28) u83 83) u92 92),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3753⟩,⟨⟨Z680,(R Z5040 u14 14),Z680,Z680⟩,⟨(R (R Z1814 u67 67) u100 100),(R Z5694 u100 100),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,Z2863,(R Z4059 u14 14)⟩,⟨⟨(R Z885 u20 20),Z5317,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z2036,Z5846,Z2036,Z2036⟩,Z3231,(R Z4508 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4849,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1388 u75 75) u83 83) u92 92),(R Z5453 u100 100),(R (R (R Z1388 u75 75) u83 83) u92 92),(R (R (R Z1388 u75 75) u83 83) u92 92)⟩,⟨Z2401,(R Z7182 u75 75),Z2401,Z2401⟩,Z3579⟩,⟨⟨(R u65 Z431 65),(R (R Z4967 u14 14) u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5606,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2651,Z7652,Z2651,Z2651⟩,Z3801⟩,⟨⟨(R u7 Z720 7),(R Z5196 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1905,Z5715,Z1905,Z1905⟩,(R (R Z2902 u54 54) u64 64),(R Z4113 u14 14)⟩,⟨⟨Z1072,Z5349,Z1072,Z1072⟩,⟨Z2072,Z5872,Z2072,Z2072⟩,Z3323,Z4724⟩⟩,⟨⟨⟨(R Z271 u14 14),Z4881,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1485,Z5501,Z1485,Z1485⟩,⟨(R u107 Z2440 107),Z7338,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3620⟩,⟨⟨Z485,(R (R Z4992 u14 14) u100 100),Z485,Z485⟩,⟨Z1706,Z5641,Z1706,Z1706⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z7749 u28 28) u92 92),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3858⟩,⟨⟨Z778,(R Z5248 u100 100),Z778,Z778⟩,⟨Z1951,Z5771,Z1951,Z1951⟩,(R u121 Z2956 121),Z4295⟩,⟨⟨(R u7 Z1135 7),Z5374,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6920,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3384,(R Z4748 u14 14)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z4925 u14 14) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1554,(R Z5527 u100 100),Z1554,Z1554⟩,⟨Z2507,(R (R Z7446 u28 28) u92 92),Z2507,Z2507⟩,Z3689⟩,⟨⟨(R u108 (R u68 Z587 68) 108),(R Z5016 u14 14),(R u108 (R u68 Z587 68) 108),(R u108 (R u68 Z587 68) 108)⟩,⟨Z1756,(R Z5666 u100 100),Z1756,Z1756⟩,Z2830,Z3880⟩,⟨⟨Z809,Z5285,Z809,Z809⟩,⟨(R u7 Z1996 7),Z5821,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3033 57),Z4415⟩,⟨⟨Z1198,Z5399,Z1198,Z1198⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z6989 u88 88),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3447,Z4798⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4807,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1235,Z5406,Z1235,Z1235⟩,⟨(R u107 (R Z2241 u75 75) 107),(R (R Z6996 u28 28) u92 92),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3491⟩,⟨⟨(R u71 Z326 71),(R Z4934 u14 14),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1560,Z5532,Z1560,Z1560⟩,⟨(R u121 Z2535 121),Z7474,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3708⟩,⟨⟨(R Z620 u14 14),(R Z5029 u14 14),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R Z1761 u100 100),(R Z5681 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2842,Z3885⟩,⟨⟨(R u1 Z819 1),Z5290,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u71 Z2013 71),Z5827,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 (R u107 Z3056 107) 121),Z4429⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4836,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5429,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R (R Z7118 u28 28) u88 88) u92 92),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3546⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4951 u14 14),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1597,Z5584,Z1597,Z1597⟩,⟨(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z7590 u28 28) u83 83) u92 92),(R (R (R Z2611 u82 82) u118 118) u122 122),(R (R (R Z2611 u82 82) u118 118) u122 122)⟩,Z3762⟩,⟨⟨Z689,(R Z5045 u14 14),Z689,Z689⟩,⟨Z1871,(R Z5699 u100 100),Z1871,Z1871⟩,Z2869,(R (R Z4076 u14 14) u100 100)⟩,⟨⟨Z1023,Z5325,Z1023,Z1023⟩,⟨Z2047,Z5856,Z2047,Z2047⟩,Z3255,Z4564⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4860,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1461,Z5470,Z1461,Z1461⟩,⟨(R Z2426 u43 43),(R (R (R Z7250 u28 28) u75 75) u92 92),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3595⟩,⟨⟨Z460,(R Z4977 u14 14),Z460,Z460⟩,⟨(R u1 Z1666 1),Z5615,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2697 116),(R (R (R Z7690 u28 28) u88 88) u92 92),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3823⟩,⟨⟨(R u71 Z739 71),Z5221,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1922,Z5745,Z1922,Z1922⟩,(R u57 Z2935 57),Z4199⟩,⟨⟨Z1077,(R Z5355 u100 100),Z1077,Z1077⟩,⟨Z2080,(R (R (R Z6409 u28 28) u83 83) u92 92),Z2080,Z2080⟩,Z3335,(R Z4736 u14 14)⟩⟩,⟨⟨⟨Z291,Z4889,Z291,Z291⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z5509 u100 100),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2451,(R Z7350 u88 88),Z2451,Z2451⟩,Z3645⟩,⟨⟨Z490,(R (R Z4998 u14 14) u100 100),Z490,Z490⟩,⟨Z1723,Z5650,Z1723,Z1723⟩,⟨Z2761,(R (R Z7760 u28 28) u92 92),Z2761,Z2761⟩,Z3863⟩,⟨⟨Z794,(R Z5256 u100 100),Z794,Z794⟩,⟨(R (R Z1974 u110 110) u118 118),Z5777,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),Z4311⟩,⟨⟨(R u7 Z1145 7),Z5379,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,(R Z6935 u88 88),Z2136,Z2136⟩,Z3412,Z4782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4814 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1265 121),Z5410,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u107 Z2274 107) 108),Z7006,(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3505⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4938 u14 14),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1577,Z5545,Z1577,Z1577⟩,⟨(R u121 Z2544 121),(R (R (R (R Z7512 u28 28) u82 82) u88 88) u92 92),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3715⟩,⟨⟨Z635,(R Z5033 u14 14),Z635,Z635⟩,⟨Z1771,(R Z5685 u100 100),Z1771,Z1771⟩,Z2853,(R Z3976 u14 14)⟩,⟨⟨(R (R Z859 u82 82) u83 83),Z5301,(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨(R u71 Z2021 71),Z5835,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 (R u107 Z3060 107) 121),Z4464⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4841 u100 100),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u94 Z1320 94),Z5438,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2336,(R (R Z7131 u28 28) u92 92),Z2336,Z2336⟩,Z3563⟩,⟨⟨(R u1 Z392 1),(R Z4958 u14 14),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1602,(R Z5590 u100 100),Z1602,Z1602⟩,⟨(R Z2634 u52 52),(R (R (R Z7596 u28 28) u83 83) u92 92),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3778⟩,⟨⟨Z705,(R Z5050 u14 14),Z705,Z705⟩,⟨Z1893,(R Z5703 u100 100),Z1893,Z1893⟩,Z2875,(R Z4092 u14 14)⟩,⟨⟨Z1046,Z5338,Z1046,Z1046⟩,⟨Z2054,Z5861,Z2054,Z2054⟩,(R (R Z3259 u125 125) u128 128),Z4651⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4866,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5488,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2430,(R Z7293 u82 82),Z2430,Z2430⟩,Z3613⟩,⟨⟨Z470,(R Z4983 u14 14),Z470,Z470⟩,⟨(R u65 Z1694 65),Z5629,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z7734 u28 28) u92 92),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,Z3828⟩,⟨⟨(R u71 Z751 71),Z5233,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1928,Z5752,Z1928,Z1928⟩,(R u57 Z2940 57),Z4211⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z5359 u100 100),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2089 57),(R (R Z6545 u28 28) u92 92),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3372,(R Z4740 u14 14)⟩⟩,⟨⟨⟨Z295,Z4899,Z295,Z295⟩,⟨(R u126 (R u94 Z1541 94) 126),Z5516,(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7389,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3654⟩,⟨⟨Z514,(R Z5005 u14 14),Z514,Z514⟩,⟨Z1731,(R Z5657 u100 100),Z1731,Z1731⟩,⟨(R (R Z2769 u118 118) u125 125),Z7781,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3873⟩,⟨⟨Z800,Z5269,Z800,Z800⟩,⟨(R u7 Z1981 7),Z5781,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u62 (R u57 Z2972 57) 62),Z4371⟩,⟨⟨(R u71 Z1169 71),Z5392,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2161 u46 46),(R Z6953 u82 82),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3424,Z4789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4825,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 Z1274 121),Z5414,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u108 Z2287 108),(R Z7054 u82 82),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3522⟩,⟨⟨(R u7 Z338 7),(R Z4942 u14 14),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1584,Z5566,Z1584,Z1584⟩,⟨(R u121 Z2551 121),(R (R (R Z7525 u28 28) u82 82) u92 92),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3739⟩,⟨⟨Z647,(R Z5037 u14 14),Z647,Z647⟩,⟨(R u107 Z1802 107),(R Z5690 u100 100),(R u107 Z1802 107),(R u107 Z1802 107)⟩,Z2859,(R Z4055 u14 14)⟩,⟨⟨Z881,Z5309,Z881,Z881⟩,⟨Z2032,Z5841,Z2032,Z2032⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4846 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1358,(R Z5449 u100 100),Z1358,Z1358⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7174 u75 75) u82 82),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3570⟩,⟨⟨(R u65 Z421 65),(R Z4964 u14 14),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1614,(R Z5596 u100 100),Z1614,Z1614⟩,⟨(R u116 Z2644 116),(R (R Z7646 u28 28) u92 92),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3784⟩,⟨⟨(R u7 Z714 7),(R Z5054 u14 14),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1900,(R Z5707 u100 100),Z1900,Z1900⟩,Z2888,(R Z4108 u14 14)⟩,⟨⟨Z1064,Z5346,Z1064,Z1064⟩,⟨Z2064,Z5868,Z2064,Z2064⟩,Z3319,Z4671⟩⟩,⟨⟨⟨(R Z268 u14 14),Z4878,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u94 Z1478 94),Z5496,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2437,(R Z7314 u82 82),Z2437,Z2437⟩,Z3617⟩,⟨⟨Z481,(R Z4989 u14 14),Z481,Z481⟩,⟨(R u65 Z1701 65),Z5636,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2719,(R (R Z7742 u28 28) u92 92),Z2719,Z2719⟩,Z3833⟩,⟨⟨Z775,Z5244,Z775,Z775⟩,⟨(R (R Z1948 u46 46) u54 54),Z5767,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z2947 57),Z4248⟩,⟨⟨(R (R (R Z1125 u82 82) u88 88) u118 118),Z5369,(R (R (R Z1125 u82 82) u88 88) u118 118),(R (R (R Z1125 u82 82) u88 88) u118 118)⟩,⟨(R u121 Z2115 121),Z6597,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3378,(R Z4745 u14 14)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4922 u14 14),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R Z5524 u100 100),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R u108 Z2487 108),(R (R Z7424 u28 28) u92 92),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3672⟩,⟨⟨Z546,(R Z5013 u14 14),Z546,Z546⟩,⟨Z1744,(R Z5661 u100 100),Z1744,Z1744⟩,Z2826,Z3877⟩,⟨⟨Z806,Z5273,Z806,Z806⟩,⟨(R u7 Z1990 7),Z5786,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3022 57),Z4411⟩,⟨⟨Z1184,Z5396,Z1184,Z1184⟩,⟨(R u108 Z2177 108),(R (R Z6972 u28 28) u92 92),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3443,Z4794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4831,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 Z1280 121),(R Z5419 u100 100),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2310,(R (R Z7084 u82 82) u88 88),Z2310,Z2310⟩,Z3530⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4947 u14 14),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1589,Z5576,Z1589,Z1589⟩,⟨(R (R Z2582 u52 52) u54 54),(R (R (R (R Z7578 u28 28) u83 83) u88 88) u92 92),(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,Z3756⟩,⟨⟨(R u94 Z681 94),(R Z5041 u14 14),(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1819,(R Z5695 u100 100),Z1819,Z1819⟩,Z2864,(R Z4060 u14 14)⟩,⟨⟨(R Z887 u20 20),Z5319,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z2041,Z5848,Z2041,Z2041⟩,(R (R Z3232 u61 61) u64 64),Z4516⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z4852,(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨(R (R Z1389 u83 83) u92 92),Z5454,(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2403,(R (R (R Z7192 u28 28) u75 75) u92 92),Z2403,Z2403⟩,Z3589⟩,⟨⟨(R Z436 u75 75),(R Z4969 u14 14),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5609,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2665 u83 83),Z7655,(R Z2665 u83 83),(R Z2665 u83 83)⟩,Z3803⟩,⟨⟨(R u7 Z722 7),Z5200,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1914,Z5716,Z1914,Z1914⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4115 u14 14)⟩,⟨⟨Z1073,Z5350,Z1073,Z1073⟩,⟨Z2076,Z6245,Z2076,Z2076⟩,Z3325,Z4727⟩⟩,⟨⟨⟨(R Z272 u14 14),Z4882,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1487,Z5502,Z1487,Z1487⟩,⟨Z2441,Z7340,Z2441,Z2441⟩,Z3632⟩,⟨⟨Z486,(R (R Z4994 u14 14) u100 100),Z486,Z486⟩,⟨Z1712,Z5642,Z1712,Z1712⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z7753 u28 28) u92 92),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3859⟩,⟨⟨(R Z780 u14 14),(R Z5250 u100 100),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1954,Z5772,Z1954,Z1954⟩,(R u121 Z2957 121),Z4300⟩,⟨⟨(R u7 Z1137 7),Z5375,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R (R Z6922 u28 28) u92 92),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3385,(R Z4749 u14 14)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4929 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1555,(R Z5528 u100 100),Z1555,Z1555⟩,⟨(R u57 Z2509 57),(R (R Z7447 u28 28) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3690⟩,⟨⟨(R u108 (R u68 Z590 68) 108),(R Z5017 u14 14),(R u108 (R u68 Z590 68) 108),(R u108 (R u68 Z590 68) 108)⟩,⟨Z1757,(R Z5667 u100 100),Z1757,Z1757⟩,Z2831,Z3881⟩,⟨⟨Z810,Z5286,Z810,Z810⟩,⟨(R u7 Z1997 7),Z5823,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3045 121),Z4416⟩,⟨⟨Z1202,Z5401,Z1202,Z1202⟩,⟨(R u108 (R u107 Z2220 107) 108),(R (R Z6992 u28 28) u92 92),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3469,Z4799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4811,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1239 57),Z5407,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R (R Z7000 u28 28) u92 92),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3500⟩,⟨⟨(R u71 Z330 71),(R Z4935 u14 14),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1563,Z5539,Z1563,Z1563⟩,⟨(R u121 Z2538 121),Z7480,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3710⟩,⟨⟨(R Z621 u14 14),(R Z5030 u14 14),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1762 u100 100),(R Z5682 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2843,Z3886⟩,⟨⟨(R u1 Z823 1),Z5291,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2016 71),Z5831,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z3057 121),Z4439⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4837,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5431 u100 100),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7128 u28 28) u92 92),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3547⟩,⟨⟨(R u71 Z369 71),(R Z4952 u14 14),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1598,Z5586,Z1598,Z1598⟩,⟨Z2613,(R (R (R Z7591 u28 28) u83 83) u92 92),Z2613,Z2613⟩,Z3763⟩,⟨⟨(R u94 Z692 94),(R Z5046 u14 14),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1874,(R Z5700 u100 100),Z1874,Z1874⟩,Z2872,(R Z4080 u14 14)⟩,⟨⟨Z1032,(R Z5328 u100 100),Z1032,Z1032⟩,⟨Z2049,Z5858,Z2049,Z2049⟩,Z3256,Z4624⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4862,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1464,Z5471,Z1464,Z1464⟩,⟨(R Z2427 u43 43),(R (R (R Z7251 u28 28) u75 75) u92 92),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3596⟩,⟨⟨(R Z461 u14 14),(R Z4978 u14 14),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u1 Z1672 1),Z5616,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R (R (R Z7691 u28 28) u88 88) u92 92),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,Z3824⟩,⟨⟨(R u71 Z740 71),(R Z5223 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1923,Z5748,Z1923,Z1923⟩,(R u57 Z2936 57),Z4200⟩,⟨⟨Z1079,(R Z5356 u100 100),Z1079,Z1079⟩,⟨(R Z2081 u100 100),Z6457,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3337,(R Z4737 u14 14)⟩⟩,⟨⟨⟨Z292,Z4891,Z292,Z292⟩,⟨(R u126 (R u94 Z1535 94) 126),Z5511,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2454,(R (R Z7356 u28 28) u92 92),Z2454,Z2454⟩,Z3647⟩,⟨⟨Z492,(R (R Z4999 u14 14) u100 100),Z492,Z492⟩,⟨Z1724,Z5652,Z1724,Z1724⟩,⟨Z2764,(R (R Z7762 u28 28) u92 92),Z2764,Z2764⟩,Z3864⟩,⟨⟨Z796,(R Z5257 u100 100),Z796,Z796⟩,⟨(R (R Z1975 u110 110) u118 118),Z5778,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u62 (R u57 Z2966 57) 62),Z4316⟩,⟨⟨(R u7 Z1146 7),Z5380,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2145,Z6937,Z2145,Z2145⟩,Z3413,Z4783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4816,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1268 121),Z5411,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u108 (R u107 Z2275 107) 108),Z7019,(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3517⟩,⟨⟨Z334,(R Z4939 u14 14),Z334,Z334⟩,⟨Z1579,Z5549,Z1579,Z1579⟩,⟨(R u121 Z2547 121),(R (R (R Z7522 u28 28) u82 82) u92 92),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3733⟩,⟨⟨Z641,(R Z5034 u14 14),Z641,Z641⟩,⟨(R Z1787 u43 43),(R Z5686 u100 100),(R Z1787 u43 43),(R Z1787 u43 43)⟩,Z2854,Z3983⟩,⟨⟨Z869,Z5303,Z869,Z869⟩,⟨(R u71 Z2022 71),Z5837,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),Z4467⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4842 u100 100),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R (R Z1338 u82 82) u92 92) u122 122),Z5441,(R (R (R Z1338 u82 82) u92 92) u122 122),(R (R (R Z1338 u82 82) u92 92) u122 122)⟩,⟨Z2339,(R (R Z7132 u28 28) u92 92),Z2339,Z2339⟩,Z3564⟩,⟨⟨(R u1 Z396 1),(R Z4959 u14 14),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1603,(R Z5591 u100 100),Z1603,Z1603⟩,⟨(R Z2635 u52 52),(R Z7597 u83 83),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3780⟩,⟨⟨(R u7 Z707 7),(R Z5051 u14 14),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1894,(R Z5704 u100 100),Z1894,Z1894⟩,Z2876,(R Z4096 u14 14)⟩,⟨⟨Z1049,(R Z5340 u100 100),Z1049,Z1049⟩,⟨Z2055,Z5862,Z2055,Z2055⟩,(R (R Z3260 u125 125) u128 128),Z4659⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4867,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5489,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2431,Z7295,Z2431,Z2431⟩,Z3614⟩,⟨⟨Z473,(R Z4985 u14 14),Z473,Z473⟩,⟨(R u65 Z1695 65),Z5630,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z7735 u28 28) u92 92),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,Z3829⟩,⟨⟨Z758,(R Z5235 u100 100),Z758,Z758⟩,⟨Z1931,Z5763,Z1931,Z1931⟩,(R u57 Z2941 57),Z4223⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z5360 u100 100),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u57 Z2091 57),(R (R Z6549 u28 28) u92 92),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3373,(R Z4741 u14 14)⟩⟩,⟨⟨⟨Z296,Z4900,Z296,Z296⟩,⟨(R u126 (R u94 Z1542 94) 126),Z5519,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7396,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3661⟩,⟨⟨(R Z515 u43 43),(R Z5006 u14 14),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1734,(R Z5658 u100 100),Z1734,Z1734⟩,⟨(R (R Z2770 u118 118) u125 125),Z7790,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3874⟩,⟨⟨Z801,Z5270,Z801,Z801⟩,⟨(R u7 Z1984 7),Z5782,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3018,(R Z4376 u100 100)⟩,⟨⟨(R u71 Z1171 71),Z5393,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2162 u44 44) u46 46),(R (R (R Z6961 u28 28) u83 83) u92 92),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3425,Z4791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4826 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 Z1276 121),Z5415,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R Z2294 u100 100) 108),Z7056,(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z3524⟩,⟨⟨(R u7 Z342 7),(R Z4944 u14 14),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1585,Z5567,Z1585,Z1585⟩,⟨Z2556,(R (R (R Z7526 u28 28) u82 82) u92 92),Z2556,Z2556⟩,Z3750⟩,⟨⟨Z649,(R Z5038 u14 14),Z649,Z649⟩,⟨(R u107 Z1805 107),(R Z5691 u100 100),(R u107 Z1805 107),(R u107 Z1805 107)⟩,Z2860,(R Z4056 u14 14)⟩,⟨⟨Z882,Z5310,Z882,Z882⟩,⟨Z2033,Z5842,Z2033,Z2033⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4847 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1363 u28 28),(R Z5451 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7176 u75 75),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3574⟩,⟨⟨(R u65 Z422 65),(R Z4965 u14 14),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5597 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2645 116),(R (R Z7647 u28 28) u92 92),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3787⟩,⟨⟨(R u7 Z716 7),(R Z5055 u14 14),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1902,Z5711,Z1902,Z1902⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4111 u14 14)⟩,⟨⟨Z1067,Z5347,Z1067,Z1067⟩,⟨Z2070,Z5869,Z2070,Z2070⟩,Z3321,Z4688⟩⟩,⟨⟨⟨(R Z269 u14 14),Z4879,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u94 Z1481 94),Z5497,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u107 Z2438 107),(R (R (R Z7322 u28 28) u83 83) u92 92),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3618⟩,⟨⟨Z482,(R Z4990 u14 14),Z482,Z482⟩,⟨(R u65 Z1703 65),Z5638,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,(R (R Z7743 u28 28) u92 92),Z2735,Z2735⟩,Z3839⟩,⟨⟨Z776,Z5245,Z776,Z776⟩,⟨(R (R Z1949 u46 46) u54 54),Z5768,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R (R u57 Z2948 57) u61 61),Z4251⟩,⟨⟨Z1129,Z5370,Z1129,Z1129⟩,⟨(R u121 Z2117 121),(R (R Z6891 u28 28) u92 92),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3380,(R Z4746 u14 14)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4923 u14 14),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u94 Z1547 94),(R Z5525 u100 100),(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u108 Z2498 108),(R (R Z7444 u28 28) u92 92),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3675⟩,⟨⟨Z547,(R Z5014 u14 14),Z547,Z547⟩,⟨Z1746,(R Z5664 u100 100),Z1746,Z1746⟩,Z2827,Z3878⟩,⟨⟨Z807,Z5275,Z807,Z807⟩,⟨(R u7 Z1992 7),Z5788,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3029 57),Z4412⟩,⟨⟨Z1191,Z5397,Z1191,Z1191⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R (R Z6982 u28 28) u88 88) u92 92),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3445,Z4796⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4832,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1282,Z5421,Z1282,Z1282⟩,⟨Z2313,(R (R (R Z7085 u28 28) u82 82) u92 92),Z2313,Z2313⟩,Z3531⟩,⟨⟨(R u71 Z362 71),(R Z4948 u14 14),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1592,Z5579,Z1592,Z1592⟩,⟨(R Z2585 u54 54),(R (R Z7582 u83 83) u88 88),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3757⟩,⟨⟨Z683,(R Z5042 u14 14),Z683,Z683⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5696 u100 100),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z2865,(R Z4064 u14 14)⟩,⟨⟨Z935,Z5322,Z935,Z935⟩,⟨Z2042,Z5850,Z2042,Z2042⟩,(R (R Z3233 u61 61) u64 64),Z4524⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z4853,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨(R (R (R Z1391 u75 75) u83 83) u92 92),Z5462,(R (R (R Z1391 u75 75) u83 83) u92 92),(R (R (R Z1391 u75 75) u83 83) u92 92)⟩,⟨Z2404,(R (R (R (R Z7217 u28 28) u75 75) u83 83) u92 92),Z2404,Z2404⟩,Z3591⟩,⟨⟨Z440,(R Z4971 u14 14),Z440,Z440⟩,⟨(R u94 Z1635 94),Z5611,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u116 Z2693 116),Z7659,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3805⟩,⟨⟨(R u7 Z723 7),Z5204,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1919,Z5730,Z1919,Z1919⟩,(R u116 Z2910 116),(R Z4116 u14 14)⟩,⟨⟨Z1074,Z5351,Z1074,Z1074⟩,⟨(R Z2077 u100 100),Z6281,(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3326,Z4732⟩⟩,⟨⟨⟨Z286,Z4883,Z286,Z286⟩,⟨Z1490,Z5504,Z1490,Z1490⟩,⟨Z2443,Z7342,Z2443,Z2443⟩,Z3641⟩,⟨⟨Z487,(R (R Z4995 u14 14) u100 100),Z487,Z487⟩,⟨Z1714,Z5645,Z1714,Z1714⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7754 u28 28) u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3860⟩,⟨⟨Z783,(R Z5251 u100 100),Z783,Z783⟩,⟨Z1957,Z5774,Z1957,Z1957⟩,(R u121 Z2961 121),Z4305⟩,⟨⟨(R u7 Z1139 7),Z5376,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6925,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3386,(R Z4750 u14 14)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4930 u14 14),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1557,(R Z5529 u100 100),Z1557,Z1557⟩,⟨(R u57 Z2512 57),(R (R Z7448 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3691⟩,⟨⟨Z599,(R Z5018 u14 14),Z599,Z599⟩,⟨Z1758,(R Z5668 u100 100),Z1758,Z1758⟩,Z2832,Z3882⟩,⟨⟨Z811,Z5287,Z811,Z811⟩,⟨(R u71 Z2007 71),Z5824,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 (R u107 Z3047 107) 121),Z4419⟩,⟨⟨(R Z1203 u20 20),Z5403,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R (R Z6993 u28 28) u92 92),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3470,Z4800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4812,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u57 Z1242 57),Z5408,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z7001,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3501⟩,⟨⟨(R u71 Z331 71),(R Z4936 u14 14),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1566,Z5540,Z1566,Z1566⟩,⟨(R u121 Z2541 121),(R (R (R (R Z7491 u28 28) u82 82) u83 83) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3712⟩,⟨⟨Z629,(R Z5031 u14 14),Z629,Z629⟩,⟨(R Z1764 u100 100),(R Z5683 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2850,(R Z3973 u14 14)⟩,⟨⟨(R u65 Z854 65),Z5292,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u71 Z2018 71),Z5833,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 (R u107 Z3058 107) 121),Z4443⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4838 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1312 u28 28),Z5433,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2332,(R (R Z7129 u28 28) u92 92),Z2332,Z2332⟩,Z3548⟩,⟨⟨Z387,(R Z4953 u14 14),Z387,Z387⟩,⟨Z1600,(R Z5587 u100 100),Z1600,Z1600⟩,⟨Z2630,(R (R (R Z7592 u28 28) u83 83) u92 92),Z2630,Z2630⟩,Z3775⟩,⟨⟨(R u94 Z695 94),(R Z5047 u14 14),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨Z1879,(R Z5701 u100 100),Z1879,Z1879⟩,Z2873,(R Z4083 u14 14)⟩,⟨⟨Z1038,Z5332,Z1038,Z1038⟩,⟨Z2052,Z5859,Z2052,Z2052⟩,Z3257,Z4639⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4863,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5472,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2428 107),(R (R (R Z7252 u28 28) u75 75) u92 92),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3606⟩,⟨⟨(R Z462 u14 14),(R (R Z4979 u14 14) u100 100),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u65 Z1689 65),Z5626,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R (R Z7692 u28 28) u88 88) u92 92),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,Z3826⟩,⟨⟨(R u71 Z745 71),Z5227,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1924,Z5750,Z1924,Z1924⟩,(R u57 Z2937 57),Z4203⟩,⟨⟨Z1082,(R Z5357 u100 100),Z1082,Z1082⟩,⟨(R Z2082 u100 100),Z6469,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3339,(R Z4738 u14 14)⟩⟩,⟨⟨⟨Z293,Z4892,Z293,Z293⟩,⟨(R u126 (R u94 Z1536 94) 126),Z5513,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2463,(R (R Z7357 u28 28) u92 92),Z2463,Z2463⟩,Z3649⟩,⟨⟨Z496,(R (R Z5000 u14 14) u100 100),Z496,Z496⟩,⟨Z1726,(R Z5653 u100 100),Z1726,Z1726⟩,⟨(R (R Z2766 u118 118) u125 125),Z7771,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3866⟩,⟨⟨Z797,Z5258,Z797,Z797⟩,⟨(R (R Z1976 u110 110) u118 118),Z5779,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u62 (R u57 Z2970 57) 62),Z4361⟩,⟨⟨(R u7 Z1148 7),Z5381,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2157 u44 44) u46 46),Z6941,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3415,(R Z4787 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4820,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u121 Z1270 121),Z5412,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u107 Z2278 107) 108),Z7028,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3519⟩,⟨⟨(R u7 Z336 7),(R (R Z4940 u14 14) u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1580,Z5550,Z1580,Z1580⟩,⟨(R u121 Z2548 121),(R (R (R Z7523 u28 28) u82 82) u92 92),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3735⟩,⟨⟨Z644,(R Z5035 u14 14),Z644,Z644⟩,⟨Z1788,(R Z5687 u100 100),Z1788,Z1788⟩,Z2855,Z4037⟩,⟨⟨Z871,Z5305,Z871,Z871⟩,⟨(R u71 Z2023 71),Z5838,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4473 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4843 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1341,(R Z5444 u100 100),Z1341,Z1341⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z7134 u28 28) u92 92),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3566⟩,⟨⟨(R u1 Z398 1),(R Z4962 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1605,(R Z5592 u100 100),Z1605,Z1605⟩,⟨(R u116 Z2640 116),(R (R (R Z7633 u28 28) u88 88) u92 92),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3782⟩,⟨⟨(R u7 Z710 7),(R Z5052 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1897,(R Z5705 u100 100),Z1897,Z1897⟩,Z2877,(R Z4100 u14 14)⟩,⟨⟨Z1053,Z5342,Z1053,Z1053⟩,⟨Z2058,Z5864,Z2058,Z2058⟩,(R (R Z3261 u125 125) u128 128),Z4663⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4876,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u94 Z1474 94),Z5492,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨(R u107 Z2433 107),(R (R Z7297 u28 28) u92 92),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3615⟩,⟨⟨Z476,(R Z4986 u14 14),Z476,Z476⟩,⟨(R u65 Z1698 65),Z5632,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z7736 u28 28) u92 92),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,Z3830⟩,⟨⟨Z764,Z5237,Z764,Z764⟩,⟨Z1937,Z5765,Z1937,Z1937⟩,(R u57 Z2945 57),Z4227⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z5361 u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u57 Z2093 57),(R (R Z6565 u28 28) u92 92),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3375,(R Z4743 u14 14)⟩⟩,⟨⟨⟨Z297,Z4901,Z297,Z297⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z5521 u100 100),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z7401 u28 28) u82 82) u92 92),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3663⟩,⟨⟨(R Z517 u43 43),(R Z5008 u14 14),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1735,(R Z5659 u100 100),Z1735,Z1735⟩,(R Z2771 u125 125),Z3875⟩,⟨⟨Z804,Z5271,Z804,Z804⟩,⟨(R u7 Z1986 7),Z5784,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z3019 57),Z4396⟩,⟨⟨(R u71 Z1175 71),Z5394,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 Z2164 108),(R Z6965 u83 83),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3427,Z4792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4828,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u121 Z1277 121),Z5416,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2295,(R (R Z7072 u28 28) u92 92),Z2295,Z2295⟩,Z3527⟩,⟨⟨(R u7 Z343 7),(R Z4945 u14 14),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1586,Z5570,Z1586,Z1586⟩,⟨Z2560,(R Z7531 u82 82),Z2560,Z2560⟩,Z3752⟩,⟨⟨Z651,(R Z5039 u14 14),Z651,Z651⟩,⟨(R u107 Z1808 107),(R Z5693 u100 100),(R u107 Z1808 107),(R u107 Z1808 107)⟩,Z2862,(R Z4057 u14 14)⟩,⟨⟨Z884,Z5312,Z884,Z884⟩,⟨Z2035,Z5845,Z2035,Z2035⟩,Z3211,(R Z4488 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4848 u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1364 u28 28),(R Z5452 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2347 u125 125),(R (R (R Z7178 u28 28) u75 75) u92 92),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3575⟩,⟨⟨(R u65 Z430 65),(R Z4966 u14 14),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5598,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2647 116),(R (R Z7649 u28 28) u92 92),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3789⟩,⟨⟨(R u7 Z719 7),(R Z5056 u14 14),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1903,Z5714,Z1903,Z1903⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4112 u14 14)⟩,⟨⟨Z1070,Z5348,Z1070,Z1070⟩,⟨Z2071,Z5871,Z2071,Z2071⟩,Z3322,Z4716⟩⟩,⟨⟨⟨Z270,Z4880,Z270,Z270⟩,⟨Z1484,Z5498,Z1484,Z1484⟩,⟨(R u107 Z2439 107),(R (R Z7333 u28 28) u92 92),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3619⟩,⟨⟨Z484,(R (R Z4991 u14 14) u100 100),Z484,Z484⟩,⟨(R u65 Z1704 65),Z5640,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7747 u28 28) u92 92),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3854⟩,⟨⟨Z777,(R Z5247 u100 100),Z777,Z777⟩,⟨(R (R Z1950 u46 46) u54 54),Z5769,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,(R u121 Z2955 121),Z4263⟩,⟨⟨(R u7 Z1132 7),Z5371,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),(R Z6919 u83 83),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3382,(R Z4747 u14 14)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z4924 u14 14),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1553,(R Z5526 u100 100),Z1553,Z1553⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z7445 u28 28) u92 92),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3677⟩,⟨⟨(R u68 Z583 68),(R Z5015 u14 14),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1755,(R Z5665 u100 100),Z1755,Z1755⟩,Z2828,Z3879⟩,⟨⟨Z808,Z5276,Z808,Z808⟩,⟨(R u7 Z1995 7),Z5817,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3031 57),Z4413⟩,⟨⟨Z1197,Z5398,Z1197,Z1197⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6987 u88 88),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3446,Z4797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4833,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1288,Z5425,Z1288,Z1288⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z7097 u28 28) u83 83) u92 92),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3534⟩,⟨⟨(R u71 Z364 71),(R Z4949 u14 14),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1594,Z5580,Z1594,Z1594⟩,⟨(R (R Z2586 u52 52) u54 54),(R (R (R Z7588 u28 28) u83 83) u92 92),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,Z3759⟩,⟨⟨(R u94 Z684 94),(R Z5043 u14 14),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R (R (R Z1843 u4 4) u44 44) u52 52),(R Z5697 u100 100),(R (R (R Z1843 u4 4) u44 44) u52 52),(R (R (R Z1843 u4 4) u44 44) u52 52)⟩,Z2866,(R Z4067 u14 14)⟩,⟨⟨(R Z938 u20 20),Z5323,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2044,Z5852,Z2044,Z2044⟩,(R (R Z3234 u61 61) u64 64),Z4528⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u100 100),Z4856,(R (R u68 (R Z189 u67 67) 68) u100 100),(R (R u68 (R Z189 u67 67) 68) u100 100)⟩,⟨(R (R (R Z1392 u75 75) u83 83) u92 92),Z5468,(R (R (R Z1392 u75 75) u83 83) u92 92),(R (R (R Z1392 u75 75) u83 83) u92 92)⟩,⟨Z2409,(R (R Z7242 u75 75) u88 88),Z2409,Z2409⟩,Z3593⟩,⟨⟨Z450,(R Z4972 u14 14),Z450,Z450⟩,⟨(R (R (R Z1657 u88 88) u92 92) u128 128),Z5612,(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R (R Z1657 u88 88) u92 92) u128 128)⟩,⟨(R u116 Z2694 116),(R (R (R Z7688 u28 28) u88 88) u92 92),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3806⟩,⟨⟨(R u7 Z725 7),Z5206,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1920,Z5736,Z1920,Z1920⟩,(R (R (R Z2928 u88 88) u118 118) u128 128),(R Z4120 u14 14)⟩,⟨⟨Z1075,(R Z5352 u100 100),Z1075,Z1075⟩,⟨(R Z2078 u100 100),Z6313,(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3331,(R Z4734 u14 14)⟩⟩,⟨⟨⟨Z288,Z4886,Z288,Z288⟩,⟨(R Z1499 u125 125),Z5506,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u107 Z2444 107),(R (R (R Z7343 u28 28) u88 88) u92 92),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3642⟩,⟨⟨Z488,(R (R Z4996 u14 14) u100 100),Z488,Z488⟩,⟨Z1718,Z5646,Z1718,Z1718⟩,⟨Z2757,(R (R Z7756 u28 28) u92 92),Z2757,Z2757⟩,Z3861⟩,⟨⟨Z788,(R Z5252 u100 100),Z788,Z788⟩,⟨(R (R Z1971 u110 110) u118 118),Z5775,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u121 Z2962 121),Z4307⟩,⟨⟨(R u7 Z1141 7),Z5377,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z6929,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3388,(R Z4772 u100 100)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z4932 u14 14),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1558,(R Z5530 u100 100),Z1558,Z1558⟩,⟨(R u57 Z2518 57),(R (R Z7452 u28 28) u92 92),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3696⟩,⟨⟨Z615,(R Z5019 u14 14),Z615,Z615⟩,⟨(R Z1759 u100 100),(R Z5669 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2836,Z3883⟩,⟨⟨(R u1 Z814 1),Z5288,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2010 71),Z5825,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3048 121),(R Z4421 u100 100)⟩,⟨⟨(R Z1205 u20 20),Z5404,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R (R Z6994 u28 28) u92 92),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3471,(R Z4801 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24607 ok24607)
