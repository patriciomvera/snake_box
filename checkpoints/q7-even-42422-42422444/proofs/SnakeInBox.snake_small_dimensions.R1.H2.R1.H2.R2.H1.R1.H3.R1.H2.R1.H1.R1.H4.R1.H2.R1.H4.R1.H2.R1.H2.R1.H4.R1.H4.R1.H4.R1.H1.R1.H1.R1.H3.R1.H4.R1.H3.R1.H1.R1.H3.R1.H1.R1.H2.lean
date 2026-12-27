import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s23025 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080973871060746312) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 819754094268170292) (lf 15235113123) (lf 15235113123)) (node (lf 1695947) (lf 122054918258696) (lf 1695947) (lf 1695947)) (lf 210015244697694)) (node (node (lf 1400971) (lf 1117024658043895920) (lf 1400971) (lf 1400971)) (node (lf 846773498580123812) (lf 7896107283534492270646) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1605780) (lf 855771900197208086) (lf 1605780) (lf 1605780)) (lf 3178801)) (node (node (lf 7748434236364146507923) (lf 1008889885857890328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103366241173652) (lf 7896107289032050409536) (lf 103366241173652) (lf 103366241173652)) (node (lf 123709957996704) (lf 12752027684) (lf 123709957996704) (lf 123709957996704)) (lf 3408255)) (node (node (lf 15944730714125) (lf 900805695837372444) (lf 15944730714125) (lf 15944730714125)) (node (lf 8338874188302428700867) (lf 8412724221582542372950) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 69826572574823) (lf 864790088797028363))) (node (node (node (lf 1597579) (lf 1117010364392734806) (lf 1597579) (lf 1597579)) (node (lf 125905692565637) (lf 8412580087702768582708) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731143) (lf 855766401967898636) (lf 7449731143) (lf 7449731143)) (lf 3318163)) (node (node (lf 385041) (lf 8486276976612030644248) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 1116992771199811638) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769431) (lf 891795195497594902) (lf 66526963769431) (lf 66526963769431)) (lf 3473723)) (node (node (lf 12147925125) (lf 1035911485635477528) (lf 12147925125) (lf 12147925125)) (node (lf 1107989974220161190) (lf 1080969471202115648) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6778806309) (lf 122057199960106) (lf 6778806309) (lf 6778806309)) (lf 963853892201398296)) (node (node (lf 846764701413228684) (lf 9150593952646429409308) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1630279) (lf 1080987063388209242) (lf 1630279) (lf 1630279)) (lf 62129856716849) (lf 1116991671687872523))) (node (node (node (lf 13221568645) (lf 9060728922) (lf 13221568645) (lf 13221568645)) (node (lf 11879637157) (lf 963869284760207412) (lf 11879637157) (lf 11879637157)) (node (lf 12396716465226540187664) (lf 7453232280287582666764) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 3326223)) (node (node (lf 1140957193) (lf 7379517368183718068248) (lf 1140957193) (lf 1140957193)) (node (lf 16174686383) (lf 963880277192015930) (lf 16174686383) (lf 16174686383)) (node (lf 745501) (lf 108861986488346) (lf 745501) (lf 745501)) (lf 3408215)) (node (node (lf 1253401) (lf 810733703289798684) (lf 1253401) (lf 1253401)) (node (lf 864795044384964764) (lf 8412679177889687191624) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 131407143526567) (lf 111063828348996) (lf 131407143526567) (lf 131407143526567)) (lf 810733704162213916)) (node (node (lf 53330676293657) (lf 819749696221659180) (lf 53330676293657) (lf 53330676293657)) (node (lf 7896134315035445444742) (lf 1026943868799320160) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1859795) (lf 109955995090955))) (node (node (node (lf 9739988966106397196292) (lf 1080989262411497479) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11745452195) (lf 8855473082258443518004) (lf 11745452195) (lf 11745452195)) (node (lf 132505178546321) (lf 891789697939456012) (lf 132505178546321) (lf 132505178546321)) (lf 3162407)) (node (node (lf 11879587985) (lf 9150449835259330035736) (lf 11879587985) (lf 11879587985)) (node (lf 3691405331) (lf 136347495645242) (lf 3691405331) (lf 3691405331)) (node (lf 123160269340878) (lf 792721501253402656) (lf 123160269340878) (lf 123160269340878)) (lf 3482023)) (node (node (lf 720660063086346376) (lf 1035913683047759900) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115557105825) (lf 8486529204579442917448) (lf 106115557105825) (lf 106115557105825)) (node (lf 8121016393) (lf 114361960693840) (lf 8121016393) (lf 8121016393)) (lf 1116978478823964700)) (node (node (lf 864779649611399312) (lf 9150548925446248644652) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 44535120437257) (lf 1117024657439916144) (lf 44535120437257) (lf 44535120437257)) (lf 16712130775) (lf 1026926274868150283)))) (node (node (node (node (lf 286739) (lf 117653784674315) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 8855256909476329340980) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027415693) (lf 7453367386077380771848) (lf 14027415693) (lf 14027415693)) (lf 17249018049)) (node (node (lf 9887652990688889487364) (lf 6641530511643681980440) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 846773498580074636) (lf 8486403093894271664182) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 48934106488855) (lf 7453223278585886048278) (lf 48934106488855) (lf 48934106488855)) (lf 3375413)) (node (node (lf 10182728842672787832836) (lf 83571340165144) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1499191) (lf 8486403099391829803072) (lf 1499191) (lf 1499191)) (node (lf 1859683) (lf 909831589339938852) (lf 1859683) (lf 1859683)) (lf 702645113813434392)) (node (node (lf 2214830093) (lf 8486466129995403804700) (lf 2214830093) (lf 2214830093)) (node (lf 13490495683) (lf 8486529212276024311894) (lf 13490495683) (lf 13490495683)) (lf 69826438291503) (lf 963869282075574283))) (node (node (node (lf 7158066364012550996100) (lf 123151745499143) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10846928735012479320070) (lf 8265042163909842763828) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14966989007) (lf 84671790792716) (lf 14966989007) (lf 14966989007)) (lf 3383707)) (node (node (lf 81605370723245044590002182) (lf 6715425574329711493144) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 9150593966940080570422) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882073) (lf 7674566195271317061658) (lf 66526426882073) (lf 66526426882073)) (lf 3375425)) (node (node (lf 47832447000599) (lf 8412490002516081475612) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653868811560468630) (lf 8855446067257749012544) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369781412) (lf 11811881008) (lf 15369781412) (lf 15369781412)) (lf 1026904286984699928)) (node (node (lf 2214846487) (lf 9150611967044938924060) (lf 2214846487) (lf 2214846487)) (node (lf 47834057990211) (lf 1080989262411497562) (lf 47834057990211) (lf 47834057990211)) (lf 140753663541456) (lf 100059450884107))) (node (node (node (lf 11074183301) (lf 1026943867054456843) (lf 11074183301) (lf 11074183301)) (node (lf 96768164659336) (lf 1080962874132348980) (lf 96768164659336) (lf 96768164659336)) (node (lf 16174948559) (lf 7453250294686092181516) (lf 16174948559) (lf 16174948559)) (lf 3227927)) (node (node (lf 3288473609) (lf 900803493190123544) (lf 3288473609) (lf 3288473609)) (node (lf 106114751766673) (lf 1080973869248479290) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332690034767) (lf 891817190159335450) (lf 53332690034767) (lf 53332690034767)) (lf 3211615)) (node (node (lf 18143619768329) (lf 819740900128636956) (lf 18143619768329) (lf 18143619768329)) (node (lf 12886466734) (lf 963880279876485192) (lf 12886466734) (lf 12886466734)) (node (lf 135805189808295) (lf 122059079008326) (lf 135805189808295) (lf 135805189808295)) (lf 864776894657298443)) (node (node (lf 87046201075363972919820312) (lf 1026915279751823404) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 8486466157489704943750) (lf 9150666047623862812768) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 2023543) (lf 123154631229498))) (node (node (node (lf 10268778629) (lf 1117018060974129252) (lf 10268778629) (lf 10268778629)) (node (lf 26941055131661) (lf 1080962875072053300) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107619411) (lf 7453205263087864905748) (lf 6107619411) (lf 6107619411)) (lf 3309863)) (node (node (lf 1812111379) (lf 8412616101106624823320) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 1080987063388209210) (lf 12282388643) (lf 12282388643)) (node (lf 6510338129) (lf 122056528871456) (lf 6510338129) (lf 6510338129)) (lf 3539315)) (node (node (lf 87971199090824) (lf 864776896402423836) (lf 87971199090824) (lf 87971199090824)) (node (lf 1153027620231151776) (lf 8855473093253559795784) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8121098313) (lf 891820484265033796) (lf 8121098313) (lf 8121098313)) (lf 963864887586111532)) (node (node (lf 1008911880453030032) (lf 1116987273641672748) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 48933703852041) (lf 7453151213295266594824) (lf 48933703852041) (lf 48933703852041)) (lf 16577650871) (lf 1116998268757737483)))) (node (node (node (node (lf 1106053) (lf 1026938371845161046) (lf 1106053) (lf 1106053)) (node (lf 15369281699) (lf 1026919677798334516) (lf 15369281699) (lf 15369281699)) (node (lf 114362766885004) (lf 7674737322161552801800) (lf 114362766885004) (lf 114362766885004)) (lf 1157561459784024256)) (node (node (lf 10537279629) (lf 8855139800492854706200) (lf 10537279629) (lf 10537279629)) (node (lf 7449485359) (lf 963870381855916086) (lf 7449485359) (lf 7449485359)) (node (lf 122609976631495) (lf 111060741341206) (lf 122609976631495) (lf 122609976631495)) (lf 3522869)) (node (node (lf 12147925139) (lf 9150593950447406153752) (lf 12147925139) (lf 12147925139)) (node (lf 11437512780695877238806) (lf 963875879414054976) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15369789635) (lf 122056931524646) (lf 15369789635) (lf 15369789635)) (lf 810731505138958360)) (node (node (lf 103914386186389) (lf 1026906483659063324) (lf 103914386186389) (lf 103914386186389)) (node (lf 1646789) (lf 8855473100950141190230) (lf 1646789) (lf 1646789)) (lf 16175194287) (lf 1026919680147488820))) (node (node (node (lf 4630585349) (lf 125353654517850) (lf 4630585349) (lf 4630585349)) (node (lf 11745419427) (lf 9150485879449511854132) (lf 11745419427) (lf 11745419427)) (node (lf 16040714443) (lf 693631314334793740) (lf 16040714443) (lf 16040714443)) (lf 3260681)) (node (node (lf 1695889) (lf 810731501850624024) (lf 1695889) (lf 1695889)) (node (lf 35737416605713) (lf 1026920779055136822) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526426767385) (lf 93468823470106) (lf 66526426767385) (lf 66526426767385)) (lf 3522881)) (node (node (lf 118207768879251) (lf 7379508363183486566428) (lf 118207768879251) (lf 118207768879251)) (node (lf 172627285327898) (lf 9150611986836148224064) (lf 172627285327898) (lf 172627285327898)) (node (lf 1892455) (lf 13154893892) (lf 1892455) (lf 1892455)) (lf 1080947482513244184)) (node (node (lf 6375596055) (lf 1035913684658733084) (lf 6375596055) (lf 6375596055)) (node (lf 113812943986883) (lf 1117019159478976602) (lf 113812943986883) (lf 113812943986883)) (lf 140753663295664) (lf 1008906378532012043))) (node (node (node (lf 188423) (lf 1080987065200279648) (lf 188423) (lf 188423)) (node (lf 11812520072) (lf 8486511179185817124916) (lf 11812520072) (lf 11812520072)) (node (lf 15101206729) (lf 12751831052) (lf 15101206729) (lf 15101206729)) (lf 3195163)) (node (node (lf 5436219409) (lf 1035911484024504344) (lf 5436219409) (lf 5436219409)) (node (lf 16174817457) (lf 1026938369496236090) (lf 16174817457) (lf 16174817457)) (node (lf 69825364451407) (lf 936833390794637338) (lf 69825364451407) (lf 69825364451407)) (lf 3424613)) (node (node (lf 48930482233365) (lf 8855256896282189807644) (lf 48930482233365) (lf 48930482233365)) (node (lf 21475369008) (lf 1080973869248626760) (lf 21475369008) (lf 21475369008)) (node (lf 1108012517094375590) (lf 130855440597066) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 85771235835932)) (node (node (lf 106113677893785) (lf 7896107278036934131756) (lf 106113677893785) (lf 106113677893785)) (node (lf 48933703852103) (lf 9150621013826612281444) (lf 48933703852103) (lf 48933703852103)) (lf 8121147447) (lf 131948912001035))) (node (node (node (lf 7379382255801213173892) (lf 1080990363466727526) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1351106279510458380) (lf 1026920777309962294) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1728659) (lf 111060607123476) (lf 1728659) (lf 1728659)) (lf 3244331)) (node (node (lf 10134659219) (lf 900803496814116888) (lf 10134659219) (lf 10134659219)) (node (lf 169328347856932) (lf 1117018059967332410) (lf 169328347856932) (lf 169328347856932)) (node (lf 53332689952801) (lf 7453376406470775062560) (lf 53332689952801) (lf 53332689952801)) (lf 3424633)) (node (node (lf 85232590831888008332066826) (lf 9150449837458353291292) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 1080973870188331080) (lf 4765294659) (lf 4765294659)) (node (lf 16040681643) (lf 1071971067906162768) (lf 16040681643) (lf 16040681643)) (lf 1080958476085461003)) (node (node (lf 11208532131) (lf 9150611975841031946284) (lf 11208532131) (lf 11208532131)) (node (lf 110514274869385) (lf 855768600722751496) (lf 110514274869385) (lf 110514274869385)) (lf 17181909238) (lf 963880280480464968)))) (node (node (node (node (lf 1138823) (lf 1035945568885194763) (lf 1138823) (lf 1138823)) (node (lf 15369347237) (lf 98964502691892) (lf 15369347237) (lf 15369347237)) (node (lf 1695823) (lf 999873890375893000) (lf 1695823) (lf 1695823)) (lf 3227907)) (node (node (lf 11611119757) (lf 7379472332187444281368) (lf 11611119757) (lf 11611119757)) (node (lf 11879702699) (lf 1008906378532306998) (lf 11879702699) (lf 11879702699)) (node (lf 1108007568553951382) (lf 891817189890899990) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3522871)) (node (node (lf 10268876933) (lf 9150611964845915668504) (lf 10268876933) (lf 10268876933)) (node (lf 105015642742935) (lf 9150548936441364922432) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504007331) (lf 792726998811541546) (lf 15504007331) (lf 15504007331)) (lf 864774695634010123)) (node (node (lf 103914654638221) (lf 85770363420700) (lf 103914654638221) (lf 103914654638221)) (node (lf 13490495621) (lf 1080981566769725526) (lf 13490495621) (lf 13490495621)) (lf 1080995317645164718) (lf 1035926877187244043))) (node (node (node (lf 2483200005) (lf 131950724382810) (lf 2483200005) (lf 2483200005)) (node (lf 15503581351) (lf 8412679166894570913844) (lf 15503581351) (lf 15503581351)) (node (lf 1712209) (lf 855774098549407756) (lf 1712209) (lf 1712209)) (lf 3162383)) (node (node (lf 1695879) (lf 8855247886883911794712) (lf 1695879) (lf 1695879)) (node (lf 11216124826914795126800) (lf 900825483422728250) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232909905947) (lf 855780696558796826) (lf 52232909905947) (lf 52232909905947)) (lf 3293511)) (node (node (lf 963853893275631750) (lf 8412526031313100505116) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12953559197) (lf 9150666030031676768320) (lf 12953559197) (lf 12953559197)) (node (lf 7986798663) (lf 1556568) (lf 7986798663) (lf 7986798663)) (lf 1116976279532273688)) (node (node (lf 53328528777241) (lf 810742496966901804) (lf 53328528777241) (lf 53328528777241)) (node (lf 127007486189767) (lf 136347898544218) (lf 127007486189767) (lf 127007486189767)) (lf 1666396739890462770) (lf 1116992772206690358))) (node (node (node (lf 1237127) (lf 123153758814219) (lf 1237127) (lf 1237127)) (node (lf 32438613270563) (lf 8486529193584326639668) (lf 32438613270563) (lf 32438613270563)) (node (lf 15101206673) (lf 891817189219811340) (lf 15101206673) (lf 15101206673)) (lf 3211553)) (node (node (lf 14026940557) (lf 7379562404179991855128) (lf 14026940557) (lf 14026940557)) (node (lf 3691421747) (lf 123151745499194) (lf 3691421747) (lf 3691421747)) (node (lf 123710025162959) (lf 7453223284083444187168) (lf 123710025162959) (lf 123710025162959)) (lf 3244399)) (node (node (lf 84122774184073) (lf 963856087936090140) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115691421857) (lf 8486511190180933402696) (lf 106115691421857) (lf 106115691421857)) (node (lf 8121016421) (lf 130856782774366) (lf 8121016421) (lf 8121016421)) (lf 1035913683047514123)) (node (node (lf 123708011454621) (lf 900814491930394668) (lf 123708011454621) (lf 123708011454621)) (node (lf 48933166964745) (lf 1117018060370149476) (lf 48933166964745) (lf 48933166964745)) (lf 7986798679) (lf 900825487650652224))) (node (node (node (lf 352267) (lf 1117019160754192486) (lf 352267) (lf 352267)) (node (lf 95119232770189) (lf 864791190053584950) (lf 95119232770189) (lf 95119232770189)) (node (lf 1720516) (lf 8781559987581718446100) (lf 1720516) (lf 1720516)) (lf 3375405)) (node (node (lf 10403111059) (lf 8486466127796380549144) (lf 10403111059) (lf 10403111059)) (node (lf 103915996995733) (lf 126452293746746) (lf 103915996995733) (lf 103915996995733)) (node (lf 123710025113761) (lf 855777398694952996) (lf 123710025113761) (lf 123710025113761)) (lf 3219847)) (node (node (lf 1286173) (lf 8412616103305648078876) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 1035945568885227606) (lf 14161584323) (lf 14161584323)) (lf 15973564586) (lf 94566456066059)) (node (node (lf 11476983971) (lf 9150666019036560490540) (lf 11476983971) (lf 11476983971)) (node (lf 936859236700815496) (lf 12751798280) (lf 936859236700815496) (lf 936859236700815496)) (lf 2105533) (lf 1026930675532202056))))) (node (node (node (node (node (lf 286725) (lf 1117002667811340360) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 8264961099116549947444) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1663171) (lf 909831587460890632) (lf 1663171) (lf 1663171)) (lf 210015244632158)) (node (node (lf 1663115) (lf 1117024658312331376) (lf 1663115) (lf 1663115)) (node (lf 792728653582860428) (lf 900819987072614454) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1761367) (lf 7453205264187376533526) (lf 1761367) (lf 1761367)) (lf 3211569)) (node (node (lf 1220629) (lf 1026904284635807768) (lf 1220629) (lf 1220629)) (node (lf 99517749035156) (lf 900825484630753344) (lf 99517749035156) (lf 99517749035156)) (node (lf 140752589668512) (lf 111061680865316) (lf 140752589668512) (lf 140752589668512)) (lf 3441023)) (node (node (lf 1946378261) (lf 963856088204754972) (lf 1946378261) (lf 1946378261)) (node (lf 1613893) (lf 8486511197877514797142) (lf 1613893) (lf 1613893)) (lf 62129856897103) (lf 900818890580885556))) (node (node (node (lf 1335443) (lf 117656804900950) (lf 1335443) (lf 1335443)) (node (lf 8412526040113556504708) (lf 8486367063997741006900) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449862223) (lf 6125012663782550487052) (lf 7449862223) (lf 7449862223)) (lf 3350935)) (node (node (lf 385035) (lf 8855211858086892765208) (lf 385035) (lf 385035)) (node (lf 12819226795) (lf 100064014581814) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348761) (lf 936831191771381782) (lf 53332287348761) (lf 53332287348761)) (lf 3506491)) (node (node (lf 6641530511650192507012) (lf 9150666008041444212760) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1107989974220161174) (lf 1116998268757950528) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1603336999258325028) (lf 104465013866538) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 83571944144920)) (node (node (lf 846763051944411276) (lf 1008892086894460956) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 47833655337027) (lf 1117015860944044122) (lf 47833655337027) (lf 47833655337027)) (lf 7583965233) (lf 1116991672963498036))) (node (node (node (lf 10000375941) (lf 8456454155) (lf 10000375941) (lf 10000375941)) (node (lf 11208532105) (lf 1008905279020679220) (lf 11208532105) (lf 11208532105)) (node (lf 12396716473473078722576) (lf 93467883945996) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 3195157)) (node (node (lf 2214731789) (lf 819738701105381400) (lf 2214731789) (lf 2214731789)) (node (lf 12953460909) (lf 109957203165242) (lf 12953460909) (lf 12953460909)) (node (lf 794653) (lf 111061009776666) (lf 794653) (lf 794653)) (lf 3490135)) (node (node (lf 18143619768341) (lf 819740897981153308) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691372719) (lf 8486466154184659615816) (lf 106115691372719) (lf 106115691372719)) (node (lf 127008828350631) (lf 13154058308) (lf 127008828350631) (lf 127008828350631)) (lf 819740903416971292)) (node (node (lf 53330676293649) (lf 8412535047308448284716) (lf 53330676293649) (lf 53330676293649)) (node (lf 8486430125394151096454) (lf 8855473106447699329120) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1859763) (lf 117653516009483))) (node (node (node (lf 9740205138888510980100) (lf 1080989263955099748) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 783720904639398026) (lf 9150620987438333214772) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 132506252353681) (lf 999876089399148556) (lf 132506252353681) (lf 132506252353681)) (lf 3211559)) (node (node (lf 14027071633) (lf 7896107267041817853976) (lf 14027071633) (lf 14027071633)) (node (lf 12282405043) (lf 8456454202) (lf 12282405043) (lf 12282405043)) (node (lf 14967029966) (lf 12751994912) (lf 14967029966) (lf 14967029966)) (lf 3359091)) (node (node (lf 87971199107220) (lf 1080949679992553500) (lf 87971199107220) (lf 87971199107220)) (node (lf 141300197630113) (lf 8855464086054305038408) (lf 141300197630113) (lf 141300197630113)) (node (lf 8121098341) (lf 999913479236993104) (lf 8121098341) (lf 8121098341)) (lf 85770362912779)) (node (node (lf 1008894837687255184) (lf 1008900880974168108) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 5973286981) (lf 855760904141242376) (lf 5973286981) (lf 5973286981)) (lf 16712130743) (lf 1035933476740448320)))) (node (node (node (node (lf 548883) (lf 117657073041494) (lf 548883) (lf 548883)) (node (lf 10773348923200854310916) (lf 900818886352912436) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624713357) (lf 7674728314962298044424) (lf 13624713357) (lf 13624713357)) (lf 17248952545)) (node (node (lf 9887652997286160605194) (lf 7379400274593406222360) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1433647) (lf 8855337975369133785142) (lf 1433647) (lf 1433647)) (node (lf 52232641372183) (lf 12751912982) (lf 52232641372183) (lf 52232641372183)) (lf 3391797)) (node (node (lf 10268876947) (lf 8412724187497681911832) (lf 10268876947) (lf 10268876947)) (node (lf 1396146124410372118) (lf 8855337980866691924032) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 6913040483) (lf 12752044070) (lf 6913040483) (lf 6913040483)) (lf 702645114081869848)) (node (node (lf 1946329101) (lf 8855401011470265925660) (lf 1946329101) (lf 1946329101)) (node (lf 1614019) (lf 8855464093750886432854) (lf 1614019) (lf 1614019)) (lf 13503521126143398363182) (lf 98962086723595))) (node (node (node (lf 872488965) (lf 123151745499147) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 8412616116499787612212) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040730831) (lf 855768600991186956) (lf 16040730831) (lf 16040730831)) (lf 3178761)) (node (node (lf 1187979) (lf 810731499703140376) (lf 1187979) (lf 1187979)) (node (lf 16040583343) (lf 1008906380545622070) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769417) (lf 720660608680460314) (lf 66526963769417) (lf 66526963769417)) (lf 3408193)) (node (node (lf 84022336846697872777953286) (lf 9150359765465805717532) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 32439015923739) (lf 9150593972437638709312) (lf 32439015923739) (lf 32439015923739)) (node (lf 125909249589412) (lf 122057602613296) (lf 125909249589412) (lf 125909249589412)) (lf 1026904284635267083)) (node (node (lf 6375612447) (lf 1026906485403975708) (lf 6375612447) (lf 6375612447)) (node (lf 56630687948871) (lf 1117018059967332442) (lf 56630687948871) (lf 56630687948871)) (lf 140753663541424) (lf 864791188308672523))) (node (node (node (lf 13221666949) (lf 1026943869671735392) (lf 13221666949) (lf 13221666949)) (node (lf 11812520100) (lf 1116991671688183860) (lf 11812520100) (lf 11812520100)) (node (lf 123709085573321) (lf 765688908372852748) (lf 123709085573321) (lf 123709085573321)) (lf 3277079)) (node (node (lf 5435957257) (lf 963853888912834584) (lf 5435957257) (lf 5435957257)) (node (lf 132504104607917) (lf 1117002666804314170) (lf 132504104607917) (lf 132504104607917)) (node (lf 69825498701915) (lf 104463940124698) (lf 69825498701915) (lf 69825498701915)) (lf 3244383)) (node (node (lf 48930482233367) (lf 8264961085922410414108) (lf 48930482233367) (lf 48930482233367)) (node (lf 105565935550638) (lf 1008916274136957000) (lf 105565935550638) (lf 105565935550638)) (node (lf 1108016365720846534) (lf 114362765934666) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 963856087935844363)) (node (node (lf 87046201075363972919787536) (lf 1116987273641410604) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1646665) (lf 1080987064327864416) (lf 1646665) (lf 1646665)) (lf 8523817079) (lf 125351036928007))) (node (node (node (lf 13490004101) (lf 1117018059967332363) (lf 13490004101) (lf 13490004101)) (node (lf 24741897609229) (lf 900819985864540214) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151171) (lf 7674566191972782178324) (lf 5839151171) (lf 5839151171)) (lf 3326247)) (node (node (lf 1812127763) (lf 8486403077401597247512) (lf 1812127763) (lf 1812127763)) (node (lf 12282388627) (lf 1117015860944044090) (lf 12282388627) (lf 12282388627)) (node (lf 6510338081) (lf 936853186835775520) (lf 6510338081) (lf 6510338081)) (lf 3252619)) (node (node (lf 1269787) (lf 8265006121918684200988) (lf 1269787) (lf 1269787)) (node (lf 1153027620231053472) (lf 9150620998433449492552) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1621357445350457416) (lf 936856480538820676) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 94564040146955)) (node (node (lf 2617548835) (lf 9150593961442522431532) (lf 2617548835) (lf 2617548835)) (node (lf 5436416009) (lf 82472499068936) (lf 5436416009) (lf 5436416009)) (lf 2039929) (lf 1116998270033264704)))) (node (node (node (node (lf 1138821) (lf 1026938369496236043) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 1035926877187293236) (lf 125905692565667) (lf 125905692565667)) (node (lf 13960298636) (lf 891787498916200456) (lf 13960298636) (lf 13960298636)) (lf 3187075)) (node (node (lf 11611021453) (lf 9150287705672744402968) (lf 11611021453) (lf 11611021453)) (node (lf 3154468903) (lf 8412679167994082541622) (lf 3154468903) (lf 3154468903)) (node (lf 122609976631447) (lf 10067050518) (lf 122609976631447) (lf 122609976631447)) (lf 3359031)) (node (node (lf 86321931657349) (lf 1008889887871205400) (lf 86321931657349) (lf 86321931657349)) (node (lf 1396180759362191382) (lf 8412679173491640680512) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 15369789603) (lf 891817190964641830) (lf 15369789603) (lf 15369789603)) (lf 819738704125280280)) (node (node (lf 103914386186381) (lf 1035913683048022044) (lf 103914386186381) (lf 103914386186381)) (node (lf 15369576645) (lf 9150621006130030886998) (lf 15369576645) (lf 15369576645)) (lf 132507192058031) (lf 1026919677798285323))) (node (node (node (lf 1409392645) (lf 126450683035659) (lf 1409392645) (lf 1409392645)) (node (lf 12282290339) (lf 900818889976905780) (lf 12282290339) (lf 12282290339)) (node (lf 14966972615) (lf 8191048000041778364428) (lf 14966972615) (lf 14966972615)) (lf 3195149)) (node (node (lf 1433739) (lf 8264952076524132401176) (lf 1433739) (lf 1433739)) (node (lf 62126769446957) (lf 8855473083357955145782) (lf 62126769446957) (lf 62126769446957)) (node (lf 6376087635) (lf 7674611231267590848538) (lf 6376087635) (lf 6376087635)) (lf 3547567)) (node (node (lf 118209782161559) (lf 7896017197248293535772) (lf 118209782161559) (lf 118209782161559)) (node (lf 1414162721943142426) (lf 1026926276613275712) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6913024071) (lf 13289111622) (lf 6913024071) (lf 6913024071)) (lf 1080947480969019403)) (node (node (lf 1318945) (lf 9150666010240467468316) (lf 1318945) (lf 1318945)) (node (lf 118210990497987) (lf 126452293746778) (lf 118210990497987) (lf 118210990497987)) (lf 974899) (lf 1026920777309929483))) (node (node (node (lf 319495) (lf 1117015860944044043) (lf 319495) (lf 319495)) (node (lf 11812503688) (lf 8855446060660679245876) (lf 11812503688) (lf 11812503688)) (node (lf 16174948553) (lf 111060070252556) (lf 16174948553) (lf 16174948553)) (lf 3244315)) (node (node (lf 9731940489) (lf 1080947480969297944) (lf 9731940489) (lf 9731940489)) (node (lf 16174686353) (lf 1035945568885194810) (lf 16174686353) (lf 16174686353)) (node (lf 69825364418639) (lf 8191291202118238208026) (lf 69825364418639) (lf 69825364418639)) (lf 3457381)) (node (node (lf 48929945329673) (lf 9150404801462079504412) (lf 48929945329673) (lf 48929945329673)) (node (lf 21475368992) (lf 1117002666804461640) (lf 21475368992) (lf 21475368992)) (node (lf 1108016365720617126) (lf 13959364688) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1008892084880637963)) (node (node (lf 123705863938201) (lf 900814489514475564) (lf 123705863938201) (lf 123705863938201)) (node (lf 5436416071) (lf 1035953267077333092) (lf 5436416071) (lf 5436416071)) (lf 8523800679) (lf 136347495383051))) (node (node (node (lf 1138699) (lf 1080990363735162982) (lf 1138699) (lf 1138699)) (node (lf 1351104630041640972) (lf 1080963973643714614) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14430134467) (lf 9932832788) (lf 14430134467) (lf 14430134467)) (lf 3260715)) (node (node (lf 10403094675) (lf 963853889181499416) (lf 10403094675) (lf 10403094675)) (node (lf 169328347856916) (lf 125352782102586) (lf 169328347856916) (lf 169328347856916)) (node (lf 6510288929) (lf 7674755349754201849888) (lf 6510288929) (lf 6510288929)) (lf 3449251)) (node (node (lf 10470252682) (lf 7896107269240841109532) (lf 10470252682) (lf 10470252682)) (node (lf 5033746499) (lf 1117002667207360584) (lf 5033746499) (lf 5033746499)) (lf 15235375275) (lf 1080958477897957420)) (node (node (lf 11476967587) (lf 1026915281496997932) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614601) (lf 87970057289736) (lf 114912455614601) (lf 114912455614601)) (lf 17181909238) (lf 109960491647048)))) (node (node (node (node (lf 1204359) (lf 1080981567373705302) (lf 1204359) (lf 1204359)) (node (lf 12148056197) (lf 7379562419573154644020) (lf 12148056197) (lf 12148056197)) (node (lf 6376005711) (lf 81373255860236) (lf 6376005711) (lf 6376005711)) (lf 3252619)) (node (node (lf 6346382602072256233604) (lf 7895981166252251250712) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 1026920777310224438) (lf 11879702695) (lf 11879702695)) (node (lf 1108003719927611542) (lf 104463671689238) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3359035)) (node (node (lf 12147957909) (lf 1026904286380720152) (lf 12147957909) (lf 12147957909)) (node (lf 135802505322663) (lf 1008911876090445888) (lf 135802505322663) (lf 135802505322663)) (node (lf 1859779) (lf 12752076842) (lf 1859779) (lf 1859779)) (lf 900803493189844999)) (node (node (lf 103914386137229) (lf 8412724189696705167388) (lf 103914386137229) (lf 103914386137229)) (node (lf 1876165) (lf 1117010363788755030) (lf 1876165) (lf 1876165)) (lf 1974385) (lf 1080962874132037643))) (node (node (node (lf 9463472261) (lf 136348502523994) (lf 9463472261) (lf 9463472261)) (node (lf 15503646887) (lf 8486466143189543338036) (lf 15503646887) (lf 15503646887)) (node (lf 62127843434569) (lf 7453223273088327909388) (lf 62127843434569) (lf 62127843434569)) (lf 3211535)) (node (node (lf 1695919) (lf 9150395792063801491480) (lf 1695919) (lf 1695919)) (node (lf 11879702701) (lf 105559156588602) (lf 11879702701) (lf 11879702701)) (node (lf 50033349713947) (lf 792718202718519322) (lf 50033349713947) (lf 50033349713947)) (lf 3178833)) (node (node (lf 7896026202252887867526) (lf 8486313007608072929308) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685058221) (lf 1116998269160849472) (lf 12685058221) (lf 12685058221)) (node (lf 6912794663) (lf 14899724382) (lf 6912794663) (lf 6912794663)) (lf 1116976279800709144)) (node (node (lf 35736342732817) (lf 8264952087519248678956) (lf 35736342732817) (lf 35736342732817)) (node (lf 127008023060679) (lf 8486529217773582450784) (lf 127008023060679) (lf 127008023060679)) (lf 2023651) (lf 1116992772475125814))) (node (node (node (lf 1368199) (lf 123154631475296) (lf 1368199) (lf 1368199)) (node (lf 10994466657705893576714) (lf 8855464075059188760628) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16174948497) (lf 909831587729326092) (lf 16174948497) (lf 16174948497)) (lf 3244321)) (node (node (lf 10805715081) (lf 864774697379168280) (lf 10805715081) (lf 10805715081)) (node (lf 3959857203) (lf 125351037190202) (lf 3959857203) (lf 3959857203)) (node (lf 123160269340878) (lf 855777398426517536) (lf 123160269340878) (lf 123160269340878)) (lf 3285391)) (node (node (lf 88520954929289) (lf 85767947239452) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115691323553) (lf 8855446071655795523656) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040457) (lf 108864402554950) (lf 6913040457) (lf 6913040457)) (lf 1080949679992307723)) (node (node (lf 123705863905425) (lf 963864884297777196) (lf 123705863905425) (lf 123705863905425)) (node (lf 4899528713) (lf 9150666050922397696102) (lf 4899528713) (lf 4899528713)) (lf 7986798647) (lf 963875882433953856))) (node (node (node (lf 614411) (lf 126452897923174) (lf 614411) (lf 614411)) (node (lf 97318390243469) (lf 8412580088802280210486) (lf 97318390243469) (lf 97318390243469)) (node (lf 1720468) (lf 84672461881366) (lf 1720468) (lf 1720468)) (lf 3391789)) (node (node (lf 14161207443) (lf 8855401009271242670104) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 1117024657037197370) (lf 99517816152213) (lf 99517816152213)) (node (lf 141302345490593) (lf 765702102512386084) (lf 141302345490593) (lf 141302345490593)) (lf 3416479)) (node (node (lf 18143888236565) (lf 8486403079600620503068) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 1080981565830021206) (lf 15235326147) (lf 15235326147)) (lf 15168258218) (lf 819754097288069172)) (node (node (lf 12013854883) (lf 1080958477025542188) (lf 12013854883) (lf 12013854883)) (node (lf 110514207752328) (lf 108860778528776) (lf 110514207752328) (lf 110514207752328)) (lf 2097340) (lf 1035937874518523976))))) (node (node (node (node (node (lf 548869) (lf 1117002668079775816) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 8412535051706494795828) (lf 1351717) (lf 1351717)) (node (lf 13893198019) (lf 999903580008464392) (lf 13893198019) (lf 13893198019)) (lf 17249018097)) (node (node (lf 80999653353768227677749252) (lf 131949851967499) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 846773498580123788) (lf 8265042165009354391606) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 52232775721031) (lf 7674566193072293806102) (lf 52232775721031) (lf 52232775721031)) (lf 3244337)) (node (node (lf 29138736029715) (lf 1080947480969560088) (lf 29138736029715) (lf 29138736029715)) (node (lf 846776247694688404) (lf 8265042170506912530496) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1153045214564843680) (lf 11006574628) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3506559)) (node (node (lf 1946378253) (lf 8265105201110486532124) (lf 1946378253) (lf 1946378253)) (node (lf 1459205866317692932) (lf 8855446079352376918102) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 69826572574767) (lf 900818886352863243))) (node (node (node (lf 1597587) (lf 117656200593419) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 7896107282434980642868) (lf 1368103) (lf 1368103)) (node (lf 14027448523) (lf 6272586616372495335436) (lf 14027448523) (lf 14027448523)) (lf 3449251)) (node (node (lf 647179) (lf 9150359763266782461976) (lf 647179) (lf 647179)) (node (lf 16040452267) (lf 8412724203990356328502) (lf 16040452267) (lf 16040452267)) (node (lf 66526426882121) (lf 999881586957287446) (lf 66526426882121) (lf 66526426882121)) (lf 3522875)) (node (node (lf 1237015) (lf 1080947481909264408) (lf 1237015) (lf 1237015)) (node (lf 1107986125593821334) (lf 8412724209487914467392) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 125909316706469) (lf 12752126000) (lf 125909316706469) (lf 125909316706469)) (lf 83572212580376)) (node (node (lf 846764701413179532) (lf 8486529180390187106332) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 47834058006599) (lf 123153758814298) (lf 47834058006599) (lf 47834058006599)) (lf 141303419363537) (lf 98964502642699))) (node (node (node (lf 11074117765) (lf 9329164378) (lf 11074117765) (lf 11074117765)) (node (lf 11879637129) (lf 1026919677798596660) (lf 11879637129) (lf 11879637129)) (node (lf 14027448521) (lf 855777397084340236) (lf 14027448521) (lf 14027448521)) (lf 3227925)) (node (node (lf 3288473613) (lf 8412535036313332006936) (lf 3288473613) (lf 3288473613)) (node (lf 11879686289) (lf 1008916274136809530) (lf 11879686289) (lf 11879686289)) (node (lf 1826911) (lf 10335485978) (lf 1826911) (lf 1826911)) (lf 3391835)) (node (node (lf 13745439023113) (lf 7379517370382741323804) (lf 13745439023113) (lf 13745439023113)) (node (lf 105565935550638) (lf 8855401035659521736776) (lf 105565935550638) (lf 105565935550638)) (node (lf 135805726941351) (lf 111063962566726) (lf 135805726941351) (lf 135805726941351)) (lf 85765799510027)) (node (node (lf 87045020344130017658339344) (lf 8855256905078282829868) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8486466154191170060422) (lf 9150621011627589025888) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1728691) (lf 6040272907))) (node (node (node (lf 9740205143287027277830) (lf 1080989262411497483) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1417261) (lf 1035926878798266420) (lf 1417261) (lf 1417261)) (node (lf 8855446076609906933904) (lf 82473304375316) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3227943)) (node (node (lf 14027202705) (lf 900803494398197784) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 1026943867054456890) (lf 12148170915) (lf 12148170915)) (node (lf 1843297) (lf 111061412429856) (lf 1843297) (lf 1843297)) (lf 3391859)) (node (node (lf 84122707067016) (lf 85770363158556) (lf 84122707067016) (lf 84122707067016)) (node (lf 869299194305052832) (lf 9150611991234194735176) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7584129097) (lf 122058542137432) (lf 7584129097) (lf 7584129097)) (lf 810742494416699403)) (node (node (lf 1008911880453062808) (lf 1026915279752085548) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 4899512329) (lf 7453115184498247565320) (lf 4899512329) (lf 4899512329)) (lf 16577781975) (lf 1080969471201902603)))) (node (node (node (node (lf 548899) (lf 1008923970718318603) (lf 548899) (lf 548899)) (node (lf 11611185315) (lf 98962086772788) (lf 11611185315) (lf 11611185315)) (node (lf 14027366541) (lf 882780299661443080) (lf 14027366541) (lf 14027366541)) (lf 17248952513)) (node (node (lf 9731940485) (lf 702645110793535512) (lf 9731940485) (lf 9731940485)) (node (lf 3288719403) (lf 9150485880549023481910) (lf 3288719403) (lf 3288719403)) (node (lf 103367511432038939215151174) (lf 107762206408726) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3424565)) (node (node (lf 99516339626131) (lf 8486511163792654336024) (lf 99516339626131) (lf 99516339626131)) (node (lf 1396180759362289702) (lf 9150485886046581620800) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 15504023779) (lf 111061815083046) (lf 15504023779) (lf 15504023779)) (lf 774702701744422923)) (node (node (lf 88521223397517) (lf 9150548916650155622428) (lf 88521223397517) (lf 88521223397517)) (node (lf 15369543875) (lf 9150611998930776129622) (lf 15369543875) (lf 15369543875)) (lf 16175194343) (lf 98965375369268))) (node (node (node (lf 1409359877) (lf 123154631229530) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912193109417990) (lf 8486403092794760036404) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13893198023) (lf 7453178237092054122508) (lf 13893198023) (lf 13893198023)) (lf 3211529)) (node (node (lf 1187975) (lf 7379508360984463310872) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 8855464076158700388406) (lf 1450033) (lf 1450033)) (node (lf 53332287234073) (lf 855774099488931866) (lf 53332287234073) (lf 53332287234073)) (lf 3440961)) (node (node (lf 84023517438318590189256710) (lf 6715425576528734748700) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 172627285393450) (lf 8486529200181396406336) (lf 172627285393450) (lf 172627285393450)) (node (lf 125909249589412) (lf 936845485422542896) (lf 125909249589412) (lf 125909249589412)) (lf 1026904287253135384)) (node (node (lf 2080595991) (lf 8855473069064303984668) (lf 2080595991) (lf 2080595991)) (node (lf 98530627489893313900199942) (lf 125352782102618) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 132507124760752) (lf 963870384875814966))) (node (node (node (lf 13221798021) (lf 1035951066443415563) (lf 13221798021) (lf 13221798021)) (node (lf 96768164659336) (lf 98964502954036) (lf 96768164659336) (lf 96768164659336)) (node (lf 132505178595529) (lf 855780695619272716) (lf 132505178595529) (lf 132505178595529)) (lf 3293463)) (node (node (lf 3288604689) (lf 83568923983896) (lf 3288604689) (lf 3288604689)) (node (lf 132503030833297) (lf 109959619084346) (lf 132503030833297) (lf 132503030833297)) (node (lf 69825498701911) (lf 999903581216423962) (lf 69825498701911) (lf 69825498701911)) (lf 3318163)) (node (node (lf 48929945346057) (lf 8412535038512355262492) (lf 48929945346057) (lf 48929945346057)) (node (lf 12819284142) (lf 1026930672914874440) (lf 12819284142) (lf 12819284142)) (node (lf 1108016365720846502) (lf 13556711498) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 963856091493089308)) (node (node (lf 87046201075363972785569808) (lf 864785692495446060) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 44535120453701) (lf 1117015861346893920) (lf 44535120453701) (lf 44535120453701)) (lf 8121147495) (lf 125351036928011))) (node (node (node (lf 13490069641) (lf 1117018061242564708) (lf 13490069641) (lf 13490069641)) (node (lf 26941055082509) (lf 100061598400566) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761491) (lf 12751896596) (lf 1761491) (lf 1761491)) (lf 3162411)) (node (node (lf 5570224147) (lf 8855337958876459368472) (lf 5570224147) (lf 5570224147)) (node (lf 819754100241744018) (lf 1035953265466703930) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 53332690018385) (lf 104464342777888) (lf 53332690018385) (lf 53332690018385)) (lf 3375481)) (node (node (lf 50031738724379) (lf 8412580074508629049372) (lf 50031738724379) (lf 50031738724379)) (node (lf 1153027620096835744) (lf 1035937873914544200) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 16040878283) (lf 936857580050448454) (lf 16040878283) (lf 16040878283)) (lf 1008900880973791243)) (node (node (lf 2885984291) (lf 8486529189186280128556) (lf 2885984291) (lf 2885984291)) (node (lf 5973286921) (lf 7453160220494521352200) (lf 5973286921) (lf 5973286921)) (lf 8121147481) (lf 105562176995392)))) (node (node (node (node (lf 1204357) (lf 1026938372113596502) (lf 1204357) (lf 1204357)) (node (lf 12148121765) (lf 1080962874132086836) (lf 12148121765) (lf 12148121765)) (node (lf 13557596300) (lf 8781559980984648679432) (lf 13557596300) (lf 13557596300)) (lf 3195139)) (node (node (lf 10537246853) (lf 702645113209454616) (lf 10537246853) (lf 10537246853)) (node (lf 7449468971) (lf 8486466144289054965814) (lf 7449468971) (lf 7449468971)) (node (lf 1108007568553951430) (lf 122055857782806) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3408183)) (node (node (lf 99516339658901) (lf 8486529178191163850776) (lf 99516339658901) (lf 99516339658901)) (node (lf 105015642841255) (lf 8486466149786613104704) (lf 105015642841255) (lf 105015642841255)) (node (lf 1892579) (lf 1071961176059789350) (lf 1892579) (lf 1892579)) (lf 83566776221707)) (node (node (lf 88521223348365) (lf 1080949679992815644) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490495621) (lf 1035945570495938646) (lf 13490495621) (lf 13490495621)) (lf 16040911055) (lf 1026919680415924276))) (node (node (node (lf 2483134469) (lf 126453166162010) (lf 2483134469) (lf 2483134469)) (node (lf 15503515811) (lf 963869282344288308) (lf 15503515811) (lf 15503515811)) (node (lf 16040714439) (lf 8781343810401557757964) (lf 16040714439) (lf 16040714439)) (lf 3244301)) (node (node (lf 1695883) (lf 8412526029114077249560) (lf 1695883) (lf 1695883)) (node (lf 11215908654132681342992) (lf 9150666024534118629430) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376087579) (lf 765696604954247194) (lf 6376087579) (lf 6376087579)) (lf 3195205)) (node (node (lf 118209782145171) (lf 810733700873879580) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953559221) (lf 8855473088855513284672) (lf 12953559221) (lf 12953559221)) (node (lf 7449927751) (lf 13557547082) (lf 7449927751) (lf 7449927751)) (lf 1080947482781679640)) (node (node (lf 53330676293663) (lf 1080949680932519964) (lf 53330676293663) (lf 53330676293663)) (node (lf 127007083520195) (lf 1117024657037197402) (lf 127007083520195) (lf 127007083520195)) (lf 811059) (lf 1035927979182309430))) (node (node (node (lf 581639) (lf 1117015862219309152) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 9150593965840568942644) (lf 1400875) (lf 1400875)) (node (lf 14027399313) (lf 9395961868) (lf 14027399313) (lf 14027399313)) (lf 3277083)) (node (node (lf 10805715085) (lf 1116976278525132824) (lf 10805715085) (lf 10805715085)) (node (lf 8855301943827497320592) (lf 1080981565829988410) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 69825364418591) (lf 999883785980543002) (lf 69825364418591) (lf 69825364418591)) (lf 3228009)) (node (node (lf 48930482233353) (lf 819740902544556060) (lf 48930482233353) (lf 48930482233353)) (node (lf 175926222913568) (lf 109959619231816) (lf 175926222913568) (lf 175926222913568)) (node (lf 9076870067985174806694) (lf 14898937944) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1008892087766876188)) (node (node (lf 106113677893777) (lf 8855337969871575646252) (lf 106113677893777) (lf 106113677893777)) (node (lf 44535120453641) (lf 9150666049822886068324) (lf 44535120453641) (lf 44535120453641)) (lf 8523800663) (lf 136348770959418))) (node (node (node (lf 106507) (lf 1117019160485757030) (lf 106507) (lf 106507)) (node (lf 1351106279510409228) (lf 1116992771199549494) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14430134419) (lf 891794095985967124) (lf 14430134419) (lf 14430134419)) (lf 3309867)) (node (node (lf 12013707411) (lf 8265105198911463276568) (lf 12013707411) (lf 12013707411)) (node (lf 1387137825643986964) (lf 1080990361923141690) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332287299617) (lf 8191264183819008819232) (lf 53332287299617) (lf 53332287299617)) (lf 3539321)) (node (node (lf 85772310036618) (lf 900805693421453340) (lf 85772310036618) (lf 85772310036618)) (node (lf 13356277955) (lf 1008923970718351446) (lf 13356277955) (lf 13356277955)) (lf 15973761226) (lf 1116987273641295883)) (node (node (lf 12013838499) (lf 8855473077860397006892) (lf 12013838499) (lf 12013838499)) (node (lf 114912455598217) (lf 855775197792616456) (lf 114912455598217) (lf 114912455598217)) (lf 2040054) (lf 1008916276754251848)))) (node (node (node (node (lf 1204363) (lf 1080981565829988363) (lf 1204363) (lf 1204363)) (node (lf 15369412773) (lf 864790090541957172) (lf 15369412773) (lf 15369412773)) (node (lf 7449747535) (lf 7453151215494289850380) (lf 7449747535) (lf 7449747535)) (lf 3260675)) (node (node (lf 139275) (lf 774702704831594520) (lf 139275) (lf 139275)) (node (lf 12819243183) (lf 1035927976699183158) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568553853078) (lf 999903580947988502) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3391803)) (node (node (lf 10537312389) (lf 8855473066865280729112) (lf 10537312389) (lf 10537312389)) (node (lf 135802505322647) (lf 1026926274868363328) (lf 135802505322647) (lf 135802505322647)) (node (lf 1859747) (lf 111062083518506) (lf 1859747) (lf 1859747)) (lf 900803497418096664)) (node (node (lf 720662262378037388) (lf 8486511165991677591580) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1613957) (lf 1026943867054456922) (lf 1613957) (lf 1613957)) (lf 7584211025) (lf 1080962875944468532))) (node (node (node (lf 10000343173) (lf 136347495645195) (lf 10000343173) (lf 10000343173)) (node (lf 127005875298467) (lf 8855401024664405458996) (lf 127005875298467) (lf 127005875298467)) (node (lf 62128917192783) (lf 738667310608580620) (lf 62128917192783) (lf 62128917192783)) (lf 3244303)) (node (node (lf 927837190414745734) (lf 810731504266543128) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 132503030849709) (lf 1035933474257109050) (lf 132503030849709) (lf 132503030849709)) (node (lf 12765570287405265141786) (lf 8191147086930162090010) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3342673)) (node (node (lf 963870386017198214) (lf 8855247889082935050268) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 12685058205) (lf 963880277460566088) (lf 12685058205) (lf 12685058205)) (node (lf 61029808365607) (lf 15973466222) (lf 61029808365607) (lf 61029808365607)) (lf 774704900767711243)) (node (node (lf 53330676293661) (lf 8412526040109193527340) (lf 53330676293661) (lf 53330676293661)) (node (lf 127007486173379) (lf 8855464099248444571744) (lf 127007486173379) (lf 127007486173379)) (lf 2023635) (lf 100064014286859))) (node (node (node (lf 1630343) (lf 1035953267681312868) (lf 1630343) (lf 1630343)) (node (lf 11745468587) (lf 9150611980239078457396) (lf 11745468587) (lf 11745468587)) (node (lf 132506252353737) (lf 999903580276899852) (lf 132506252353737) (lf 132506252353737)) (lf 3277089)) (node (node (lf 11879456905) (lf 8412580072309605793816) (lf 11879456905) (lf 11879456905)) (node (lf 3959873587) (lf 126450683035706) (lf 3959873587) (lf 3959873587)) (node (lf 15034212566) (lf 8781415878990712094752) (lf 15034212566) (lf 15034212566)) (lf 3309935)) (node (node (lf 88520954912905) (lf 1008892084880883740) (lf 88520954912905) (lf 88520954912905)) (node (lf 141300197744817) (lf 9150593976835685220424) (lf 141300197744817) (lf 141300197744817)) (node (lf 8121098343) (lf 999907981678854214) (lf 8121098343) (lf 8121098343)) (lf 1080949681804935196)) (node (node (lf 123708011454617) (lf 8486466138791496826924) (lf 123708011454617) (lf 123708011454617)) (node (lf 48933703852101) (lf 1080990362862747750) (lf 48933703852101) (lf 48933703852101)) (lf 7986667575) (lf 105559156588555))) (node (node (node (lf 1155211) (lf 126452293746699) (lf 1155211) (lf 1155211)) (node (lf 103915728511117) (lf 8855301946572114755638) (lf 103915728511117) (lf 103915728511117)) (node (lf 14094467220) (lf 855768601662275606) (lf 14094467220) (lf 14094467220)) (lf 3440941)) (node (node (lf 12013756563) (lf 9150548914451132366872) (lf 12013756563) (lf 12013756563)) (node (lf 103915996881045) (lf 131949851967546) (lf 103915996881045) (lf 103915996881045)) (node (lf 141302345375905) (lf 855780697229885476) (lf 141302345375905) (lf 141302345375905)) (lf 3359103)) (node (node (lf 18143888236557) (lf 8855337961075482624028) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 1117010363385856086) (lf 13624729795) (lf 13624729795)) (lf 130857051963562) (lf 819754091852234763)) (node (node (lf 15235080355) (lf 1116987274044571692) (lf 15235080355) (lf 15235080355)) (node (lf 114362699792520) (lf 111059801817096) (lf 114362699792520) (lf 114362699792520)) (lf 1720444884563640414) (lf 1035937872303685643))))) (node (node (node (node (node (lf 286731) (lf 117656804606038) (lf 286731) (lf 286731)) (node (lf 55528894275619) (lf 8486322028001467220020) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027415749) (lf 1071961174046523400) (lf 14027415749) (lf 14027415749)) (lf 17249018081)) (node (node (lf 9887580933094851559428) (lf 136348771008632) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 846771849111306380) (lf 8412616117599299239990) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 52232775720983) (lf 8191075027137100775446) (lf 52232775720983) (lf 52232775720983)) (lf 3309873)) (node (node (lf 29139004497941) (lf 1116976278525394968) (lf 29139004497941) (lf 29139004497941)) (node (lf 103366241058964) (lf 8412616123096857378880) (lf 103366241058964) (lf 103366241058964)) (node (lf 140752589553824) (lf 891817190830424100) (lf 140752589553824) (lf 140752589553824)) (lf 3539327)) (node (node (lf 2214830101) (lf 8412679153700431380508) (lf 2214830101) (lf 2214830101)) (node (lf 13490495683) (lf 9150593984532266614870) (lf 13490495683) (lf 13490495683)) (lf 69826438291535) (lf 963869285364187188))) (node (node (node (lf 1597603) (lf 117657073336406) (lf 1597603) (lf 1597603)) (node (lf 56628540137507) (lf 900818887560986676) (lf 56628540137507) (lf 56628540137507)) (node (lf 14027448519) (lf 6493947545257412608012) (lf 14027448519) (lf 14027448519)) (lf 3547567)) (node (node (lf 647199) (lf 774702707247513624) (lf 647199) (lf 647199)) (node (lf 12819226791) (lf 8855446061760190873654) (lf 12819226791) (lf 12819226791)) (node (lf 48934106505241) (lf 855771900465643546) (lf 48934106505241) (lf 48934106505241)) (lf 3350935)) (node (node (lf 30238247673875) (lf 1116976278928293912) (lf 30238247673875) (lf 30238247673875)) (node (lf 1107989974220062870) (lf 8486511185782886891584) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15369781444) (lf 111062486171696) (lf 15369781444) (lf 15369781444)) (lf 1008889888743620632)) (node (node (lf 2214846491) (lf 8855464061865049227292) (lf 2214846491) (lf 2214846491)) (node (lf 56630687899719) (lf 1035953265466703962) (lf 56630687899719) (lf 56630687899719)) (lf 132507191877809) (lf 100064618299446))) (node (node (node (lf 13221601413) (lf 1026943867054456839) (lf 13221601413) (lf 13221601413)) (node (lf 11879620745) (lf 1035926877187555380) (lf 11879620745) (lf 11879620745)) (node (lf 15101206735) (lf 7305676342096147333132) (lf 15101206735) (lf 15101206735)) (lf 3162391)) (node (node (lf 2214731785) (lf 8855256894083166552088) (lf 2214731785) (lf 2214731785)) (node (lf 16174686381) (lf 1026930672914726970) (lf 16174686381) (lf 16174686381)) (node (lf 53332690034775) (lf 122056126218266) (lf 53332690034775) (lf 53332690034775)) (lf 3490139)) (node (node (lf 48929945346069) (lf 7896026204447548293148) (lf 48929945346069) (lf 48929945346069)) (node (lf 12886466742) (lf 9150548940839411433544) (lf 12886466742) (lf 12886466742)) (node (lf 131407143297191) (lf 13288276038) (lf 131407143297191) (lf 131407143297191)) (lf 85771235573788)) (node (node (lf 87046200935750735069642768) (lf 94564040261676) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8486466157489772093574) (lf 1035951068054077536) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 135255098540210) (lf 9328869434))) (node (node (node (lf 9731907717) (lf 1080989264223535204) (lf 9731907717) (lf 9731907717)) (node (lf 26941055131685) (lf 9150666023434607001652) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 87970862596116) (lf 1728595) (lf 1728595)) (lf 3260711)) (node (node (lf 1543675923) (lf 8265042148516679974936) (lf 1543675923) (lf 1543675923)) (node (lf 12148170899) (lf 1035951066443415610) (lf 12148170899) (lf 12148170899)) (node (lf 6510338137) (lf 10738139168) (lf 6510338137) (lf 6510338137)) (lf 3424627)) (node (node (lf 87971199107208) (lf 7379562406379015110684) (lf 87971199107208) (lf 87971199107208)) (node (lf 1153027620231151792) (lf 1026930674659786824) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 8121000009) (lf 7674737355146901635140) (lf 8121000009) (lf 8121000009)) (lf 94561892663307)) (node (node (lf 1008911880453062800) (lf 1080958476085837868) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5973352521) (lf 81372987424776) (lf 5973352521) (lf 5973352521)) (lf 16577781943) (lf 1116998269764829248)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008923973604081750) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148056227) (lf 1008905279020417076) (lf 12148056227) (lf 12148056227)) (node (lf 13960298692) (lf 7453376393276635529224) (lf 13960298692) (lf 13960298692)) (lf 17248821441)) (node (node (lf 95118293082253) (lf 8412417942723020161048) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719399) (lf 900819989488533558) (lf 3288719399) (lf 3288719399)) (node (lf 103367511432038939215151126) (lf 108861718052886) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3473717)) (node (node (lf 10537312403) (lf 8855446045267516456984) (lf 10537312403) (lf 10537312403)) (node (lf 1396180759362289686) (lf 900825487046672448) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 1876195) (lf 11140792358) (lf 1876195) (lf 1876195)) (lf 774702708119928856)) (node (node (lf 86322065875085) (lf 1008892084881145884) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369543875) (lf 1026938371241181270) (lf 15369543875) (lf 15369543875)) (lf 16175194319) (lf 1008905281906409524))) (node (node (node (lf 2483101701) (lf 125351037190155) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 8855337974269622157364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14966972619) (lf 7674539165976971395084) (lf 14966972619) (lf 14966972619)) (lf 3227913)) (node (node (lf 1433745) (lf 7896017195049270280216) (lf 1433745) (lf 1433745)) (node (lf 35737416622125) (lf 9150611981338590085174) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526963769369) (lf 855775199000576026) (lf 66526963769369) (lf 66526963769369)) (lf 3473729)) (node (node (lf 100615582834835) (lf 7084360458003596869660) (lf 100615582834835) (lf 100615582834835)) (node (lf 172627285393434) (lf 8855464081656258527296) (lf 172627285393434) (lf 172627285393434)) (node (lf 15369535652) (lf 1071953475720118320) (lf 15369535652) (lf 15369535652)) (lf 1035911486239457304)) (node (node (lf 6375596059) (lf 9150620974244193681436) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 1080990361923141722) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1153054011731607728) (lf 100064886997046))) (node (node (node (lf 73735) (lf 1080987063388209163) (lf 73735) (lf 73735)) (node (lf 11141415048) (lf 8412724202890844700724) (lf 11141415048) (lf 11141415048)) (node (lf 132506252353743) (lf 792710506137124876) (lf 132506252353743) (lf 132506252353743)) (lf 3162395)) (node (node (lf 5436088337) (lf 1026904284635545624) (lf 5436088337) (lf 5436088337)) (node (lf 12953460881) (lf 1008923970718318650) (lf 12953460881) (lf 12953460881)) (node (lf 69825364451415) (lf 891797394520850458) (lf 69825364451415) (lf 69825364451415)) (lf 3514795)) (node (node (lf 18143619751945) (lf 8486322014807327686684) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581121) (lf 1035937872303833160) (lf 1581121) (lf 1581121)) (node (lf 1071983720075411622) (lf 122059347443786) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 85767946993675)) (node (node (lf 88521223381137) (lf 9150449846254446313516) (lf 88521223381137) (lf 88521223381137)) (node (lf 4899528773) (lf 8855473108646722584676) (lf 4899528773) (lf 4899528773)) (lf 8121147479) (lf 126450682773515))) (node (node (node (lf 13490135177) (lf 125352782102539) (lf 13490135177) (lf 13490135177)) (node (lf 1351106279510458404) (lf 1008906378532044854) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1728707) (lf 108861583835156) (lf 1728707) (lf 1728707)) (lf 3195179)) (node (node (lf 5570256915) (lf 9150485864056349065240) (lf 5570256915) (lf 5570256915)) (node (lf 1482805) (lf 1080989262411497530) (lf 1482805) (lf 1482805)) (node (lf 53332690018337) (lf 999903581619077152) (lf 53332690018337) (lf 53332690018337)) (lf 3408249)) (node (node (lf 50031738740763) (lf 8486367050803601473564) (lf 50031738740763) (lf 50031738740763)) (node (lf 1597507) (lf 9150666034429723279432) (lf 1597507) (lf 1597507)) (node (lf 16040878251) (lf 999907975236354118) (lf 16040878251) (lf 16040878251)) (lf 1026915279751708683)) (node (node (lf 2886000675) (lf 8855464070661142249516) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614661) (lf 675614716802023432) (lf 114912455614661) (lf 114912455614661)) (lf 206716307161176) (lf 105561572507659)))) (node (node (node (node (lf 1597573) (lf 1035945571099918422) (lf 1597573) (lf 1597573)) (node (lf 11611185285) (lf 1116991671687921716) (lf 11611185285) (lf 11611185285)) (node (lf 13960249484) (lf 936823495189987336) (lf 13960249484) (lf 13960249484)) (lf 3219847)) (node (node (lf 11610988677) (lf 7084324427007554584600) (lf 11610988677) (lf 11610988677)) (node (lf 7449468967) (lf 8855401025763917086774) (lf 7449468967) (lf 7449468967)) (node (lf 999917328870719638) (lf 130851950936086) (lf 999917328870719638) (lf 999917328870719638)) (lf 3424567)) (node (node (lf 10537345173) (lf 8855464059666025971736) (lf 10537345173) (lf 10537345173)) (node (lf 105015642841239) (lf 8855401031261475225664) (lf 105015642841239) (lf 105015642841239)) (node (lf 15504007363) (lf 855780697632538666) (lf 15504007363) (lf 15504007363)) (lf 83572212318232)) (node (node (lf 103914654638229) (lf 1116978477548650524) (lf 103914654638229) (lf 103914654638229)) (node (lf 15369576645) (lf 9150666042126304673878) (lf 15369576645) (lf 15369576645)) (lf 16040911023) (lf 1035926879402246196))) (node (node (node (lf 4630618117) (lf 131948912263179) (lf 4630618117) (lf 4630618117)) (node (lf 12282355879) (lf 8265105214304626065460) (lf 12282355879) (lf 12282355879)) (node (lf 16040845519) (lf 7453205258689818394636) (lf 16040845519) (lf 16040845519)) (lf 3293453)) (node (node (lf 1433735) (lf 8486313005409049673752) (lf 1433735) (lf 1433735)) (node (lf 11216124835161333678124) (lf 1080963974583681078) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6107521051) (lf 8191120065332397817882) (lf 6107521051) (lf 6107521051)) (lf 3162439)) (node (node (lf 819738705199775878) (lf 8264952078723155656732) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953559213) (lf 9150620994035402981440) (lf 12953559213) (lf 12953559213)) (node (lf 7449927719) (lf 13960200272) (lf 7449927719) (lf 7449927719)) (lf 1116976278524854279)) (node (node (lf 35736342732825) (lf 1116978477951549468) (lf 35736342732825) (lf 35736342732825)) (node (lf 118211393167559) (lf 131949851967578) (lf 118211393167559) (lf 118211393167559)) (lf 679987) (lf 1080963973643681803))) (node (node (node (lf 1122439) (lf 123154363039840) (lf 1122439) (lf 1122439)) (node (lf 32438747504683) (lf 1008905281033994292) (lf 32438747504683) (lf 32438747504683)) (node (lf 16175079633) (lf 122055186694156) (lf 16175079633) (lf 16175079633)) (lf 3178785)) (node (node (lf 11879456909) (lf 83571339903000) (lf 11879456909) (lf 11879456909)) (node (lf 1466419) (lf 1117010363385823290) (lf 1466419) (lf 1466419)) (node (lf 105784551419033653416149022) (lf 8781650062872800903194) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3342697)) (node (node (lf 88520954929301) (lf 900805692213379100) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115691421873) (lf 8412724213885960978504) (lf 106115691421873) (lf 106115691421873)) (node (lf 7584145509) (lf 15972810840) (lf 7584145509) (lf 7584145509)) (lf 1026906486276390940)) (node (node (lf 123705863938193) (lf 9150485875051465343020) (lf 123705863938193) (lf 123705863938193)) (node (lf 5973286983) (lf 1080989263351119972) (lf 5973286983) (lf 5973286983)) (lf 8523800631) (lf 8456192011))) (node (node (node (lf 221195) (lf 1117019159478976523) (lf 221195) (lf 221195)) (node (lf 97318390292645) (lf 7379562420672666271798) (lf 97318390292645) (lf 97318390292645)) (node (lf 14161584277) (lf 7674755343157132083220) (lf 14161584277) (lf 14161584277)) (lf 3326251)) (node (node (lf 14161191059) (lf 8412679151501408124952) (lf 14161191059) (lf 14161191059)) (node (lf 169328347742228) (lf 1117019159478976570) (lf 169328347742228) (lf 169328347742228)) (node (lf 141302345490641) (lf 8781559994178788212768) (lf 141302345490641) (lf 141302345490641)) (lf 3187075)) (node (node (lf 10403070090) (lf 8265042150715703230492) (lf 10403070090) (lf 10403070090)) (node (lf 13624713411) (lf 1026938369496268886) (lf 13624713411) (lf 13624713411)) (lf 15973761194) (lf 1116987274916986924)) (node (node (lf 15235063971) (lf 9150620983040286703660) (lf 15235063971) (lf 15235063971)) (node (lf 114362699792580) (lf 855777396815904776) (lf 114362699792580) (lf 114362699792580)) (lf 2097401) (lf 1008916277022687304)))) (node (node (node (node (lf 1335435) (lf 1080981567642140758) (lf 1335435) (lf 1335435)) (node (lf 15369281669) (lf 8265006135112823734324) (lf 15369281669) (lf 15369281669)) (node (lf 5302214727) (lf 82472767504396) (lf 5302214727) (lf 5302214727)) (lf 3293443)) (node (node (lf 253969) (lf 8412490000317058220056) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 1080963973643976758) (lf 16040468655) (lf 16040468655)) (node (lf 53332287348809) (lf 882787996242837526) (lf 53332287348809) (lf 53332287348809)) (lf 3440955)) (node (node (lf 12147990677) (lf 9150620972045170425880) (lf 12147990677) (lf 12147990677)) (node (lf 855784546461073558) (lf 1035933474257322048) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1876069) (lf 11409227818) (lf 1876069) (lf 1876069)) (lf 900803497686532120)) (node (node (lf 846764701413228692) (lf 8855446047466539712540) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 15369543813) (lf 1035951066443415642) (lf 15369543813) (lf 15369543813)) (lf 7584210993) (lf 1116991672695062580))) (node (node (node (lf 11074084997) (lf 136348770959450) (lf 11074084997) (lf 11074084997)) (node (lf 8486322024707295297670) (lf 9150548929844295155764) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12396644407632502259728) (lf 6272640659568023879692) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3293455)) (node (node (lf 1187857) (lf 819738698957897752) (lf 1187857) (lf 1187857)) (node (lf 12953460911) (lf 1116998268757737530) (lf 12953460911) (lf 12953460911)) (node (lf 794715) (lf 12751945754) (lf 794715) (lf 794715)) (lf 3359063)) (node (node (lf 963870385950048390) (lf 9150395794262824747036) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12684992669) (lf 8265105225299742343240) (lf 12684992669) (lf 12684992669)) (node (lf 61029808136231) (lf 108864805060676) (lf 61029808136231) (lf 61029808136231)) (lf 810733698323546123)) (node (node (lf 35736342700049) (lf 7379517379178834346028) (lf 35736342700049) (lf 35736342700049)) (node (lf 127008023044291) (lf 9150612004428334268512) (lf 127008023044291) (lf 127008023044291)) (lf 2023603) (lf 105557411708939))) (node (node (node (lf 1122313) (lf 1035953267949748324) (lf 1122313) (lf 1122313)) (node (lf 11611234467) (lf 1026919679543509044) (lf 11611234467) (lf 11611234467)) (node (lf 123709085524113) (lf 7453376395475658784780) (lf 123709085524113) (lf 123709085524113)) (lf 3227941)) (node (node (lf 14026940553) (lf 8486367048604578218008) (lf 14026940553) (lf 14026940553)) (node (lf 3691405347) (lf 131948912263226) (lf 3691405347) (lf 3691405347)) (node (lf 15034212558) (lf 7674638256163890004000) (lf 15034212558) (lf 15034212558)) (lf 3342703)) (node (node (lf 720660063086346376) (lf 1026906483658801180) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 141300197744801) (lf 1008916276150272072) (lf 141300197744801) (lf 141300197744801)) (node (lf 7584145481) (lf 1071965575716913222) (lf 7584145481) (lf 7584145481)) (lf 1116978477548142603)) (node (node (lf 123708011454609) (lf 8855401020266358947884) (lf 123708011454609) (lf 123708011454609)) (node (lf 5436416069) (lf 1117019159881777254) (lf 5436416069) (lf 5436416069)) (lf 16712130791) (lf 1008911876090232843))) (node (node (node (lf 1269899) (lf 126453166358630) (lf 1269899) (lf 1269899)) (node (lf 103915460010125) (lf 9150449851752004452406) (lf 103915460010125) (lf 103915460010125)) (node (lf 14094467220) (lf 87970996813846) (lf 14094467220) (lf 14094467220)) (lf 3457325)) (node (node (lf 14161240211) (lf 963853891597418520) (lf 14161240211) (lf 14161240211)) (node (lf 103366241173668) (lf 136347898544186) (lf 103366241173668) (lf 103366241173668)) (node (lf 140752589668560) (lf 792723700276658212) (lf 140752589668560) (lf 140752589668560)) (lf 3383707)) (node (node (lf 2214830107) (lf 9150485866255372320796) (lf 2214830107) (lf 2214830107)) (node (lf 15235375299) (lf 117656200626262) (lf 15235375299) (lf 15235375299)) (lf 1957999) (lf 98959939239947)) (node (node (lf 12013887651) (lf 7379517383576880857140) (lf 12013887651) (lf 12013887651)) (node (lf 114362699776136) (lf 9127526408) (lf 114362699776136) (lf 114362699776136)) (lf 210015244697710) (lf 1035937874786959432))))))
set_option maxRecDepth 524288 in
private def p23025 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x187a353c6a70dbd1b5e35386d68d7b1a9c35e46cd8d9a1b7232ec6db0cb9185637c86148d6b1be435a45b98dd216e230fc6e30b71003e30f800e8c3b187400746198c32003a30ac615001d39c6063804f1ce138b60298e2c825703ac028812a9d4f177c2f84dc9810237226c8c05d1b2108fe02d823e84c702041314d89810236221e1c05d078504f602c813c827f016409f407180ae01c204dc07d013504ee02c813a8273016409c417580fe05d21e2c05d07890f1e02e83c6878301741e04ea58bbe37fa6d6c37d1b5935ce02d8d729d470aac72a466d8cda096a321c0cd01d2053c0bd802d0c8539c673880609d432fa40c08be48ccf01640ab866680cb13d41f480649c93146c014413780b204da321ce490c5a1be432181089d3f09cc347867f8dc219fa74ec0c91c913a6e30585b09d330cdc1404dbb8c1e36ea74bc0fb08f53a563038e938bc217c2634c26918a53076634817d02f63072634cc37030231a261dc26904ce30ea6cfcd9f066e07821e4c4bf038d0dae02e83c886cb0dac2fc83649d2313344ed4e8f88a6103a327c6f70c9d3a361dd849a9b2701046c94e8b953a2a7c2ab8a9a8457014c1154e8981ca10a405e4e87857e02f2742c2c101793a0e5d984cd16f11ade35b862a9c5b0a4c7164e8181c202f2343c0e103c502a60548687025939fe18c834c9cfb016c14d80bc8397115c2d8406580ca39440e54e7b8852138a73cc3090699022601580889cef18bc33846398c7202a2717ce2f04551b9637d86e50b7139d602780648ca719243294e39801e02a471c86148ceb1b3433a463b8c7602a2739c70506a939c672881c48c6b18bc31a4e6f853a0d22736c1b11c2e0cbc735c7010d3b1bec34e4e698c92196a733c2a70691399633a86cd0c6d1ae603e80d704f61ae26f8c1dd0a0d1c1637886ac8c27184c35e46c58df61b1234dcdf10d351bc637986f08c7f18fc05446c38d861b3c3824e6382860bca6dec2db05e519b63368dbd056937e61a88df90d353986214842f0825384670882f09cbf115c2d74e5d8baa13343004e5b85b60bc272cc07f01e6063c0ba4e5785ba0cba713c0d51c4d1bf637f86fd1c2d395621580bc8c43034c3104e4f85b6393a337c25b015238e43374e538dee19b2332c6eb0cc9394632d862f8dd618ba724c0531c91393e1788de3065d393637f869a9c8f19bc72382b89b6b00f46da4e49805a0182319c6f90c651a0634082b88c5318a437e86008d73011404d466980f2014c0f78e4904b6198c330c6f90cdd19060ec836c8c47014c724462180fa00ec04d46138152188c32040058cc219a430986210c561ae4002463d8c7a02a2002c00500c5392e1fa8478875f0ebc15c4e4983de08aa723c6f90d0539160418e43884a02f2324c6eb0c911a1e32486eb0c790ebe3108686800b00141d74e41871a149a713c07d032a389a30bc0510c2d195636d86549c7f0c241a3412b835a04aa71ec2a7064938ee37b86608ca31be432846b78dee1ada71cc6f90c7538de14e835b069138ae32b81c68c3707140548e2b0cad05ce03f81728c2f03ac05486390c7618f430986170c36195c3288649038e05c4263812c8ccf03c409b464b8c961b6c33346478c8e1bdc3154e358df2190a719c6210cd138c60ec85049c5f19a405486210c7d05de03f81769c5b07bc114417781f205da340c0a90d0238ae37b86389c530ddc2934e278086026a712c21d1b89388e03f81769c4310cc2714e1f886613fa70ec4510b511a6615583488c4f189c34c4de39bc61a6a0fdc1fb03fa171a6e7c3391b9d386e6fb8e0d9c1a1bf270cc1330649024604884169c2f172c3004dd99bb21a6a70ac2db1c2717bc1798e118dde1a2e37d868a9c1f1ab41a84e0d8c521bb42f74e0b85c60c02704c39108f1381e08182f29c0b040c23d4e038bc6380630485f29bff18142f84dfd8b9617ba6fdcdaf005137e631486a89be711b46f94df78bae18026fac1c106a537ce08f847a9be318a435483529bdf0d4c1878ded8d521a4e37f86929bd702ec2704de9837a0d4a6f3c46d0d1b045c23d4161824a0582312c68d06a618943564de58dfa378e37f86889bc30b641794ddf80de0ff26eec129061d1b9e37385b89bb71b1c36786a29bb31bfc3764dd788c6141a6eac1d90a0d374e3128697061d1afe37f86be9ba31bcc3464dcf83aa02440d04dcd8bba128c6e5c129091d372615182629b8f175c1864dc5866a0bfa609c15701e2048a608cc11182e0f4c6094dc38c0e17da608c3e707ae30426e0c2b91b7f19846dec6f70d0136ee19b85fa9b7302c40f14db780ba0f0c2f283c09b6b015c06d815d00e136ce36d864a9b6302d405c80289b5f07d40fb85c69b5b017421683c09b57036c0ad81e09b5310dc05e4da78b76170424c4da58c1217da6d1c5df0be9127607082d4892f12742de84969b4313f42fd44f789ee17ea6cfc1e103c6367630785fa9b37126424b85e51b33109c02e83ef06ea0f0a6cbc4f90852137a6cac057084e0fcc1e14d9380ae037c1fa80709b23109c1f983c09b1f174425785ee9b1b0cfc2fd4d8b867217ea6c4c1f904c5361e2e285bd04760c926c2c44b08be02f26c1c5ff1b031bb46bfc6ff0df935f62e784a90bdd35ee30385f29af317442f74d7788de11c40144d7585ba0cb26b9c1f9054208fa137c2b304dd) (q (ReplayFast.packedGroup 6 0x50403881c5056f0adc02b807900a632440788137061238b4719863f083202f41558d51083a10846a583f31a890ade0a58d4c80030adc3878001001e343469a83a9034e033403c828f00a635342c182650c4205e40cd86388b0707bc03c828f00a6110612d86f90cd219842cd85310c7610642c1831d1aa10ade686870f07521c3c686800f056e0994310819b051e11040d380eb1a6a033403c80531a9a18e63368d4f0c9e18e432b84f3038d193e069805700fa106405e82ab1aa210743278d4a8e1f034c0e24441801e34340bc817b0c42099463882b70753034c220815919210ade02980cd00f2069c14781ef04b6198431d86710c9203ac096861909060ea41b78d451b220ada374c26b0dd11bfe16d832c8de714ec62f46e1884e0f0235ec2f10d071a2c35583508c3b04b46d9861c8c5f02bc1a4406580ca0fa41a78e75062e18aa21dc28d00f2096c37c86710cc218bc31d843b1ce919b62778487038e39a409646539b8208aa309c53b0cd113ee31c8e2a888300ec038805700fa13ec1f9824b0882099404d80c90af6146c1f844fb807601c421ec391081d0fc6086820f00510ade06686f90b46352a0e2c00f1a1a0714309814103de06cc01d805307e2099404d819f067a014c0f7814107e20994064805303de0adc1f8c0cd034e0a3403c825b0cc218ec638817b08790716686800f036600ec03883f107e6092c2208265013607140cf43f1807601c400780cd034e34340f7828d00f213ec36d840f07e2106a27dc05700fa003c69a84fb0ca6197e0a88d4c8ca7003c69a807d00ae13ec0bd803b1a1a07bc0d981a7087a099404d819f038a092a21ec0cd051a096c37c86730cba352c21e81c68c9f13dc26f44fd825a194c0b844fb883231dc20e86f718f1071619e80c98af6143c28e8222811307141a78346805f0dd41b5400f805e003c68680c903de0a34629826904b619d431b8088892701840158c52862f07bc71d822984520c241a2427f9c7e04aa017cce5001e032468681ef00f203540178141030a389c0ca826503c20d3c336418598e2054c6a640339b5e088a017c0c903de0a34017827f0066389c0ca82650c9e096c1a786710c5e39d406a8d4d09f60fa46a54033805e011406a81ef051a31c40748e9d005a18ac3168e531c6a096c132809b02f20422017cd0301920a34133802e801f343469a800f062e339434181ef00a60a3403c818517ca09a4334825b0df214c433886610cea166c3328637045200cc184866717da06b431d84190b06305418ec2ab0b3106160a080db030a00fc038831d1a960fcc6348441883619a218ecc6903de168c37c4185851a30ec62981851a050c5e672800f062e2ff406880d51a6a050401d8071049609fc18e8d4a883714ec6a24317801e2ff406a8d3500fa05046868057007601c4125827f0dc2099418b831d88a207a41af85fa862f389c0a086eb1a96168c01d80d51c4e09fc03883cb0cbe0c2418e83171c5a0c0433584fd0d7a008c6d784410272124c20d8d4e8dd731c464881471a991b860f786f30df10ade1338d02801f003c15b8683818a314a15bc00f19ca0adc5fe44fb9b42079a15cc42706d50ade06880bf1a1a34d415b84fb0076015c03e80711a96111415c80bc856f015c69a807d017e34340f7828d0cd2096c33886610cca1a0c11483090de60adc1a783ab8a6e1b846a842b9855615e201bc4511d35003e6868d35057233940f78053051a01e43758be504d219a412d85310ce219d432486650c6e08a418480330cce2fb40d680eb025a18fc24183ab0832303c1b5836f06ea003c01b8c0880672f94750803317d11bae02b80db0dd6057437f819718d207bc37c86f3050a1c3a37fc15d0dfd1bae629826903de0a3437546ff81b607bc03c81e1069e31a433646eb84b619d431b8c7118a61bac019c03301090ae615c8ce48df7114c2d846f9851a391c12d44438672067a15cc2b917f909fe02280d504fe066404d42b99a6a343415c844309f7099431081d102b63244095830909f5184e206848089f71b842bc44439a6a343413286210332014c06a803b00e20f2c02b807d051a01e437985fb06be07a42728da109f6352c6a78443035e106c309412b9c5a192c09546f7855602f215ccd351a1a07bc146825b0cc21a0c15c805701aa01f4379c5a30b3e352c7518d508dd7060c638464f851a01e415a866d0d0a000c31780608793018431586310c9e19741e48170805f07b4017825b1cee0182374c03503da0214732825a8dcf038c0f14185806a07b412d86750c6e06121bdc6b106a50de61bd83790b8d1b8e030864702551b86155834a8dbf1a4c34446dd8c0a17da32fc5fb06be0d1a27ec0d504460e4c2fd840f06be13f40f443278cbe19c20c2c18501090c7e18f85bf064d185e0d7861680cb013c032466d851a19b236dc0531c5d1b560d68e6c800b0154002408980ea0222334c2930cd1018e027806280c3013c030422980a608a212dc07904b505c603b8170810b01d404243ad80aa0eb2117c053045d08b6029822c825b0144096408780ea021a045c07501151b4637986e68d2f1bcc34b46cf8de61b4233dc6fb0cf5186637586188d671bac36a465f8dd6197a322c6eb0c8918e637b86388d631acc35846a58d661a92348c6b30d211b1e36786c68da71b84369461f8dfe) (ReplayFast.packedGroup 6 0x314e21a83c698770a6413b81f304c530de01f807096d3159c2b18b68983b15742b0855916c51bf637e86ec8627016418946a7879235e22d9c46d09350c4e02e849686170c2c2d9831287c30fa41f08c9e8cef1a9c33b463586ea11e2042c63501090a8e04082a3017903f607e8e22982b171423d4c0f8c2a18b2054c051015130262f385c697fb03e409f4be9885a2fa25f2c2e3067a0c0243ec5e30be521de6e886ac909b02640d2483386da0c9c283481985860db2327c11b060112f630485fa84ff2f94426864f10ee181c419887d00ee01ec749881908d2133c25e8ddb04fd2fb621b859897d30df41e14be5897e20ca3fec5bd08f11f3e04c82888f3318142fd46c58366140a327c64f0d8a11ec3cc846d0ffa129440c47998c9e1d661c884808d8b21f436286ef1bf91b16362864f08f621f403b807b08ce11b441988190e1f133c25e46f98bd20c8a375c60d05a216aa374c60b0bf51aee305845d0a0d1ade16c830e8ceb11b423d46618736120232fc3350bf5197617183028c9f193c4194657873614b20bac0f302e9193e08184c10eb2047c3cc87cf0c6318c431dc69f1ba236f2319c50f0ae918c603b80790661186e0ec83688c2717a40998498892717e42d4446380de0ffa225c60d05a20db2221c2a3069110a637785ee88331064179441b8a26144401444198b6617ba1e4c70506a50d8e0eb80bc86c30acc13843338cfe1a8215bc39b08f109fe03b807906621f3a13ec2db066508a61618366838b1bc42f741858852118c05e40cf9b9e0ce405e807d0341032e071863a817f1adc03140a78a2a15d2044cda51b86079a002c26703da1be2000cd1d000a00040e28089018e032c0608ce51a9605040c2827d18a502261b0800501120adc5fe81c5017e343400281410002091c01e807107e634d406780a706c5033e0028141038a02fc01e807107e60004686827f053a106c334826508a6033c16a408986c202240e2c00504520d840e243a9813206821b7c51d1c9107160e28ce484530d841148bfc86c730dc66c8cf104d6184a15bcc710cbe3392114ccc30002343412383630002001468680dd045201f469a8141007a01c41498ce5034e0ada1b1c29318a63394681817d0dd108a606e8cc306c634d40ce829d00fa110c67286eb034e190c20c822886c7091c06e82931a6a0a741b78c1d06c50dbe14981ef00a633940d3866086c7314c3748d0286c3000471b8d3484fb389c0ca827d1b421a1a043c33d05fd001668e8005010e000469a80c71c6e33921aec36306c217ea050c4270785021e66180051a1a000469a8087014106062368478810f021c0c08bfc862f06543274181808602fc0c080f102b204e42c7807084ff09f40cd8620830304ac13f8c9082570d5c067c35d0bf5021e04380a19c6e0282053c0c318a5028662980c319c9021e0438bfc811333940678d4a810f02fc0508e3700fa0a740f780870c8633940678d4b0112099412d86710cca38b418482c30689022614e86210892067c1ab82d4810f02740508ce5019e352c1238d03192207bc075812b18e20c2401c80870ce2096c1328621033e0d5c1a3408783de014c33286190c460dbc2988d95083500c617182fe800b34746868001030234d46618031034e0a740028087186e00ac030862b1c7639e47164087811200160188e3701ae01f40d781a7014e0a74149844b19ea0164321808b064e10cc67b8cf319e214fc1ea80050c4500c60188317092618b43198c5319ca00ac04343178062022614e829306b60c5c3158492806338dc14980310c5607bc729825b04ca18c432e8e3b1c5a0c246728089079231c2044c0d70086026c0bc80888063018473a803107d60ea2043c17d010d10fe6f68350879303a4016817b0791060668680011a6a330c0c080dd17f906065fe843f03020a4c32b861a8cdb143c293465782fa33920c0c29306b606046d581790c371ba41238d0283030d6c14981810dd219b432b418182f206040f0815d18e110fe21f8c5300ae0a7403e80bd08320a4c30d81a7035e33d40458327086633dc6798cf10a7e188c33586a70b3a162a30dc057053a01f414981ef00a619840bc8ce5052601e402980bd083208a41a7861a8897069c0d68c82887f19d4629835b02b607a42728057053a0a4c03e803b017a01c41e5844b062e1aec21f4229852607bc03c80530c7a1994114443f853a01f405e8419087e352a33acc910cdb0d6c14e8345061204aa330c05700f201f431080bd04ca10643374657848e3222327c15703c1190e02c80bc8c7713e40f34327853a3a22105c1ed04b60c9c10546398b3218de28a857a8b1f11b470445838b1e02f2000c0011a4d1106353866a887703c409f442180b23a8a000c0011a390eae14785370b3e162a045c2ab1b510196287857a801f14542a84001998634340f7828f000209a412d86750c6e0314007817d011500066618c53001e343469a800117fa01940e2c1551a9901960d381c5019a0a3c0328043019a07bc14780530842352c21d809b02f210346a080311ce201841a7862b1c7638b43118309075510ee0f78079051e014c13284408843010c066843b04ca026c0bc8d4d07d213d473a8e51038d019605780d91a9601946a643a99a8210346a541c58c8631c2000c07d001e069c0668d0d051e34d4069803b0002))) (q (ReplayFast.packedGroup 6 0xab42d64f3583ba140a799c2091e630b641784f2f8c0a16a2796cea10a9e09042d64f2b840a3a82794c23b0aa93c9e15682809e4b08ec2a84425884a10c42d7454b8bca152a791c37b0e0d384616c8e109e4336f417982d914e13bae19b8eea9e3f05b44bc4f1d8ac6159c5174f1b8ac6159c4be4f199e2a3c5e5ab84b112153c5625584af11d13c4e2668b76838b172c0e248039d36200a3ecce9b0fb109f60b5827c85eb0b6417a4f1188aa02f2787c6070bf53c362e0854a9e1711cc0144f099ce617ba783c60b09fd3c162eb85fe9c53040c0b581a29bc7378c37f437f86fe38a2781c20103e614a2780c47500513bfe6f285fe9dfb0e4c4074efb81c6119277cc6251bc109de1288277049d3bde2ef854a9deb11d42e34ef3899e2e0a778cd7f1bed3bbe3058504887710ec0b342c985920a22776c27d1bc6396a37ec6fd0bdd3bae16182889dd335fc7584ee788aa0e5420b4ead9d5a35e2772c1bd0d4d0e7e1cf82210a591e0e74d87829dc725fc2b1897c9dc308642944edf9cae3b7673585fe9c37175c70d43f184360fc267ecd4f19f9185602986149cef074c2814b698ab22da2387c4690e1d36263068e768c9f0cd43274115822a2f92150c2a11b11011602282229db71f3476cc07700f209f2139c20904e517f62ea85fc9daf16f42f84ed581e219d2769c5c30aa13b4628785289d9f1714192443b827a10ec0b4422f83de08ba576c5630aba2bb22ecc5d90b9e17545ef4c118aca157c2b48bd084f7035c13d82d487b30f646084b6b8aae15942b18b6a9c432d9460e8b60810b00ac042449189223882766c51900511b861ba86e09d9718342d740858182021403040ff81fe388a18bc0d5062d3b2621784de9d8f146c20185749d8b0cfc3744ec383e208fa760c04701353afe08186749c1b38342fe46638cc608aa054c1a9019a02a2194c5bd0b8a0ca2391c4c10e453af615983549d7706642fd461580f207bc30a4eb98b7a11ea75bc5c108fd3ac62c08c5e9047131c4114ea98b9e17ba1eccea907b20f546a94e9b9d363ac275ac01b00220cec19f81228db707bc36d46238526188a759c2551ae91b8e01586e29d63017402b8bfb07ae2ffa757c33705113ab63778eab8d163782754c3eb07da35b2750c50d0a513a762e085bb0935154e2f28e6c8a9f154c2dd854e9d3701741f683db1a8d3a362e585fc9cff026420b4e3383d638ca73cc6251b7939de19b82cb06d91af616c86bc9ce31784736c05d00b216ca688c39107f5205e05c805900ba125c02d8d551a92325468884890bea177c29d8816817302e426f4e6997fe052c5f54e6582862faa633cc670292053c6324c6798ce051463f4e53829233a2728cdf71c930d44723c6b10e0d213619f884c9c7f016c02c82e3064938de28685509c670a3c36d4def835a37ba717cded06a538ae0f58297045500ee01d80d300e1363e6bb847c9a5736c41e14cc7886a0f0a63cc2a71cfd055e0ab8138845f0a4c11744fd835a03ac0bd814309f9315e305885b88ae141a413c46d0bd2171a15cc3fb05720ffa407c50d0a4d202e2008412860b0b9c08883048f930cfc04c82848c6f020c04086368f8f177c700476989b601f404082c3042a0a0a369c39707f5136e26d86d30f92349c3a3cc790e8d1b4e25f87c689b7136c30786d30be717cc3a6c083010216ec2bd46d389b61b4c41f8d2709821d8226dc6d309b61cb642a84bf107d136e42d880f0e5a0ce430480b500fa020403f8e9303421da426d8c571a4209a469d835b1a551cb6407885b0c123a4c3a680b500fe202c26d872c901f216c70085e11016203c265882690b7120c05a80b309b60d3469d885b105a1334422485b898e133c42d472d82da331a369c7410da61cb46c784c1105a020c03e84151a960e6c6edc8390ac620c26e9c0b30699363e3aa808300fa352c20a875d0736158c3ab4cf583ba0db2396cd270672020c03e808100fe06840d181d10206047c3c78dbd0d221bd4032872d10a21ebe30685fa8da701f403f84c30f5e1b4c67a84c31b1d1b4e3698d8f897e1d42369c07d00fe0ce40d18103023e12fc392878d0da6363a6e0c2d10b61364603e807f19e920562c685aa8da71bbc3458dbc8d1f1b4c347472d8ac615742b4872d10be1fe46be8d91102936ce10c82829b570cdc03e808105960a126d4c2d9020e0bca6cac07d00fe068a693c33900fa01fc6934d9188da35462f28e8c8f5f12fc3d74d4f84d6099c6264d4d8dde1a2c72d4cfd987209a467e4d4b810601f422b84129a4f07640d045dd8bba3772648c16d107d1d063a08c91003a04fc6938d458ec2130441f4d4182da32fa693c0b50166020c0408e930c0a18e42bc4d0d85860a123a0c01d027e1d0433a4c9f8ba2327a681c69d0d2933de6e9870298d331a41874c9f861e17bc634c6270de91d06059834d0e811d0e23284128e83324400e81370206327c0928c6902361d0c2608cf30e811d0e260874298d3199c6488c690ea1324600e8c91026d33d619c81d1034133ce2e882dd05e61b7c1874cf188a2141a672c5d105ba37ba66cc07d00fe068264fc01d026e31e43a38c919bce04fa368c6d10e05206619b881899130e5c0c04c8398aa05f46734c7989821f1a63bc5e11c0131a603e8c6918a205f46714c6980fe32fa0ffc1ff0402171a62fc5d30bfd) (q (ReplayFast.packedGroup 6 0x15c74d8d110fe9303e6078062a0bf0b74186505d8c1a0b2c2d54e3f8bce38fa73bc14320b938c604c84149bdf183c71846178c0e39da0abc0f102ad0eb60d38dee817f01dc30b40038006003420f83db017e0eb282ec1a9205900f601e8070a0b7038c72a505985b6415e0838e12a0ab0a7c740505398e62ffc0a28c928593132c6fb408f811e0b22828c57705421552827c39b0cd9413603e808308293a7609a8e9ca09704d424d9029093141262fc85b09deb406477a5047897e2d72097c12f0649411616d8624a08718346c54e418bce08ec7be45118a223902509c561142541062e185bb064540fe1198202a07b0c94191823706913fce2e58ff28a8b15142e3503b898a140a81cc5e70aa1144e28982130a51400605781e890af3d9c42b8ba2901711244054fa58bd23e922ecc5d920013bfe08b81d3033a33f607f847a821b0cf40d281a1021a33f2732ceff1cb5319e6338bf31cca2f9a81bc3a7173540d613383509a3316342bb4cff84ce1bfa67ec07f005133ee1509032989f17e40d2426d99fa345c622826d19f130f661e8d19189e09ac67f4c3d987a099c1368c4a987b30f41348cfaa067153c7fe8daca0630a6414f8576a05f0a641314f89809a149a670cf8919c140b6073812ca05704e419246258c4a0bc225cc69d0dca12e41974ff38bb23fca05cc0b9062540a621983c2a04f175c35b502581d602a2811cf310dbe1ada634c5cb18d237f2810c5e72032171a80fcaeb099a2b5a7c6c37505cd358e7c68d62a03b0c9407d85c69deb17a477a501b8af6164413142e785ca0b9c014501985d24062801c05b016e400a80cc2eb0051360e2e58d829c1b172c7065017855208fa27acd3709ea338a42bc4cd16f9208e42b8823108111d62f4847505d6171a80acd770052043c23d50138132104a808c133063d403e5ff808518a93b762e2832091eb3b7419848f391e6240426788f491ff242426388fe9cd70cb47358602a01b1a5c381500b81ea03dc2e35009816207a2803c2eb0641073e0e780bca00b378c72d4ee99dd21a22801c05906920c7a800c5cd17293ffe10c82869c0b119c7024ffd8bca15327fdc13709353fe62e585cf17313fde2e585d1156d29862ac856314c13fd6303887c9fe7174c5c94ff193ee08245314fef80e209227f6c37507893fae533856514613fa61288c3704953f9e2ad8bda9e9317547a44dcb899e372a7f2c4c51bed3f8e7e382fe9b9711a46e54fe193f2082453345b9898a1402259c2090bae3ccc7d982d90d2212cc2dc4fdf88a2118a7eec2b31c913f6e72385fe9fb3177c6bd4fd58162138a223c459088e02f278bcfd51702379c2c78f169fab12942548fd49faf242c2548b809fab2d5c788890a9fa7128425788f69fa317042378f7c9f9f17942e38ecd8a2e3b32747c3911d1d3e7e28c8f9e9e9335fc26786009e6f0d442298f36891f1b0c24746fd8b961bf2367c4531b8116d63068f48838b39740e287028a471b3c6e882f705e2040c2da852308fd3f36237847a9f9735dc7e4c38b08fd3f1e107821b00513f162f3823b0a2e0ed42a84fc38bd238627e0c67b0d553efe03783fa81a303442d082910d0110a62e884289f7b0d4c3828d7c812b02540d24fbb82d6067a7dcce010b7a1a32291c3830a453ede2e28e089f6b12fc5db4e9189963a427d9cdf71bca3cc27d8c38b08f123ce26584cd11e521de16c88769f5f12fc5d44fad897e287243bcdf510ee0bca7d5c3b107013c461c88f70888b1114788468f8d1e148a7d4c499093610cc26f4d839b0617ba7d3c1c111393e9623985c69f47011c0d14dcd88d2131c6e64fa18ba62d0a7ccc5e51f313e7e11a85509f3b090c1fd454b8776152a7cdc5e71f330eec2a84c098a1a30227cbc2251f2b0b642e8830c8ccf199c6cd474380fa020c05580b50e853e4e74d871c8a5b144c108852c9f2312ac4564f8f896228a2520c4a1144928d651a8a4d098e290251ac4cd099628d27c6c4af094212ac4714f8b815607a466c4d639ac612a42588b3e9ac7239c25288f499d733ac6b184f519dd33ae27784ed19d53e262788d2c9f0f33b46b084f11ac93e1606c84649f070acc1a84f818b96384a703c5e7047614342a645b788ce16dc7034e499c9217fa2fec4cf0bf93dfe2678e8c9efb15442a684350781381e703847e9ef711b415b4f798736203a7bbc62107f13c361598f0c9eeb010c04d4f738dea35e27b8c11709013c4e2658f129edf041c0db8ef89edb102c2404f6b8bce14642e34bbf975612fc5df4f698086035c04d4f67899e132c5c34f659eca2e8c26089a09ecb12fc26189969ec7291425f8a4e9ec33d8449b84c114853d8625f8935898624d27afcaa5097e2a6a4b5cde7168125a64b484bf12d53d7627583529eb735dc23c4d6787ce0f8c1eb8d669eb3133c5c04f57894a2e027aac513042214a2778c5e50b8d13ce11a85190405139e77884f309ce3d4e1a98e471bed3bc66bc86a70dda13ac7784f51809211fa6e0c60d1b813c3610486bc892b3c3424a4355855a0d52214c2d90dca10a27a7c1bd1df13d3616985b09e97115c7834f4985a20d9a79bc57f1e6d3d1e7248f049e8b179c1924f438bc237fa792c5e71e493d061048e119c2235e279fc60510f93cf622b850486ab06cc1aa4f3b88ae16a2742c2d31d093ce622985a89e6f) (ReplayFast.packedGroup 6 0xd3c0018085001e21b2042c219006a3a8429940038e9a049c3f580c911061e8c3dd80b30faa0d140018085055a0d44648906a810b1e8c16c807f010a324465c408580fa0204159877705060814727817f0c49000e000874d024e1fac3dd80b3068a0324441800302821e8c040876104da021415987c90eed021603e80811a2e1af46268d4f010909b63f587a3016602ac03e8081055a0b5435e833f040a0a1a064c74d0f4603243dd82c70eee020c040883f00ca15ec43685090966221a064c74d07ea049c3d180b300fa02043ea834501920a0c19f82050ec2324472740c98106004c0408777019209b21fac74d024e02cc009801f026e1ddc1a2826d028b0194111413780fa0204142412780061d346c88d44800700043a687a30f76013c041807d00e60074009873b026e05143b08123020e049c6328c6f183631c40758002828b00043a6873b003a04dc0598615028a0d140a4cce30292322a0a2c7eb0f461eec39d801d026e0fd43da81971916051463647b59b2a1f5408187b5110d049e027808300fa01cc03f8c7b198630a46608127000704a41b980c100560f6c0018c0e8fc7332429d8cae8e9b1d342fa47b58bae36f473c868902921a4c35b46cf87264132299c53310f202cc05582d5110608642af852f07262012299c0b3015601f4040887d1e7e17e47ff82d4883f0cfc66c400180ca00021fac0b3069509b603e808104d900d603e80811b650006059801f0002107c1fa886d006a21e411f8557213e220c05983451b561ed201ac533003a04dc1fa873b0f76020c03e85311ba61b3c1568247048a34d430a87eb0faa37e46998c8b18a2342c6808373024e00d2367c3f51ba61b3c441853100fa02043f182650506090c68d86691a151f8e3bb84db0fd60acc69247b581661ed2299c3f510da14cc43c806f100a159436788828f6b136c1a246cf8102346225bc4b7107d14e62df8ed28a67156c037880487eb1b74041807d1b86104c82683f50e85107e715841e8977212c25f8830883f21b420f8883001f155c43c85e70476003a20fc00110da221c04180811a3215e42bd88790afe17042ad85d3100a01bc39d841f0fd6352c42a81c11fb5107e168860d1c9616c2195c0b30691000600090c5016a02cc0418081065621e479f85990af10cae00090c517f614e429a8533083e156c2ab87b5100a220c36788870faa02cc041808100fe0d245fb8c0317e2317c19587010dca12ec41f47b59c063cfc0598349016a1664603441f816a02cc4368e030692301c79f8598800343145fd8bf50a76000404180810af1000643f87b50bae02cc00f823f016a020c03e8073010201fc2bf85990002107c1a690b70fc63f6c5f18bf117ee069c06182930db52fd6059801f047e0d345fa50c7810602042bd50c581662fe486285e7069943160078bf9016608ec1a64d0d82fa071a30ac07d0102136c19b8d0c84530cdc1144551847615442e18320806b0a4c0f780350c2918e66a58638a18721b42ad8557100a220c860c08300fa114c2094eb78bf20b1c2d840a197d202842094ad9821604c40b2465787363adc32b495d92ba2b6485fc4c312b5257626084bf12b926664cc84c3174942f64b484c309822c6a032c081010601927edcfdb06a542ee8358352a173100420750b79b56136a85aca6114b2157452d50b383b2140a858c23f0491415645d820912310b06160823704a123fe82a85a891e723cc47f8912a15f14542bb4f279aea0d4412a8f26a15b0c9480e882702713abe10c8eaea157036c0f14ef59dea00a282ac43720a942a623685e90266126a853c4cb1d19123e2ea848f0c01184e2368612a14b19d4851c04b08f1346628a8d18a1431634053509f9a6614ec6854edd8b7a3b72031c0c100c5427621383c69bf337e46ba509b8476092a84cc4ff01c6140a84bc00f0b3139a6436877704121e8a0aace6902aa0524649509581d604b2849d00b024542462cb82610aed423e19c81a0a11b07fc131426984d20a3415a502d87de1b82612c07900ee30927c3c52521050de6013802505da0de2715c5e30be933ae19f8f0e8daf26044bb84cb12e919ae30385068cc733ac7c340f981f204e230cc0db03d110b6216837d06d50c4629b8e2b0cd61b5c2b5405380a2014c18846158c2a198a235c6490c3211ac816508b81e204ea844c13302cd190e190832504a20d0c1678642a10f0aa47615085a0f640647e15083809a088a840c5e10be941fe25081c4a0fb12bc3534f0788ba3c1a83dc517077e1542368c11f17c91b2636886008ca3135c0b886510d9141e62938407203541de11d85e720eb14542a65073866a00c2838c33520df087401850238bae408a67bc5d719ee37da721c07f01c6390a100c263040215d21afc35f06b30d642fd4ee18a1e3b82836c50f0aed41ae83586aa849b088c12645b7872216da420c5cf1c2920ee102824e9047175467b8e5c900f20ec420880710461bf2403c8071077210441d88211046205a41dc7f5099a205c25f883a908321043fa46e381821b8a755ceab0e01394e6f28dbc980332547298c00908312fc42048078fea1284403506b8d3a4192834c5bd1c11419e2ac8728900f12fc403506585b60cba831c39108fd208e3fa8823099a132c40350618b8616ec192461f85b6187a688c68b05b616dc30f47f580ba)))) (q (q (ReplayFast.packedGroup 6 0x30e61548250985306dc7de4c1b8c163cf230ac3370c1a1852608cbb902da26da0a4c14917f1119621584648def10ac19b85b50896038c37b4c0f8af615d415285988cbf183c32f48ff91fe16c2337c0790cdd13d627a8d388ccf13fc3338502980f03840f44c03893603c47fd42a7854e08fa5fdcded06190dee6fe86fd0dea13ac1bd4bf7895e37f25fac16b21752fce1048bf19a9a37f25f3c4ab1bf91d363a6854c97c712847544bd596e62d7c2508b48833b03fc0ce4b798aca158c5b940358c0a00d25b5c3930a5d2da602e8f8c910f02bc0f0488382b60c7a43fcac503822ae243cc0ab03cd21ce1198fc281ef03dc785400d801a0c7a219c1330bd208ec2198d87064a126c2e183bf1f5240840ee806902cd021608d847b0b8a11bc238808490cf0b9c2e344338bca08ec70c9011026617142e18499093618bc21983bf017a408414e8069007e092242fc57b08160a1a428c85717991be637c8c1110a2159c2b08bce90a330444288bd490ab01bc12948518a3e30447f3484b804e098c1528ec6907311b42378e40906b3cc4418cde51e09164630682cb0b61160e2c88582905b0e7423f481f866a41cc0248e0a8fef0cfc0cf47e38fc6172c2e68bb30ba22a8c2e78b7f0fee1ffe1dd87f98476153a3fbc5cb0fee2eb42b38b54807f012401f81648fef172c2e88aa30b9a381c5d947e38b9a172c5d9858d0fc51fce16381ca8fc7172c5db85cd17661744551823b0b9617345d985cf16fe17242b18569175a2d541dd8e368f770cec10a80308f6b076c28047a3804a005c091479d88a2105a3cac32320c51e365bc84cd173d1dde191847a8ee70e4420b4153a0a61dcc632815317d51dce0a6814717cd0c8e2de85c50645186e30783390c351856165836686e70a4c30a415582aa0dca3aec2d920ad1d5e18784871bed1d5616e8129095231a23a8cfcb00510366207841501b2026a3a6c5c30b760c8239dc2191d411cd619a8e0a8df338845b48b6b16dd10c62cc84310af51b6e20080a687830dd41e046cf800202f2323c0e50d9d1516323812c8a87150c2a485c68a8315042a246cf853e39522d3c01700e111962d384648c8f191c73a46778a2a15c42a64435886a0daa006c24506c9002e005800d025a192c115463b852a096c33b858a8c2b01e436d422d9b7e08b22f9c2670cd11106220822a8a6718ec83242d385a616c406f8252897701ac1ff44b7935613045d644b39d86094a208cc8509da321a1b9cce717e6053463f426d9af22ac212cc3410bf5093680c86f880bf017c14341458b1a41d2086c0df007903be5148dbd158903262ea8fa0810b3f1c181402187be35b2000c065000100662368ef080270fbc29340018002020468c90c10031003e35883508003000412c8013010a003c009807d00fe00840ce81d301dd008608b800e8033000406487f90ac2217a009c0130002020c0328e8f1062159c3f940138002093441c85690aba1fcc77e8834801f01941b98001049a004c2b1808504da0514007401384da051400c807d0042004c00f8411021a1d5a208c37309820932136c37304da00043ce85630f290dce0a2826d06e50fd66bc8dd91ae90dce00c807d0042004c00f837307ea04343a884bf08210fd63c684bf1a961e3a136c26d21820fd2208cd4b0ea90fd613683f50fe612fc6a587f687eb09b400085671a96019425d4373898613046a5882c84db0194000826d0ad2158c3fc8391209909b6000873504da12a4258881f0b1e2002136c14505de20e405980ab00fa004c040801f00fe13043ae841f211e41343b982d50736088c61e41458002051413683730d9e20042b08f7910e50dce0a2826d1072000443385671002020c03e839108221144077426d828a000412cc08300fa158c2b4855d04b209343fc83910822114425f884a84b31b3c7bc87fe849b376c00041458156352c0f4904303c5017e009801f00bd049e19e811f1b2903be25f8850819300042b385590ffd0216260875c801f006403e80210026007c0864001801e0004396405f858e088a000c001016a008400e8013003e368c695858f06d5013e2fc8f8a801f000405a8021001e3a547ec836a806b0b1c2d5400f8c6e21e46a5804e80070b4401b4001800218dc715887900ca430a000c0030ed218dc000805f006a003c3f540358c6e02cc00f823f0006000402f807f069e0d1401a800f0fc602cc1a78345010612dc69a400f8166007c11f80ab001d00d60598003069e18dc00f823f0002017c0558879001f093c128821505aa18142f940038002017c05a80b30e9a000c00787eb006a03242f3823b010a153c1689096819300043a68035001e1fac02f8013003e0324168814504a503263a68879009f03244414035800600043a6800f0fd6017c03e82c31b563abc128888310da08ec2ab8878801f000c000874d00be003c02782c7026e00d42fc886d0b62030443c855b08a62012060c23b04a1013e00780811a321d3443c806500021d343bb87a30106004c040801f10da39a4111855b0a16221c2bc857f0faa174c1a7804f0166020c03e8073010201fc16d834918be33e461c8d07195a34243808259018200ac1b986e501de303a007c34f000600043a6805f016602ac441800f05aa021443c80c98aae019443640858026007c2f3823b1c6e0932007c74d1106) (q (ReplayFast.packedGroup 6 0x108c14a814b2049004e126888702160b742fc80f31d2a21ec241833f067609942e88283075a14941d7869d1cae06140d983531fb6173467286ad098a049434b84ff092e369c186845d0776004c29b8a6114b1061600085d105ba120c2818507098a361470b85cd1ca233dc14580cd029633e432681850b250ebe2fc86ab0e020d4c7258e16875b099424180f3110e09340858283075a174416e85f906760ebc25885670b261aec70b84c50a0606cc1a98ce50d561ab4367c69d0d2e192c18646bb94be1cec532459385ba1c04381869d0d2e0c34325830e875f099424180f3110e09340858283067e0cec49884c1144d0eb619d85590ac23b8451542838ba20b7467982f30d121a2c3498e4d0d563e5472b835306a20a3c1d680eb02960334096864b0c9a06162ae83ae821709342fc810b1d2a21ec443833f0676099475f892d0d9e19d423681810cce131470b8f530e0206cc3458507030a15a42b1828319123c8450842839bc2282a0c2c4c51c2e1c1c35887030d2e1c043458e51055a3d4c0d9800109060a0c6ed86bb0b5606145058593142524b657f8a171df237840d986890a0635fc7f2428395fa28547558df6849b221c19d810b067e3a54141824d127e13144968ebf1ba6254c2608aa0927f17e428181b31d7e39e4496ca01098224b243dce710aa60c4c262833702160d1c02e805b110e19d449f909f10f524fe02c80570676040c75a893f02ce06cc7a9493f8f4e1dec6e987b88217042c22b8eb7021511d62fc84271c3d042e2fc847503023144854837509b2042c2c783c2821711d4854818106ea19d408585e91cda346c23683371a1600a40598349047640422e6ce7906a61aa46bf8e17112911d623a888701e60cfc19d8e190b99225652584c1127d17362f4846d1a3619d4081812301e216cc24c84c50b9a22546e9892f1b7a39e4344868b036e35fc35589b30c06250e2cf8350925f241c449c4c11125225644a8889098222c244ac895127a24fc25889310ac6157464483bb14b122560db84c114963c8c70b45cd8b9a149629289408b9b19d4081892f0b9a2252497cdbd125e26dc258858f130124be34586ab18c91d1e12a90ae88eb0cfc3a384748203170c2e0813502011b3e57184c112c911d623a85e9067e0cec19b90031a3619d43d18123203203c481e4475867e0cec19b81330bd2346c33a81811cda381c23a882702461b3c80c4887866e0cfc74a8887125e163c7bd89670ace25b2497c4c10b1e3dec58185671639221e4b884c116451b3e1ba90a883b7165c05340f580ba0ff43ec40f381e617e407a84ff0a0e136444381330bd2076c68d81811cda42a41ba86cf02b302cc80c8158910f0cdc2a1c3471a710a0e53684c11285093655184c112a905f61068217005105662f48e3d049903d60798141067e17e4132867518a206040ba84f9081a03d40ac8cc519ce31540be900e81eb19d40ba8cc50302103407a8c5483f707ec2a1823b05d903d62fc8c5109f205042728483192633e4324865b1a02339a079c33f06760cdc2fc82831a3619d40c0812301e203cc07a8887081a302461881891955221e28388870692332a07ac33f06760a0c33a8eb5125e17e468d812301e2302427f801d01ea3a4c47f858f1ef61be4641c515003130266cb8d9a925f17e40c08507081a320a2e6c4c1121114962608a4c85070cfc19d83370506250449785251d2a24fa292c5f91ca50a0e2fc8c09067e0cec2e684c50dfa19d42fc833f066e0cec69c862f03c2141c1a482ab053a02dc05983470bd2110c3d1846d08f2346c80c840d0246171c1418e9d0a4a0fbc74985ab12fe26a42b289b2981317e419f90991b3e140a2e6c96505b611b468d86750206048c17980f101ea1a4437a8e550b663a4c4db8d791c2625542e689b1077630244c08567135539562e485e10bde26da6cdc46d1b3611e2729cded0dfa392e0d9903a88330d4c35586ad0d161bc420c4e478ab2293a6fdc1071bf5388678e8fea9c3317e47494e078b8640f26fdc1b71cf137b61e48dfc9bcb15fc15685aa9bb70b648138e5106a6371c1798e77019a0a3c1d7864c812f025c0914dd98ae6171a6e9ce531c2d372e1028e4e9b7f05ec1a94db39e36269a325ce57065a33e432586229b5711a4267848c9b23215c5dc4d87821604640144d01834e3402382c0e31d4509a60e08704818b0314134408f8672023a232c0e508c935b63078f348f6b183c859445f88be1ed26a7c519212107de0fb8f868c330b2c74c40638056018a0adc15b0c3134ae2f2907a8bb317ac2ec4c2580ea309268dc46d21491076175901c81a310740684d178bbe1532686c5d51b9517662e585d89a170ba47b5408d811a3b9a684cb3d16aa13345a546e19b5a1b8420944b389660942683c0491bf534060618d0c99f306b484a4cd98b7a3b3a664c60709fd10ee08e810f1d990226044843a9987046c33a470586a61c145fb4cc19c1216f46ff4cb98d2e0c3237bd05d0dee1642657c129195900be1ff802f07f932b616e882299230cfc3cc4c87837a3d4a23ec119073211f2642c2dd0bb931fe2ea83511c8e180263dc13901e23a5a419c60f067220cc30d4c71871211e2637c11702d131b60818fba892b17941dd8494801f003c37a4c65836e0d4a628c613189b19d4236866708f130f682f86691ae9) (ReplayFast.packedGroup 6 0x285422484012025015e3058e1c805703c409c4011816e369401583fb002100ae1c880108037183c6ea4011816e004400d81d90fcd006e401805b016e0b4405c801b0e6215a438e401b80b602dc09587f5100612bc69c4011817200443918708802300ac00880b708da006c02d82d100ba016424d85bf0bca389437c401b805602e4056805d00b2015c189815503c613e41fe40118022006c05c81230cea00ae05c802b0022006c091806302a602e402d80b705a21cc43698f9282a7004400d80b90056048c05c873900c7016402b8152805702dc02d802b20e241cc71f819d00b602dc168888102ca21a2015c0b9002202dc056805b0586026c02e805900ae3a6c244873910421ee44018129191e2fac60f802b00c618b435a8391191a0dc41c24489817202dc02d82d109121e1c39087310da71b4c2b187288e4302e43c3805b016e0b44254881b0da6158c40844898172004405b80ad00b60b0c04d87830e121c8405b8c5509120d6c0c48ce68f07016c02c805702aa02dc1ad8d38833b087405b82d10f2e1e0c0ce87978ab2158c4384783816e0b4410e886281731e0c05c88068f23081406547878f0e12c425287208f0f1c7425487f08c830cd40e6cc150601016e02d805704a1072630783390c81027e0e6809f03911b4e02e80570da51e0e05b805900ae07740b3477b9d7235ea397c5c508fd1c4e2bf8d828a77345429d8d5e8aa740d46ba43fb80ba015c1fd4497867e0a021a5c2b30d790d166048c9c833b157442e41658aae21d20a6c19d0d1903d615680cb867e1f3a05bc14d01960d143ed873901ea1c8405b90030e2503d62a98c8920ce1cba065c0cb015a016402b816502ce045c0f340cb868a016c02c834b0f061dec3c3805700b20d140b381650366040c07a80cb1df21eb2065c1d300ba016402b80cb092d1e1e1a2816502361e1c64485530f2215643cb477b8f3e059408d80b720061dea3cfc05700b2059c0d9816502061e7a065c0cb07f91e7e07a805b00ae1fb23c1c05700b2059c0b287db02361e7c0d9810301ea400c77c87b88697336470440b7816e0c241a58488829b016402b8155016e1e0c184834b1a7202dc3c183090696015c3fd814d17f11e0e02c805702a6040c0d980f50f06400c3bd8e790f4d1fee02c8c8a8f070504056805900ae1e0c0f0811f02a51e0e02c805702a916ce08f833d08fe1714180434581ea016c02c834519b21f9c2d981b300b6015c23d810302361e0c3f6c3530d561a2c41d82f68b6703d43ed83450fce06cc40180ad1f26078402c8e9b00ba1fb4081811f0f06106425487f10bd216ca3f6ce9b0cea3ef43f847e780b2015c0b3805900ae05547c943458fda02dc1a28e9b0fe2122602c87e71916122469c47ed9d3602dc02e805b0696154c84f87fa8fcf017469947db9b86420440340f58fda03d43fa80b90fb6133440b907f0fcd1f666048c9a81eb1f6402b845101e932660258fa282cb015c02c81648c9f046c60a864e992715d42bd82a5211932061cb866c98fb15fc41a4c51a01611dc6834afb804a006c5f283f1006126164c78985099e268a521c59d0b4634ba51acafb0aca2b2a50ac07f01790f3e51a8a15148500861e78020988f259c0b68b02985b01d403d8c2c986326dc4cb84cf131930467d28ef49813302424584871ab530266ae84891ac911ce6a884731e012fee22e83f695c7385c5eb4545a0b2296a12dc1ef0526096a0d6c14d0a8906a657181ad0352329a571cc7d034e3202555cd730aed285e6d38ffc942b295c2678a3694273d645e049758996131c5a4493f8a3614746c349319af23604782414f9ae2167c6964061868e34da016c02d018e053c030492d80f20a3431e44a38906358c5ae84a311dd244e03c8075188d021e2e2846f08e23f1c04348b19ac623f45a384ad170d225624284871931221e2df85c30a9921ee2098ec1081d1aee1028e5a8d37097c28e903e8c9b11c4091409788e2025a2f6cbfb06a517362608a48899306f40b681ba875f13045224295898622ca085c4bf1161004e0858013067e38647b241bb8d36395a085c013066e0cfc08590bc830b11b423c90a9075e184a085cebf052a042c2648185098636f43448e4d1db21a2c3558d7f1d36099424185cd002600042b485610c9a12c42f686bb1ba639e483283510bfe06ac0dd816d0dfe0a3421188290d011aee555891308662f1a326cebf052a042c0c28e1509821f8a0c2c4c900260cfc0c282951d7e042c6de86910dea1324009833f17ce12fc4cc44c9867e1324261858f0c6b12fc4ba45cd9b7a1a4437a82831af113262648013067e17342608c8912ed1736264801319122d2a264c013067e13242c9c99b09822e72292c58d1e711326009833f0ab213244ce84c1173d132600084c912ee13f62608b4a899311b42f287f5030219d41c4839907763e7c24d80f100510ebe1ba9028875b11b433a90a90c6a361a14ac013067e0cec7b0428ba03200a428e8826849b132c37e41858ace15844cd873b1339042e19f801312b903ce16e8d790d4e327c37786f5028606ac0738e770d3a1ac43248d751cae0d4432d8079051a05ec27e80cd015213240e340139d7e0934443810b05ba03cc74a8483067e0cec009889505e61a243458d7f0d2639343558d751cae3b6460885d71cf217fc6fb902706a2))) (q (ReplayFast.packedGroup 6 0x2c3c4c0861905e606ea325c69d02fe395a314ca8f128a29dc45886290c320d4a314c6a91afe29ac70b44d785ba17441a98f531fb633940dd85ed0d56156421184870daa05b434e84d71aea1b2c311c6650c4518660d98c5688cf1a7432542f382da2d52141cab912ae3b945624087810e410c00740bf9bfa1bbc34e8a2717e23d0437f8205017e274a0fdc00f0c1a03be0ec885a817f095430c4087801e26fc141862905e6021c582907f1602379c46c84af1c36132c581408785ba17443fb80bf01de379c3468467010e205c0fd832f9a12132c2678b3e810f1a34093808681df016c33a8103023e03bc47388ad1ba613bc73c40ef84d228a4679814b1cf102fe16e81791af237b405f8c9f0dde06cc0a182690d161a74077832f067a047c7dd47f796ae09a483f866792d623a2179c9bf0c520b7400782830ba2182c3f387f711b21d54580846d1be619d40c08a1b02060bcc33347f78c160b743fb8011182a363442e846d0cea06040818667098a33dc7a98dd3029622b242ec85d10fe226447182092046121c7d9487f85ba1d544e8820915091fde4748755168211b46f98675030228ac0818b688c53003c4df8283157218a4562907f1582379c464887f20f918a655c85d10c161f9c464801109522b042368df30cea060450581030cce0b64179c2f3098a18a43444283959a2d9c587828316be1fdc2578bd51bce23c23fbcd790d4e1bbc0d981c10d3a23c472b811702d6067c3fb833d13b23d045194283959a0b7430587e711e230742548b491be619d4519810319e60a0c0a582090c49307616e85d1193e1a9c09481431692384c6f98a32950b408c0a58624817f0b746bc8e1b126237b464f86ef0dea108c34e86b11aea0cbc1a8828d017d29ae2628f4a80231a9c37e81b3002127fe19f83a8937f003c5478a8714ee26fc542826920fe23046f38a80937f2a3c535860b0fce30544ff8ec5137e11b433a810308f22da633384c51ba500462628c1a801f003c008880592fe0de62608b528023003c37c8b6516e60de45a98a3115962a3416e880516d22d1c2368de700212da62eb8ac3899e11a40fd48118252208a1bcc00f0257047c4028ac2801f003c0958ee30ac624fa095c869001f003c09585630f0e2d6c25f8b5082571e1c06bcb57008f12fc5a6400f833a04ac5bc86f901ae003c2b18e2105ba172c0008047022e379c23d8b4516a2119c26781fb8d9214847d9404791da1d540fd8b44801f1be400080d7001e011c50a881116ad011e1bc81171bce074c23d87e7090216f42e0846f189e011c7be82350b7d0de641d81fb88da00462f286751a3606041bc810f180610ec00881fb01b91d1e3a386fe817f033405f40d7833a04ac00086f916f2035c19a864f183e158c4768755168a11b42f284790cea346c0888c0316d20efc02e40d7825606745bc8c1d0df2000416e85d1182a307c771856301ae0dcc61c85ed1ea63f6c6728225098a15fc0928487142e2d1261cc1b7010a23b260fc869182b049c08f8ac29823183c67a437385ba172c4988d790d4e1bbc37686f51c3606ac34e86930d62108c6ba830d06a203341b9400f82562de45b18b07126235e42cf800e8f6b12d470d478783b2349c3c387b497d73c7c5a6412b82562a1a5bccb6716f22dc22cbc5950b2e02f21fec3fd014d0b3626082cc9587021c23d49bf93fe26fc5358ac304123532561ca8d118235f4540473188da1cc2541c48908f528565b28f1516ad24fe2608b50879306dc1e448ff92ce130c58248b189862a12440c95709862b1243ac94509822a0a162c95709822b0a15dc2bb058a02f2438c4c1160521a64bc886789822d32431c0af03cd217651888ad0952289241dcb6511d212a45a048399e623784102810306a920ce5a988e509522cf2410c1c11c5e321240dc1ff02a5205e5208a28902312844b54355909a0d5406547ed8fda28c20a9c33f02a5037612780dd0495201e127824b0082037606e8070833b06745654803853e30e23fdc43b0a991fd622385068fe3170441c47ed8412275a3f3ceff022e074c240840d0a0d1b4e16786d28fb7077c2834011802231423dcc0111b1d1eb60088c1088e7004423947a7802224fa1d6c01107590a2e008828a8f3f004468340878022021a0bec01102f91e5e0088d8682b300440ac443b802210ea382c0110e091e1e00888328f07004447f46f780221bda3a8c0111d09021600880848867004421940f7802203da39cc0111d991cc60088fce8e53004484247238022219a2c1c0110b051c860088e448c8f0044323471d80221d42384c0112041106e008841a8da7004474346b580223d6a316c01120b5073e00881ce8b7f004480a42e780220b9a223c011088d15560089018888b004422244f980223f1a25ec0111d010a8e00882a286c700441b140cf8022033a1f8c01107e1022e008808a864f004419344a380223a2205ec0110179126e0088d84805300440144489802235da1fecdad0aa90fee19e85fa870b004404c884d1cfe38c472181a286e30d4412a82ad0f910dbe28a905086270ce425e42cd89862d2a0cecac70ac62b220b2c1d31099054e04c828682572a2c2b18a8c81af2c2c2b18b0c817302640d140b7a062035c16a40ad8b8e018e008836e80bb00447f1405b894622c202cc0110132032c15e82cd0346) (q (ReplayFast.packedGroup 6 0x15442b4835b008a21a432dc5e7047604bc0ee80011f8a186403785c1049e1e7c0b4455186b61544317c98709822dda2a8c56906b61544434448f899e11a41928125091d15461ad85510b7325b42608b1c8aa30d6c022845f0aa212a444785938982240a2a8cea90dea1ac436b8353135606dc48d445f9f8a08ec2f3800100de04bc060824f02fa0a7416a8fd508bd0a762f3829c87e708ec2f382e3064a154431781e1027239bc1a480f101820aac70587f907e617e4283429d853a0a7c3a6412f85d604ba284c6831cb50d6e1ad85eb0df201142ec850917162f3c5eb80451752133c2c98917095235f470686ed0a6a1afc6d545098aba2e245e987870aba2cb4284859383a601bc6374509922a12a436b435b86b62f5c5c585cf008a000411d803114b6164c19c860f03b208f41b4836d15de0d0c16782db017a2ea423484cf0d92142472083bd2071164e1ad8b8b0b72245c2c98d7c8b730d6c5c5804502262d8c2528ea90b271bb45d48d7f17ae133c571435b808a1e1c1ad4363899e1bf211ec33903b2183c1b48343047a0db21adc0450ad20d6c2f5836316f220ec36b8b0686c701141ad859306c62c4c5998d7d0dda3d2458e4363808a0d6c2c9865b0062000436b84a914722b441c8875908a238241fb8103023a12241dc8dd31a9e0d8c2dc465b808a0d6c2c98001171e173c2548d7d0dda1afc5d6846907221d642288e091cfe0ffc1fb811d091227cc03683a1082e353c15982d5091a063c25a8cba8b2700c445a891b11ee240c46784cf0ad223a46e983f182061d621adc0f90f0e044a11ec2cf093602f41dc8def01161fe2089c1d30476179c0008fc500de05a40898555102e0c82022c1fb008a2ef42c9855d1776011c02281fb177a15745dd80310b262e0411e8b2500662f044858d7d0dda3d245ce423d808a07ec5de8bc11e2e1b5a08ac23d207100c62f38115067a0b8c0008be515f600c411d83f1064a34ac09c4045808a3eba0e2cde7171503e608b87f108f5011e00086d4808b07ec368855d008a12fc5d340458ad2011402380698a2a18a2022c65b008a15a40fd85eb0fda01a425f8b7680d315a43ff8f6300d20714579406985b6173c7e2823b0bce0ce400085ef1c261bbc081868b1cb6081484d824f00d61554190832506b603e40cf40458cb615742b481fb008a128438981d100d200cc5a040458bd6011478886f8808b074403486ca806708ec2f3833903a201bc060824f058618642e085190066011408981a48c3301bc30c46cb8ad21b2c25f8a4480d308ec2f3800102661ca4089806902bd1b2e11d85eb0d960814127806f0fdb2de483f8b408d971b2c5c78bf115a11b2e5f186ef0d16396c83f8af28cb715740fd865b15da296459687ed122a12bc0e086cb171220ce2f587f78b1e1be2365c55d0b9e2f8c78486ef055a0acc34586cb13d91fb62ae8de7171212842f586f900de173c5f188410dde040c3458e5b040a094c1568f09036605a23c8c79f08fd1b3e25f8b1c8d971e4472d465b8ad207ec3fb87ff1066196c36586cf0fda297a419c5eb16f22c1c13488e88aa308ec18f85e7200e15441dd81388fef08ec0fd87f71dba1a323fbc56903f617ac40b8b790fee2c1a40bc06f1cde03023ffc5eb0002285425784a111ee1b5636a86288fdb070420c835302061ab43788be30cea2e3a367c6cf03821b2a389cde717111b5e6fe86f50d62250c6c146d5887619d2367cd831bfa167c73946cb923641fc6c188f70afe1ffa32dcb330cb623743ff84af0e25196e599907f1625119e171873508ce192e07883248c6b1074815462984763e6a30cc5e7047603042a682bf0b2a000412882cf0179164e5ab85438ad22ef20fdc1fb0b2513f626684a11c19119e27c9072859b0eec85441fb898612fc4c841c789123ec207ac20501e9070e0088805002202fc0fd800f8022003c05fc0bf16b904ae16484cb0e023d4c7288fb30d3a070c0028d74817f12fc5a9400f8022201405f80111462003c3058b73161a2b2c54682dd16ca150c3f388ef1b1a1fb454240bf80222014008812a810f1634375401189fa0b3427e800f010e00440e38467017e42dc260860d0c32115c311c78318ad18666b68c4d106513f600780870022135c31a897689af1834162c2d1039502fe3068dfd0dde1a7427e82c51c36395c262816d17d602fc32788e50eaa2cf462684c309ad13f630689571c36131436b8d6d11161d54626897288cf021c4c084c116a90bce0ee8c56850707741b241c7810e21d2008c087001e18a41798011038e220447f82830c32119c0de84fc89af05b45a5446785ba17441a98f5319ca135c2f686ab0ab2121c13484668c330b742e8897710b609a483f84ef0c0233dc2ac87010d9e1c0a141c97916ae06f440b41c79bfa1bf414186ef0dea1a743588e570dae05b45818de91695004631480110d96071c4388966838f182c27285d10c32071c26b81b30a061314300864b0e01071e16e84e50ba2216c0d98503098a18047288cf70ab21c0438180cd0daa052c34e8697038e35d418686230cb5216e16e85d11ea63f6c67285ed0ab213142bf8125090e08944bd8a1712e5186630c881797d606ea365cab90c3229ac7a940118c1637f437e86ef098a1a743658e570022311a365cab90d8a1a9a179cacd13020bcc2618b5e85e7) (ReplayFast.packedGroup 6 0x17bc37783b914ca1b4426189b087731a2c2db83b884f71564097827b095e12842c788f884f70dec2ac815f025e237c55e827b14461b44261896e84f712bc2e58bf117ee148413d448f863200c2231c03105820c66229839108c50b166f48988858304bc2ac856702be2c245ac8b6d058209a447542c1825e159c2ac8b590ace1564097907f030a2d0a0afc0310c1a0b14018854502be0b4430685b100020d0c215845b0179057e0af803105a216d41b2848f06721b9a0afc54500621834000864f05820d0c37b82d10b6200042158705017a037c1698251063208cc0af811904450b062a2803105a20d942a882c10552220a2a8c001091e18b41b245458dd600c228bc56117a513fe5098b9c89fb055c18f44bd8a3a15da100c2010af1123e306904906cd0c962478324897716342d444b9886600a2230c39909751136226846101790a2602182888937004c143448f85c604e40788300891b04842a8447d88d211ec23c838b0f2d11a623784890f2e0e7424044678a32170428b845f8f2e11ea21dc959099e256a219d0a308f50fe601883b780020ece305836388ae188c7a5435b8d8a0d4a1a4c60b1e75072e30581ca847b0b1c01b41f789c613fa0b4c26911ed05166fe86f50d623cdc6c1412f806203e62f3823b028901a61608348806708ec2f3900702720c7a018c033106600c2022c46d000201bc8548de715b211f484483b7076600a443184bd04660942019c5eb006201142b38563047601a41b1893f1dc500c602285590ac600c40198169135900ce018804503ee01142b180310ab23fe45c88033123a12a407c8af4806701142b180310ab217ac37c803300de04bc4d685590ac605a62608bae825f074c63740f981f23aa2089c49b0fb602f207cc6ef0dda1a2c0b440318bce01142b180330ace000411d803101f22d1451e8fc508ce117c08940f9847601142b185670bd608f407c8b7911da12a41ad8b5081f300c411e80450ac6000407c85e704763f1423388b9095229241ad8a6882270b8c63d8324806300c40228563025e00c402285631ff2044c25481070ac638541f9c4c115bd044e11e80450ac6044c018435b88d2179c24784cf0b86123211ec23d006600c402285630ace196c49f423d8062011407c8563025f13045bd40f9808a158c019803101f204bc2548112825f01142b18033006203e4097819d89822c82097c031008a158c75486f50d623194089c4c1120903e611d85e7000204bc22f87f108f611e408c87391c820dd481c40318476179c01980450ac6159c2f5800101f2067408980311b6624f47e2846680630004018823d1c4106764c5823d1689044e08980f9006601142b1819d09521e1c448419d81f201142b180331ff206744b1899508d20ee43778dfd1369067602285630ace17ac000823d03922de40ce82c317e62752089c0f9006601142b385eb0cb63b8c3c3803281f300cc02285630ace03e44c58b450062044c51e835b087615fc2b18b7b11f63fe42b18b99162e2b5416d8fdb1cca17fc0a885210e0212e46e9435b8ac600c451e8ff90bde1bbc376868b02d22b5207cc033008a158c07c835b1b6622446be86ef0dda1a2c1fc83f312790fe62b188910952173c0b4896286b701142b1803106b622e46be86ed14923d24534435b808a173c2b1835b095210ec482857f08d20fe47bf892487f31c0446983b98d160b6c72d85210dc90d6e2e785631d521bbc376868b02d22b7c7a48afc82d338547028168853b055c23d40f980660a7408980f8853b00cc022856308be36ca0b4ce5b0a42187a019c0450ab2158c0198169178507de3688a6082d301142ac8563097e2eba019c0450ac6159c2f5803316b62de45a28169098636ca0b4c23b0bce000427e87f10afe1fec23d4033808a158c0b4814d0066179c000823b1f8a07dc5c2890f0b9e0a742338ae920b2294a14ec563121e30a459441f7898600ca0b4c5e7000208ec7e2806f025e0304127829d02fa07dc24e82d501ca05a423184770f3d07de7e280010bce08ec097806f049e05f427c80c10c32170c0fb864307721fe432383f8806701142b1803306b610cc4cf907f131512362e585e7207215341d0857f091a1b0c74644338ac610ec2bf8432887708ec2f380010a9a170421d847a886705346c1435b808a158c7da8bca84f71bbc37683911a2105360a68b850952243a0a6c4af094223ea019c0450ac600cc4cf898b20fe26d2019c5e7047604bc0008fc500de093c0be80c1053a00cc13d849d022e0532019c5e7047604bc0008fc500de093c27c8032808b01142f587f70b2601142f4800106b62d8c11d8d2b0c5e269c219891709622f5c2e58545165e06dc6f645458476119c2a28aee88670004219462f84760d8c02245938c5e0d6c2b488670b2618be41980448b2701142b4835b12f208ec1b1cd2b000211b433a8d1b08761c221adc069008b0d6c0228363134d1546088802886c713045d440458aba01141ad89a50aba13045d341df83be0b3c1b2404586b618bc2e785510bce15a41ad85eb047601141b18b7912f20674474883b20b228ac171848f16990d8e11d85e700023f1423386830d920ebc1b184a90b250d8e365836315b51b2e2e782db20ae164a364c5cf14be246c57984a920b11a0e2f389ab111e264425484cf091e38342bf8886808b))))) (q (q (q (ReplayFast.packedGroup 6 0x350439246618ad2159c48b41498e8207940a48727097e1c92320c6d505fd0c1632082ff060a17141728fb10cc1197e05d845a87870f0c6638be901760802327cd190a2a42842c68cfa8c87406c2ba4641841e086c0e3c1c70ff9188e26e88f31ac916d616a90b080bb193c02e457d8a36151a2a4c26310b5017602e8640866b137419a44fd89fa0d921f6d0c70f590c9628d85791b62166202ec05d07da0c9443182fb042a0e4470486230b7a170423780b50c6a0dac7ce4547880615ea1f6c58f04290cd61f18d5480bb1da4431820f042a0cd402e811118e219821f5c5b51766131c5ca43e58b6a2f1a1f1c85710a236442638b9a87c312fc5d843df8bca1be2183c4d9088e37ba10ac21518ee0cd43d783070d920cd483786f886df1d0c03143078d920b8c6418214835b03ac0d6423f847e0fb41f183e718150b9e4d484c11755022e0458eca854f328c1f08bee824f049c08f875c847f0fac1ef83e5182d085660a8214847316341b742158c9e0cd410a88170156188a10ac3350f5e0cd410a86c3047241cc6e2876907160b9a11cc215041e08e43b487350cbe217211cc335042a083c361838b0ff9085610a8335047241cc6e2830704a6093c3b485c505ca048415f87fd0a9208fa11cc64f066a086c107864304720a9c2a3808300ba11e2153c251107612cc153860f1081151e128854700fa10522a3c73502220cd402e87fd00c60e042a385748473190c128820f043608543278335018208e43b4805d0ffa15262018515070215242a3908d0af9190e107821b066a190c04184030ff9190e35c8414842b08543214863a0e61b22192c23b06491ffe49185651231016e3ff805a908321041b247fd85ce1ff242ec38b0e8612323ffcd630ffd216e2188576854b0a9413145798aee15e4041806287d735ac1f58c0c8a8f151c62946e79b421b9a420c0af03c50c9619a82e30bce0c92197c32f1a1225d45af483b84a20a9c1b34833971a2eac2678bd8902f30dc0388121060d1d761c5875c8fff1ffc256849f11f91ffe48884a7170d188e19a86228ffb123418047fb82522aa23fcc4e1069b02ec1a647f39faa1402248c4791e0e12445fd47ed8962129447b47dba0ca36fc6de44599c4e026c22c85068f23252c2608a988a27195c1cd851304421ee2143c08100fa0a1a02fc08100fa017c142475198ae389c3824165822e05922e6c5cd127916be3a885ae8a5b02ac05982d488d301941cd82b70a5a11a23c6c5f90fcd1d7632d83008eaf3dec567474d830e378220dc11d021e106a39cc10f02f90a6e14d823e889b11342d84729830e3af232dc5c50cb5016619f80588e2717546d5470588ae105a37bc077185911ae2ea875681db03b42354651835e1942372c5d10eb91b8e845813b0daf11c423f46d58b8a3ec417346cf9a96021227cc5c508e211bc27c83028d972a7c25f8aa68d930cd43b4862380ba11e4219847b02220e2c31146c5933212fc26089a28d87086c02583068d0717147e4865a8ccf25342608a9a8cc3123427c83068cb70b94246882d05cd017619a85c508e211bc02e46438586094a0a7ca43029d18be11a824b049e080c14c806d05a918b67e98fd68c470b9c02e461f8c1e37c230cc031155a15645594473866e0b0c60841318bca04c21ddc4c313210e564cf84c117410e1e25f84c3132904c61dd80011f7e3e7c1c38395005204c423945cf8b9e174454946158b9e174454b461385b229ca2a7c54f0a9a40b43fe4049809212022ecc4890bb2048c01483890f71176623d8c710f2d13fe78984fe8b6f396c7988a708b6b1e342658ef2808b114c2c78391008a3a3a2c9cde70b2317941dd846d180619d21fcc39b07f1154628885be802317ac008415d82ba11ea1edcd3307b62fe22a2c46d1f621e5c33a452f89563b92290c5cb0bfd123e34486931b8d118e2bf834888bf182c2d54239815e08e47f4445b81620b520e7c1cf034911262868e3706ea3df2018d04f00610fe6330852f021e0fe21cbc39708f214bc237821f88e2087a1c7c38f08f1087e10f821100510da6244845e864f0da428183270a0d0fe628880010a4e17042dd8790863305544798c63183232943718cd484f717a482541e79b12000482e85910e0a18520dfc45b089202f20c2c0b103cd05a630587f282bf158448a412f9bfa1bd435886ef0d3a2fc467f835080d3182c3f3403187f200c2022c42d1eee105a018c15f0062166c000827b08c615840228bc1164a2d5c09786d1149e01a44858169170212a46be86ef0dea1a743588ae517e237b41a886ff037e00120b4c46d0cea0604219810f07120a2a097c27b008a118c2b08b5702be2c944cd80691216163c6148b8080d309ec02284630ac2123c5ab404584f6011425f8bac808b011413d8069025e41fc0b4412f80d2118c2b0827b090604bc2c782690ccd04be034804504f6130c290406984f6057c36740458632118c2b0827b02be00c4022837b09422d0426e8f1300de01a469d404582be04bc02281848633118c2b0827b02be00c418c8b068a4309a4447446384f604bc5e9812f02be2cb45dd8269122a41fc5c480450c262d8426284ab0df90ee61c485be858307fc140427b88c60b042ac815f025e00c413d8b27178e24340a284a90b1e2e0a13dc46305821564097827b12422be4257858f0bb2) (q (ReplayFast.packedGroup 6 0x158c28f856701ba1834008852500890cee2b3851f0c1e0044228839109021e742308458866b0e44248432f8f22130c25f8948848313344c1421b8c16205410d90a10b1a1454120903286570b6c309405d80ba3462190cd7f0d2611aa18cc6ef0dea1a2c34e86b10fb50c0e009834085fb145438441598ab2158c85a86191e8227d2089c9fb1e822ada07bc60f0bd2060468d86750712048c011801d01e203dc0ac84d902250be62f583b10ace145a171c33f07090b4e2378fb081db3ff42a7405180a203b20e7cd95039d011e023859284f71a7437f41558846055210dc45d0975083e2e0841b08fd082e36b813883fb19d468d846d0f4609ec09141f98266058a0fbc4dd1aaa351c6a98bff07aa0cba09ac1351bce3e4445941618206058209ac135095629020e3c293041504d651b84a51451049e215887a824317ec0d281d30c21044612f885e8167111420b40858a2a0ff202ec25507e9003e00782e3016608ec17c80850bca0c8402e832b01660b8c11d8f45026a048439840858166368c00786d103fa04446a280848223003c05985e705c608ec7a2902b005600740fb40b3801e38ac05940dd870e0e52059cc15024e048408880dd1986003c2f480b305c607f40e38d4b0e59049e33a80dc8237016c19a40dd801e1eec059804500ba0be4088812102360b4c10780dc820340dc5b940b3801e049c05982e3104e044409084748167003c171865d041e086c1f680b302e60402093c2f9001e1eec02e811b022204840fc847505a6083c09342f9801e12f432e41c780c642b42e38233038d0b9612a8df881ef00a407b80f109310b4e0fc820281bb08cc06e423189ba0c62101c06307d507f6018800e83f30cac86381392081049e32e811b02420b8c093848d046642b483480dc835b16340d4c5150a9505560758650821b0d4c7ed86ab0afe1a74759906c8097012c021879c818f14542bb82a10a9902be6fc895c8157165c2ba40a188f619d42de8fd08137160c2d7407f97d20f0c013845a801f003c05786cf00fe003c08d805d067a026c3a0887902c5026e042800f81360e44057800f0142352c0fb40a180ba01fc057800f01360cf42fc810d015607da04dc481001f05541c880af0dba01fc2fc80af018e0bf40aa804b01360edc007409b9eaa0b4c038829a801f0554025807f05fa02bc2fc800f05a601c2007c15500ba01fc007804b05fa031c057833b067a17e4169829b04a6201c04d80271ae607f405083d908ca15da0aac1a900fe055405741a980fe0cf4090833b0bf202bc17e82d301360444063804501ba01c46b982530af2119420b40c780fe17e419d80af018e164428a858d1a3212ec150854e8083010403841558bf20cec19e82fd02420b4c04d8704821b01046c98f4d00e1031e03f833b0c9e02be0578391021902be03f80af05fa0552057c36f015e031c086807f06760cf40d4807f05f20dbc19d833d00ba0484088847905ca170411841a98c421e72063c0c702a902be057830282ab11dc23f820f0436071a063c07f05fa0be41b7810d0796017419d833d0302048408d847903ca422c2e0846f038e05d4063862100da14d41018414818f0d1c0d484dd02aa07e42da88f306d633bc64e8ccd180a031c60481ac85cb02cc1724535886215dc150824a88eb1474059436f8c6e0dbc23a820f04361ee223ac36f08ed10c681882d486df01fc19d82fd00ba043417c85150c5e18dc093848c846307e4607823106dd0b962a490310861087623a83c6821b0b9410e807f05fa04342fc86f909f33b5c23d44bd841e086c33044318a8e2aac12443eb824e00a21b7c5770542190c12442318ada151c101c571086208c410142e5821a0dbc03f833b00ba02bc1818121023613e406e829b07d635cc25e40af80fe0cec02e85c305ca152405790310ade2aac12544f98bf2046c6da853488ef1cbc181410d8c6e04340fbc4f908f5043603f85f9067a0cec1b782f905fa166431b80850242188c6a78235024218dc042805d021a11dc2a080a70802101c0fb410d8b66043412446238a2a18dc24485410aee0a84131902f015e3fba2a0c54101b90dbe03f862306dd19860e3847a8c471d0c10d820f05fa2a0a1b7c36f06061d0c3414185830a3bea2dac3470c450dbe2da811b024204441b780dc8c8740c42d9410d8c42043420b436f9ae60dbc2bc82a910b516d603f85f91d4e16d402e83470236190602d8d388b6b166403f45b39ed20b5407284168b330be464140b380c602cc040857883f302ec058885b05aa07e4124456f853e405c1254547864a0a7c2da82a9049114d6086850689ff14dc29a8d1289c7146c093c84b0a8d01fe03f81270b6601fa192c0af01621662059c0630ade02cc192445b8a36190a14fc29f05a90fae401859908b612ca1f2c5d70bfe32e438143b196da2dcc2ac8b6686fb0fac1f240219ace00846b583d31ad10c161be83b1181d0c0632782a58b1a015a14dc2530536093a0e6c57b054a15d203fc07f0236073217fc923123e155c48c42fb89c614020a4c4ff175a12fc5e0407f8292086c107807f038f0004244407f80fe05240e38301041e0004638848c838f171417d847a829301fc7db82fe81570d1c0a4407f80fe205c03380ab0c82083c0e341e18cc21ffa03fc30500ba02ac0f083470e8201fc0aa87170e16) (ReplayFast.packedGroup 6 0x94c10b803b00ce075408780bd071236c2033cdb90dce00ba01dc02d0f2900ce016832304660cd4129402d86ca04e407d815720c5005603f823b006600b41678071002a005c09c90611c8100b6019807f005a00ec11d808b1e8a07247f482eb00ce15540918fcc8117183c40c85e7039e04e400a8223213500ce03f802d0c1e00ec01980c106ae0c9a03fc033005a380c01d860f068601fc37c8dd7011500ee019802d0c1e0d62019c02d0c1e00cc1b282bf0a0e128c2814033806600b40ef803b1b6a01c400a81390eed00ee0168e03007601fe16886f88077183c114803b063e092409c804980460054111403b8466094c1119083009100b6701802d0076028437c403b85a218346c6860d037100b6701805b069e0c24016803b18aa19041a190ab19ce030c03f85310bce08ec0e78d0f015609941618d29051e08b2055c34f0612098c68f822f0cca1a140628d29048e34141358031019d01fe85586f90c1a0b442258d890156037c824402d9c06016c01686f90c1a34e41a180d5103201fc0df81f681ab016c6dc81e3078e038c0fb402d8bce08ec0e78033005a347c13b8dc8805b08ec6878bff069e0c2471686651c761a1431580d519ce00b463980f1005605d409180430461035634381e301aa34a40628c548483261412086c483df07bc149866e8483132c12043bd8bce3ca21c7c42f0a090da61b48489071d022e05e844f01163bba183c1c9057e0c1c36943b98c1a0b441a1844c86db143c83c421f85a63b4410f82b686cf28840e088b4866b088c8418f50865f2d9c2658b4c84071c1c72e41b986720db41b381d5068602aa093c0b10802049c10040cf93d622940dc892a815702f42c18425040102567f98600811f0d0c1af808f06721ebc37c832f0722043c19a408f867202542f3823b0a2a10748568e230b8a0ba42aa80cf033e080c05581d7077a023a17dc2e905f50ed608e8c9908fd0e2620283891f5503de00780f70cea346c078812280971d64025812a870314541df8403070103de3c380f703f90e061c583808763178c1cec5c10b8a18d21cac4031c610e1e16985bf073a047424040a18fe2179c0e7823b01420e1423c80f1205600a41ba8538856b08ec2f3801500d60e64815824f0b8a3d42078c2eb01e20ad21c2c01508661714815437d94ce155c531433d9b5a1b8420a429f864a0a7a17dc20d0d3504060808bde85c715fc3014135826a12bc7c742b584763d1213cc2e910e508e68508dad047108b611682b483af15f41c5840304f21052047c2c3067e018c775808f05020e040ca840505460d920e7c02305d208cc815414d87721ad2095ce090c9a1d6204bc00f072238243ac879d1fbe025a04dc12b0a3e026c229814c82b3045c0e7409b813604ac02282c70f92404c2b885ac813704ac04d845302b1026e09582e3008a1ba462b81d701350b8e09581130a3e159c2ac80110b1e0b8c2c69069018d0b8e26e834706fa34ea0ccc70102631a2c34e8130813717e40cc84130106100404d412b8256147c171845102990b8e0ac80450256163c1c887590f3a103c0ca840105f505f6169833f083e213404a810f0b7e05f4126c25f02a508d612e87c882b3147c0a6c567002104ae09585eb008a044c171412b8a3e159c0088563067a04ac089851f008a003c0ac85150ace00442b180010b1e0e4430a80910bde10c4377868b046a0814007814d1492294c1268a68846b0e441258253046a01ac35a436f880600a2171c6111b19053619582f08227003c089409188aa0242089c045067236742b38001008a147c089801101320b0c77587c904ba0e4471882e308061ce2089c1130c1a362c0224113867a159c2b1851f0022044c095c58f0299044e2b3851f00220cf42b180451fee05642f786ed0d7e011c08988b914a6282451e8dcd1491044e7fb85ef0dda1afc089812b1e821b2a19ec0450ace147c788801086771004215840e860b0ed41824095823a0252055c3391c4606846e7840b01550cd671184452172033a197ccfd033d0aae0cf80ff08fd06761558576826336f463690648257228c4e289e71a1a277a022c00f008902be6ba8d0320bd0116057833b0262159c28f8011008a158c095819d065e0cd42608bb6866b37ec2ac856309820dcc482858f16f612841c28ba0865f158c1f940af8262159c28f8011008a114c197858d1a320a942d68255055a02bc85e432f808a159c28f8011025604c42ac832f066a0cf41b78bb309922f1a1b7c5590982139c5cf433d95ba12fc573432f8ab2130458f41318ace147c00885590ac604c419e412b867604c416c85d10ace147c0088563008a04ac4da89950b1e2b0c4c5412b8ab2158c22983350256163468c81ad0b5a095415689691bf2259421d8e50825726c44c9896112de04ac4ce41318ace147c00885590ac601141b7832f0c3229f455b8a731bf6231c0988a9720fe2a9c1c2c3911fbd0cbe2b3851f00220cd4197436f92aa25444a782a5035a252c4a389490942093219dc0450ac6159c2ac851f00220cf419d85cd0ace147c008855908a60edc1b783850b1a34640d485ad04aa0f3c1568df91ca228621c2c4c1148d0dbe7d68a1e867b282450382a51ec10cee49e893b035a0a944a0893320fe24da022c5630ace011428f833b1b76037219dc60d05961bec00840458676))) (q (ReplayFast.packedGroup 6 0x322a131cad711aa04a453a424d840a08245b58baa848f292c4cb8da91541087e3fd8b86842712fc483410b8426093408588ad1172159445a42138e22087a085c10b1176084c12388b48217370c08588b2849b098c1268cc104d622b2131c88904c60a52135c26b049b093445d426b8796324432783f9116a22b42ad88b684c71c44827860b08ae22d410988bb19921e0c335424d8426413c45a42498062044a109c5630ab222e410988b6848f1c441cb4231898225fa117c00f146108b67c485288453174c72440e39862038a06fc0df20d9088616984b8842f173401883f90136296a109c51501f2084c294809b1169084e45e85150b1a086c459907f115e152c45684ab006222a468c82551af21bbc34e8d751155068e2678b1c804f0cfc04c81a302a5005e0138017044502d685a80b4841b0ab4100c57f1c9107de36f8e5a83e70b642478de083c70f8c04d814883bf010c0ca8317042a304a0eac0990141074e35e8de51069073e2ed85811c9107367958e108347068c12a827c83930834279417f840a3b420b3c2050695046e0b3810f02fe143c1cf806502360934014417f871a0e520b3c0650a2503d607a8af6827704ec0818dbd0d121a2c72686ab06e21bfa09dc099067e21340d181b317e903d65ef813b02ce2cdc17781cd055a03d472d90050d221a2c12a86ab03922f140bf87c913ee0acc0e58bda81eb0bbc0e780f51fe2413c5e840f581ea07320e7c2ef02fd07361778167166e0d4428486ab0d161a746de86ff02060954102817f02a63fc432b8bd08393059c59b87071cba2e4c6f48df5135e379c48f417f82ce2cdc53189af024e1c1c0e48dbd1cf21a24726817f20c907260818675172602542678bb0837f02640df86ab0d161a746de8e2920c906fe1a9835103660ab41d480cb02d6372a0dec60d1b19059e0b383e11789059e3c389af09822ec209dc00f14c504e61548d7310b5019e03387d880670f2c0198fed078a4274012813b054d04ce5298557149d03de50f8a53056626ea05ac37d14b9007e16e8a10802b045c0b1400d801e00340008015060e03da006c00d068611cc00f80b50106020431c8200803f00340ee860f06861fd2006c60f03be08a4006801f03ba0a0c15f80010da604cc1008721071d04ce32384370a09007e0078015003e0074041813920820732006c1bd026607740068166837b186c07b4085823a1222026c08516de00c400885111da219b4026893f12fa200410885be832f378c6de417b8252177467b8697098a1ab41ad40859c5602140bd9081006905ee2418ac91b4a2c2c1a38b7115160b740cb88ed1a720c8434486a91bc20d4c08181b302c604945fe8cad19ee32fc5ad84c502f6185c4be4197810a065c56441a58bae0c348068df6832f0b6c0cb86071fea3a5454580350bba1a543458de1020613e20cbcb5b032e2c2c30482db16e206947498a8b0373204401a4197832e2dc20d2cff516b62dc47018b0b032f07040abce790192040c33a803481933c8c72e4085801e28ba01ac15701922c0401a8b41010a18340d282d10dd616c47aa836c810b0324580819706262d145a380850aba2d0a0cbc973010a2d0c5a281970aba2d1a0cbcdc3032d069601a8ee1168103260648b48832f130c59f41758c663cbc203866c81932b0404280c905b605d473285ff040a1c04383869d0d62049c196835112e609541568267092e27420bac035168215fc287906d04aa40141028528806b02145a18b4901922b040ba8559168e155c5a28605006a08247328de50a1100d60428b430aae2d144e8808516862d2456081750ab22d1c79f8035150215fc41a8f05040a1c04383869d0d62049c793833f12e505d60428b43160236942ac8b46810b368c0424157801e2892042cf79010a2d145a08563168d02162c68157168a42846d680851e5a101c407415782ae2d1c0ba8563168105d6836851502ea33ec31941758e7602160ab8b470022179c11d808482af145477b8dad014d05360cb8340824f1ac434886a50fb5046e1108213005103ee2668c7e81c726344db8c7f12e1037e61d85aa81ab2d5c0e08b06819f2cbc4d381bd17790316018809a818707cc0078222818306cc1a940ab822e1a343c681d301fe067a050c4510ee5023e346807f8b7a17d2035c32503d1019e44a83448077301c0d24033878e0f1405885a6805b00b4019811b005a178c0e785e3070a0e1c3d181230aaa192a019c11b076211ea016c031005a3cfc08d402d847638ac37c4015843e005401d8015005a1e1c019806b025500ce016801504761e1c01987a307220ae2019c47b090216f42388399039e1762016c015005a00cc122803a806700cc03f8015005a380c033808f09f901fe00a802d00d608cc11b82430912028418a831b0b8e053403680bd024e0cdc03f8280814308cc035814d21560d92033c06b150608cc033847a805b005401685e7047603040e782c3049e0ad4111402d802a00b401dc0671c1100b60168233002a00ec019408ba0aa2292016c02d002a00cc19c835d033e03fc83140339c0600ca016c02d04a1019e2de839c805b019c0168015077231e4701803109ba0f8c60082fe80ff15cc222843c80cf0d7c016403b823a0532016c365005a3b7414e831e806700c47b2402d802a00cc19b802d20820c8c11b823306ca) (q (ReplayFast.packedGroup 6 0x60420686f90032119c01e8d3917f20fa469b40198bca346c33a846d20161c8c15d801880c7060420686750b1e11b428081df07be1262014c013082613dc209801d1b363b543a0858f08da088437c85e51b5e00a202fc0130dd1013e00980f10172163c027811f08da11e402f810f1ef61be400e801308da1794641808105d9017e23684790026163c6f380f1076a01c408f810f009e007482781bd1b1a1ba4009805f00c6070c1a380d3015a27fc14990091b6e0202069c37706ea15d42d283d880330074009846d0bca006417681f5058101c66da807101a60682027c1811bce19d400e846d0bc2300c1ba810f1b4a37cc00980f1076a00b4303804f015a1e7c40d40f18cea043c71140819b5e1474088402983fe126a00ec00f003a170c17482eb01e2346c09b857b010200a42a287a3071638c209bc08306dd03c6236882d003a0ba4175801301e20a1c38e40f1803a170c863801d05d20bac0eb8028803b007433a40ad80523e2c091401d8bd2003c413851d0a36007405682c702da11b485140ad802611b409b8797015a0474078401d88da043c00e847881e304dc3d1879f0512048a00ec391003900b600985fa803b007400780f103f900960f0802c803b008c00e80250f2d04c664281310d2908fe1ec8fed047d00ce0a08129074e129c0198ca1211631d2152c34d06390a760078a3a85270f6c0e14275802a12ac13a4283922e12a45c542759eae0052137cdbd04ed097e2b180f484b7396c13b40df835a096c4678c81005a097c468855f11a6003c0858f3f01be22fa12fc25b1ef2233a12dc1ad04b6234c2ab825e84b706b412d802d0ab6097e4688fd904ee12fc466425b998206b206fced1040a06b430280df18fa235a0d6c8d5035a234c2b18569119e320401641ad835a232c46b88d5209e233c2ac856711a200b4152907f04ed06b60d68f7b119d06b646a85590ace158c468802d035a234a0bfcdd102fe3cc20e7cf3f118505f62bf8f0482d3159401640eb805a05a4075855b114103ae0b48e951136177c45385d503960d24156857f1c02392444b402d806a03ac01681678dba0132075c0c511dd00b601688ef03de158c00a402d805a1824075887d118103ae478802d0f8e23ac10a810b0aae005476882051dd23cc2016c8d9005a003c0858167002a03ac2ab88ea81d714c446c800f021600b44788167002a3c340be85d705b21c6c464859f106a03ac73585f3034905f62eb81cf1c920d44475857f0d5614542bb869d1d6623220b3cee11132059c768402d91b200b444c82b3001e042c464889911b2055e2848209006900b646088d9001e17ac38f88f1209e23240ab80131fea00b20abc10b1e1e239c2618157111606cc0be420d8a1a0a0a0f7c51f006907260e080c88373174435b41158a3204520d7c21714cd06662ca86da8113420404440b3a09a02ca086c5d7021905c628d830482db145423a41258cf641b412a826e81af05fc35e40d5961a0acc4eb4035a09e0056563817101ae2d9c06a8b0705de00d40928f3f150e175c0b680150c0a1e6422b8198802b00d479f8a87002a2d5a0ccc493041a16c20b6c0350c0a0962092c86901aa04ec58340d581aa035e5b28031038503561898868806b03545b2803500622a1a06ac035150e03547018b06806b03545838b67061200445b2860901ae13145a6832f099e2d5c626803481af2b1c06b897916ce37dc380869d1cae05b45a640d781aa2c1c10a8a2b16ce0ce406b8b5703b22b1c0cc8df681af0c2406a8b07042a28ac5b38df70e021a2c7908103061200445b280d5160e085451582d916ce3ee433a81b911d100560078a2b05b22d9c06b80351046133440881251ea623a40d9801481af19d46f3810310ee23a206ac0d7158e2a1c0e181af03922d5c06a81ef006903565ab834f16ce37cc6f38a2b11d203540ab41ef9042023c47441c9958e070c0d78a8705ba2d9c3038e95006a1f9c0bd88e8835f25e40d78b610bbe130c6bd8b5682e3003c51540d781ae00c40b841af96ce01347588707001e049c51541719fea2d92099c69d0e8d03de14a8a530266294407b878f0e76293c2b28a291ec238241c385c504be0722099c0f7026629542ac8ee1149d04ce07b8ee10dba04ca075cf050e021a7472b81af1aea1c0c34b8e4920be3f6c18780cd04b603ac0f786710ce6134c26886490caa05c40db812c81ef295c14a8a53053a287c07b829314a209d40e78a0284eb09d47158a54853b09d46d28a54852b09d436e8a54852709d452a8ea50526287c52b82950a2a09d452a90771406175c2ef854d044a03dc72883510d5a1a5c18682d719060f3a14ac2930b1a03dc2bf8a1f14ae09d452a8e2b1e8e280a149c2750f8e2952141c5df089214aa13ac27514a2413c72342759ef20314527418b88da0e0417e41898506082415982750312062c17b41898d161aac0c48ebc8507082433e867f1ba21abc39482f684fb0e442c78451082e3dd471387f284ef09dc13e8c8115c909f6141827d15d50a0e04d8281806238ac575427784ee2bac1418281158a0a4c53782950ac22b9a14ac00f039a283a149c27700622baa141c28315d609de1408da30dba09dc574428385022b14252875685032b941408aeb0ace2b12140cae504fb368c57386dd0aae2ba213bcc81158a157c573426b827a) (ReplayFast.packedGroup 6 0x37f41a88353055a167c27787b708be1ec201ec07700f2004401685cb11ea017c34a8007014a028c82f81111bf100d602f87010f523c142bf802d007a09dc04d84c30f9a00d43a2403d80be1c043d48f050afe00b401e80350f9a158c2b387d100ae1f0201ac50f0c6641b4116837f1e0600d201ec02d008a413c3e6403580e616fa014c401067615d2008c029007a00b403d811310de00f40088029001e018c380807b005a044c417808704fe158400a86eb000615fc853884880230044016803d005209244324029802200a4007879b005a00c476887b7040a08640408770805300f40168dc10dd63b44018866d010e101c6cc840d04fe421c0144011805a00f405080310226166c2ae856904fe003c05c80350f6620bc00880c300ea1dbc23984bf109101d603a80790102081442a82ad04e219e40418e4d1db1030e016872b1afa1644409408180ea01e40404035807a00b401881130ad200d4016855d1dfa09fa05cc793005a17ac0d785690cda0e4c3c240a18dde017e827800f0d3a017c062802c80c71a74016805f022618346c585fb0d3a19ec03a8079066e018c13980e481073b443e6407b806200b2031c51f00ee01d403c87671db21d9440f90730e6a030c6218e591961017e76d8792807b00b4018808305de1eac01e87e102fe1a7c03d403d813600b6016805f007a13043ee402d80c600b402f80d309861db2031c05f00c601d403c80d301420d8433c8d7f0986368c13f8eb110b1028603180d301721b7442740819d3e3cc202fc05f0142017c01e8749005a1cf4031807500f203c4302875b06c219e4726808081e3017c01e82ef005a0962072c78b09821cfa016c05f005a210c2608762805b02e401680d3098220aa069c06300be00f403b8ff5068e05cc65f407b8f023b643df402d80be02e43a9802d0d8e034a016c0630c0e017c3a7807700f61c3c016874a81a71a8c04040b980be130c25f874e815b003c3d240a1801e1cfa049c00f0529020602f807700f20cc43a24063907a017c260875e80bf017c3e9803d00be1fa400787a100c61dd403b80791db218c4776869d02060814355835480c7017c03b8079001e1e843e98eed040a0824768886a80bf00f4031805f00f601e468e84431a69017e764805f00f20204690405f8142017c13b84cb0f89017e02f827f0102024c0568d1901e102b6050807700f20cc434e86ab099613ac1a987dc814301dc03c88590fde1f5c198869d0d563d7202fc05f01020284056807500f2310a056c18f0ce90286298808100be024c03a8079085a028405680b9104a034c48984851895034e03c818d01a61a642758cdc81a701e466d84ef1a4502e603b8079099a174c47a87c28143020402f8531085a028403a8079122614fc61f8e67188902860c9818f031a102c155408180be110c049857101723cbc0788081031a198a040c081014102e60408409014301d42218c5c8103024c02f80810ae615c41508d1701fe15cc221817701fa171c2f0842d014102062b980930ae2017c0c7818d08123cbc07880b7010202e40c6818f02ee058a05cc18d031e034c2768c6b19be02e40a381770821034e2218cec810315cc2b88f2f016e13bc069814f0101034e27784f101a607e41a38d6081a713bc67080b90382053c3f240b98e1a1c64159873281032214266881c80bf02e42b880b9012601dc03a857300be30cc66b80d30812334c79780b7197a1684040405f8172024c150807700ea017c09b829901ca0b54752827f0812308c29b8c34826f102400380a5014601dc03a8c23186a309c088c3ab0a6e110202fc07700ea017c61780d3022232a40ca8f6c822301dc2778cd081a7024c078860501a5017e049811100be03c4069c17501a5017e02f85a90101044630280f10102017e278811100be1fbc26587dc82231de4265876a80bf01d403c805e81e301dc03a8079022102e6049807700ea01e46128cb70172102465980f1196a13b4088c7df04ee1db4427833106660d82078d06d0126181427480d380ee01d403c87df04ee1db442483310d4219fc1b08273109e0fec14a40b980ee01e465b8c2501261024659857f00ee01e405684ed196902b603b807500f21f7c42c82770eda23d419885d30d4209fc33f8ea506c2213a049c07b012601d404c80791892110c62d40938802024c03982bb0f91024e0498099017217842f185df068e10b40568177014102e622180ad01fa03fc6ec40ad813201dc03a8c2a814301d462e8c591842122c406882509962022049c0991cc2137a041c00f0f01020625f883680fb1a94101406399d600f4007860700c633c475d80a080c7181c03a807900c61e043b28f0f0efe02043cd83610cfa1f9c03e869702161e246428ff50ef90206039836280c73c3c30387e700c601f63038675030205340cd81910a0e101c37b406380c601f404087c3094e1f02040c07d1fb21f043e1807700ea09fc10e83a718c2064c667407d8c6201c6081877a80c701d403c870d0e2a3b64350867f04e6413c395405f86c23f0475e403d9b4a00f43af84c1107900f63c3803d1b4a12fc41e403d9b4a214a014c07b00ea1bcc620401984de03da009cf7b00be006404182d30cea060400e801308da1fdc2f2851519060204805865b05d9006600e858f0cea00a403182d300fa0d1c0e184d90126)))) (q (q (ReplayFast.packedGroup 6 0xab42cd85d101de0f942f6857f019a16ac03d860b108d007e1848045016a003c0038009055a166c49c8a590b1a20543058093190e14bc02b801480170a4414783e505b2007a004c59b061201142e88e511c920d4435686f10d2e35e40048297061a0c2c7ca82d7090e29646418a388013108c2e8858b0db2192433286b30ad612c4252800b036204b400482e10456371a005c30b061e0b7c11540078612011400780b50ba202047288e4906a21aac35686a90d161bc434b8d7901fa161400581b90362001a005c3af1271001e2e882d90d7a37847ca81b900a60c840f581470072039c005800681030c24022800f0ba2033c07e80810b3e0acc2908929137a1c1c6f086b1030e0d4a07ec309008a003c00240cf801e0c24022800506120994022800f016a1744040859f0a421c0438187070d3a1a5c3588c3d06a6257c3a68a1080af131424a8309008a015c0a440b58612033c29885d10bd6003c07e8e4906a215fc35686970ac214dc00a8f9500ae02d207ec0fd0ac2005207ec2ad001e157418480450bd600dc4d381af05b2174407e853703e6061c2f640fd8ac200542ae85d118be392438087030e0e0ab434586970d620d4c0d981b7001e17ac01b81af122e37840dc806f02c1033e2988045019d03be16c85d10bda06947ca84ef0c4e3dca067c561019e0052049c0931779033e2ae80ef0d4e051406740ef8b1e0e44169862d00de0ae206ac4bf15490206344868b1afe1aac4a185fe80f315a400a855d0b9601e45968515010208943348f990dfe2c4c34f86a50de21a5c383846b0bdd02067ca83e50d2a15fc09940798aba01e43348f9507ca1a5c2cf8e0e80f31bfc6fc86a50b3e1c1c29040058bd606bc577832b00f22ab42f581af165e172c0028e490102018a002c5eb165e06bc5778aad0656001443085cb055e0ac403d80810a423994380826704f5020611285eb165e06bc5778aad000a2f3c28a812f0afe3ff406a8b8b0d12129418885b680f70f942f681a50846162c0d586cd00f500162e580e5055a0ac407780fd000a07dc7ca4079955a2184597808100f2039611483510a6e039203cc5cb055a03bc14680fd07ca17b40d28423019a06ac03c40fd844a14dc12582051cc903be37f90050d3e081434b8f97049502062e58bcf0a2a03bc07e86ff032e0fd434f86a50d3a1a5c38386ab1f2a06e42ff8e1708d60d4c147814701ce108c04040fd84aa15dc2bf8e650be60f92077c5cb1c9214246fc8e51084607b431d40e58d5a1a5c7ca40d5835e2e2c556832b0641034e1ee8014809b155c12f4015801e01346d2801481a317546ee401581a6005458480e501aa01340688607002a03bc2de85c90bc611ec54481031bc21a243458d7f0d561804078ce4b06a503be0688d7b0099039602680d11fb200545b640d5809a00545168fd901a30344069cda30099034600a8b59002a12fc5a74015a09e0054026855702cd030e75881270e0d01368278015009a026c018804c817f0af411a404d845e2b2c1bc897f018602fc586804d0276275c06a8156817f20143c380be81872d4c8238acb001e28c406189d716a60344586813b0461034606189d70596072a061c0c30c1a2d4c25f84c116ba03bc4bf40c3801e28c45658b53161a07bc00a8b730412393c2848e5b055a1a2425f84b51afe2d74301860b017315fc72f40ad87ea154c0e3905e813b033404e40a980ce028c27f853a814b096c07b40a38152028c052803101e9029671580a3972a2a540568b15001e28ec05180a51706026c07a860715a604ec4c481270e0e37dc2628503036639e40c181ba81073c146fb842305b21ac4348862706a20d4c7988dc7019a06ac04140a5952a003c51d80a51bee0b2474140a5815a2c5405187010e0e1a2c35888390589028e14e904f1712277410480ad162a028c8278b89014a003c51d89dd04123cfc54a8605015a2c540e98b94815b3694052c0a50153413c5c440a5818a03d2051cb91056614245694007800e1872050c00709f501460038050813b001c71c408b800e0342041c0071c65020600380a880fb001c31e407b800e18fa03cc0070d0101de0d18b3280eb01f437f4073939a3e9c4f14063887e3e5202fc4c3173900f602f8bb9007a2d540318bb719022eb46d185571765018e02f8bb9007a33045aa405f807a2d540628c81175900f602f8bb90dba2edc2af803c80bf003c526805f006215842b38aa3176607345d6405f80c6017c5dc90811b862dfc24f8ba480bf017c5d68845094a2dfc7688d1b04220da202fc05f00c7242425884ad094e2ee45d28e9516fd017e031805f1b461b745d98557176d018e0318e2b1771018e42284a516fe09e41d6405f81362ee201ecda3176500d62eb8ede802324bc00888e10f0e084c488402d837e037a008c0df005a248c007810b125e04ec008402da09e249c4838893000e037c007810b05b6241c39b8179027622940458e4f1cb640143128509096a05bc344825504ae033425f8d7f1a3213ec301858701e9009e081802680232294007810b056614241028ed10115001e0168031006a1f5c056807900221ef46ba869f1ba200b46fc805f0ba21a5482f809d000e028c01e85590ac63ccc329403d80f21ef46ba869f02fe21ba01ac035007a01dc03c8011005a172c47a857f00be1c0470b86ef0d56) (q (ReplayFast.packedGroup 6 0x3634001402d807a00b444e800b008a3c3c06f80470412142415682b3120a115c824404592020114023d04f12050116016889d0016082406f82db0a12189415984eb120a3ecc0e7402d80060cfc01640379c56002a00fcff5001700f402380450016018c032904f163a2a6c00f8ba70ac200540078a4500e203945ce82ad006d007e005806500c601341328047209e2a6c56d82dd1a321634053851504aa0a84196801f206501c6005804500c6413c0328b1d09ce2a6a026c0650016011c00180711d8a01345ce907f009e2dda026c04d00e3019482789e480cb031400540638062002a026c11b0005009e34e868b1cb636f41028026808f002c018804d008e2ea404d800a809b002c023800f008a00c42b1855d163a2a6c522803d174e174416c8515009a27941598f8300c6392435686a9044a15fc37886971afe3ff42f7846b16ed01360058031008e158c54d800f148a011401e82d904ca01e456d4047808a002c023807b1641011e0058047009a00c454f404d80f6002a023c03d001e011c524817f0d3e1c0c782857f20da09546ba8ade808f002c2e880030236003c2ae804701ae26e45238f831c923a84355857f040a0492023c0030236003c15989b902fe1c0c2cf8f04808b00cc022800b007a000c19c804d173a1ebc5d4855d0ad22e9c00a907f008e2dda026c78700050116124800a8067143c116800300ca3d542a8400d8bae37dc0688e570bfe0554187400b8016413c5d5400b95c2000c0228b23009a011401e800b154200345da800f1496082441a8463006501160068bb52086000a005c00d176a000c8218ae1001a2ed401e8b23008a182c00589e9001e292c16d82090c4a142472d81b3055a1a2460d8e5f1afe1314171400b95c2002c001404595c22c8c0018045009b27a4005c13b001501165d1800b15c200f4591800d176a000c16d82090c4a396c27581c10d1200446bf80f91bce0252019ca4b16462e8c55082d91f6613ac312400d801a2eac1cd8003001a2eac41f820f001a149c5d5400d95c202d4006869d0d1600cc4f4800f14960b6c35d800302a609541964033801a1a2c0078a4b05b60934178400d807a1c040268565001e0054525800d13d20934570803316460acc2844033800614543c38ba31cba2df4314854b02fa2a82006c00f1496000c19f8099001a0a140a982ad05860814591850915c100362b28015009a1c0401e859b0006066412e800d0afe15c478290131c622a841f785e70476425a006c03d000606a45be8e5d03aa2e8a005c00f1495000e022800d00e22ed44cb8081000600cc0058469175606244f48097016b159400a4071807a000c0058ff5008a01c454f89490102368c54e80c314d901c600586070102000c01e807101271a243458d7f0d5603c46fb407180e23782040c00f001600346e18a4a808b003400586dd107e0eca001c003001600346e18b22806700cc02289030016003400886071dae0ada022c00b001a00cc00886070006236c007810b007a01144618081120a024c10486bd106a0ab405c409380660204482800d0016004444e823d01d5020600780330016012c0b44045806600340058ff5002100ce005800f028200cc025801480670114019800301262c8c0db8081020e39e45704093808a020408384b10ace024c0db84188127000c8278b1c8103003c0228003143a00cc52587e309620f242f74045808a00cc4cb800b0ace15a44c8899504363b42022c033132e15844c94033806601148278990808b00cc022855b132501167ec800a806700cc00580451fb23fd47b78a9d0ab6017e8278a9a8067002c022810700063f6458f8e951c562c440198a78808b003c022904f1d4a29142ad8a46808b003c524800f0016181c2f885df0abe291a005c0450dba002a022c003217a01145d1800da09e0032022d0bf001e24d402282051eca396c34586ab0d1235fc01e8bf106a613bc70b40459eca3b44006c0310006001c0228a9a8017037400190bd001a000c261800b132e017c1a390810482137469d405f801a130c0058e2b132d002e00684c3007a002c2ae907f1326260c1bd84ab002a0b340228c8113210036001800f163603dc4c78277001a017c0188ba280bf017c5d0400d801e03dc0018277131e2e840068b9d163601145d1805f807a030c6d18b9e801b003c07b800304ee2c6c4c78ba1001a2a640188e2b1745003601e812701861c1c5cf8f050a1a15fc2bb810d04aa061c0cb40039b4a00340188002801b000c0068f648007369402f8f650102000c00480148103369402f8003002a025c7b240038006017c6d280810aca2eaa040c00300be369400784690022091c3448d7f1ef203d4758803c80bf017c001807b8ad201ea02fc003008a020402f85690029017e4c8800900bd02064c88dbb00bd000e6d2904f00062ed40228ba88007413c040804500060eec5ce40038102413c0228003010e00542b08ba68103135c6d28f6480f7320400a4057a09e2dda00fc2dd0d3e1a9437886970e0e37f46fb846b098a12545bb400b931e09a4446400984fa1d62003c309000e01142dc4007800e0c2402284b6800f0c24022800f016a001c00482ad0016007c02b822500f615fc41a8205049501ee18480450b5616b4305808120fe01ec4d28b891d7e3d3a040cbbb00f71454076405785b2) (ReplayFast.packedGroup 6 0x28a00dd04f1626002405a401996320016004803100090026004807f1c11003625f80f68013002400c800d00363204012401b80323d94004c019012e002200cc00d0722163c7b886e300321d64228847900361e7473f85c1032a1d4405b83471902338c6458d371a4a34e40a580110136168c1414019872212041fc811f02060e447b88003001a163c014809b003100a61c8858f001a078c7b886e3000600a426e8c94803318b42e785ef00321bba014c011097e087a00cc4bf0d160062012c09b03f500360188391004a3dc423c800d0eb100960078025009600a2012c391209a1d643d3811908fa11e4012823305f63b7466c8f7501b21dcc2008421054615da014ce2b1ec900961c8806d08aa0ffa006c5c10b7a003c1c8800d011a0244849400d8b82163c1c8800d001e00940958043016602ec11b832905460672012c5c1218e00a404280bd046609840ce8328801b00ac1054007867a109c7c24005a09e026c0068005002a29ec0038347004a2c4c6f3803d11b9009659984a500ee1bf2002c00d001e00540198007000a297c01284b1094a246c6f38b8e804b174401a8e111d5a1bbc37686f500721a7434986b1015a2bca002c033001a003c002802505b200dc78c80350d4e3ab464f86ed0dea050c0164037801a003c0198005004a001c0a08de704ea00d437686f5005b35fc349802c804b001c07b813520fe1a9c51c8de706cd0016019800d000e05e40078005002a00940348347007600dc085803d896234e201bc4e5006e0c040af4037896235e409787cb006d00ee4de89c9113e0b6425887551f0203cc37e4025802a00942b489ee804b13940bc85eb002a15a410b8861006e35e425884a5038a009201bc2d90dde1bb437a868b1afe1a4c35880831e0a37dc0dc835106a6161c2c48e6303620ac40504033801a003c00280151562270c5028a71025e12c425584a5118a2a945498de706061ba401b4005801a17ac0078015000a001c4a68a05156229c418c8be71bfa2a9425280131525001600a804f006600d43768d7f000a2ac45498e5d154a3b1401bc569155900ce02780150fda059413a4005802a15842b4833f009e00340078033000a1ba413a803506e61bb437a8a111afe020a019c0150ad22bcc5c782f917ae129402e402d9d5a384401c82d90ba2014c35886a712621bf4634808306a2371c2118291035614f411380cd00fa0144214400d805a044c2f58015001a12c42b08025010e2452006c03b005a00dc00681130f0e00ca01dc037001a00b40898dfd00763ab408186750dda1afc00184c1007a261c686888e807b00340168037022637f4377803b1d5a040c00186ed0d7e19d434e85eb067207640cf816b1cae2b4468681ac8077183c0898d8b0ccd00de0898f5f022600b40018f19006a1bbc25f869d178209dc3da8e56806b37f4136402d806a183c0ee85071ada39ec01a82f303ba183c283802d0bd6060420384db088e076c37c4035822607ec0a0800d02260d3c0bc833903a2379c3c3811704ea067c5fe80030292137401a8c9519d23844756803901ce042471a8659097e027a01ac11301a900ce55889ab0dca246a016c1131b76005400581e70a8500360898215002a00342b48a5a803f1304001400d842a044c00a80870ac22962005c4bf000700cc005800d000600b459040038016003458e80030169002e6d2800a8007002c715800b003e36940068c81163a3d0c59080030b26155c58f401f8016370c0058da5006e00f40068b11163629e400f88db195e2aea006c00f001a00d48278a44806b003c0068035006e280201ac00f001a00b4524803d006a26e415985d7040200340168a49006a26e42ab8a470566283417290ae806b00b4005803d0bae0034001800f1492283401a857f0b02291c2ef90af014e19dc12a8225015d00d678280350e0e05ac35880c113fd00b636e800a801b003400fc00b011e000a006c0470076007c016800d038200f400582d90bae21dc02285ed1022040c10282250cea2ddc640820c808f00ec00f8f79008d00ee016800d038200ec1048045208a015c01b8a9f1d7a159435580150d160fc417b401f807600b400f800d03820824822804d008a2b7c02bc00b1e7e29b2026c02d001a070401d801f04120114005859b1c56013200fc02d001a00f400f82d910ee204402b401f806e017a006c00d006e017c006803d005a002c16c801f0c0e024c0bd8de100af040c33a8056803f413c5ce400d801a002c303803b041200f4031801f1e7e002c7528dff153a16f4285847b08f2040c1c1868f05ed007e01e803b0016181c031801f1fb20132031c0931e65013628f8e8a801b00ec104800d17420d2c1598a990a120a02006c03b005a00f410482ef0016000c0bc8277014a0b6c3448d7f0d26393479f800d1531011e01b8a9a8077011c001804f0075011616c86248077002c7158045007620a45ba803d005a2a6416c81290bba33dc34a86270d2e04f426a868b0e0e1ab46f08f0506a20d4c081808b036605442408c671b26328a01dc03d008a0d3c0018047067e00b40e0803703922a4416c88770c4a040c10280990076032a023c045007a0d3c00589e300e6011c7488f531c562702023c045069e01cc33a81031cf2271a022c03d008a007c4e082d90016181c0168e9302f6276a022c00b0c0e))) (q (q (ReplayFast.packedGroup 6 0x3600d8037000200c482780130006003c01c801d01c200ec73e84e1001a00441e3836b00de005c127400d801e00d4006813e807300dc000904f001e00e4024813f001e413c00d80230b7a00fc11181f1008f057412840398036008c2de815d04a5006e0188013008e00dc00180390966036c00d400b80162472008c02b0151002e008800a808f0044800404580220612021c01100d500f6008829e80770044296403980221272001c6dd000500de7158002806b00440ad403380224022018cdc3000500b62fb8002805700441a3402980222c92013c01103c9008e2fa8002803f0044594401d8022197a00dc01103d1006600186dd210200440018da300de377c017842d017602c4259803720260b5200ac0031c56004403040139b46000a008cda50005003601180490535002e5ee8b350392028a003cc971ab2121c6ab400582e210d2001d04f002600240028003001e013c00f400380060034002c0090002001400584e30022000c00a83c5000e06641e040158002012c26e80151a91004600180090002002c271802b000a005401e805b0d1a16f411c802c801700140048015009a000419f80991b1a0cf430880bf1016000c0ac84dd0096016c6b740058012001401680310021001600e801900160004002803500ea0ab40e5801b00c900160048005000208242848e5b05661a246bf802d007200c4040401d876e002404780048033001400c8ec50012023a00cc13b0015004600d80528017002400a804d0002006402b807b001600a40b2802700221b04036801c8053002c026807b05b6015c000801900120054002805f0156082400882f100da1a2435f801d8e26000a005c04d001601e200ac013003a0054014803b004e1c040268179000200cc09d80571cba01e201dc0290026005400e83a1009a0004004802702ca04ec34a801101060064642803b00d2011c04a40298052010c000807f012a002401d4029802601340008051002a00741a3804500aa045c02c809f1f66081401440598026059400a40558002026c13540438026010c1d08047822a0e1a00ac013003a0e840028001002a0824023805100fe002401d809500aa02ac03180590b823c9202cc047003a001400a820900a2000403f8009007602541d0852300b21c0c02e800280c70004022809b20450176000807f0412133c2fe8fb30afe0ef40224059808e0024000807f0076145404a4055814a011e004804700aa001405a805280ab0004023864f0125011e00e8005002a082472d868b0d561a246bf80010012011c7c1803901220202023c009000a013400080190076025402680b50c9e01da01cc5d500e500560268013003a05e4002800100be011c01a805d00b2018c0558011001201d42ea80550142005401c807380e6180203acc7f00e7133c00140398e021c1c345869d0d62396c6de86ff20ca0d4c1038039020a0a340d3809c80b3015406480fb1cba01d40e481b5019a1c04345869d1cb636f4832803901d2002408480a10c8a24b200ec00f003a000403e8009003e00ec0188094809f00c4016404d809a000c03984bf00b2006c0274073810e02b2027c4c100e500ce00c813b006500f602584dd1add001e6d68007081d0006840808d00023dec0028009016a00f40278f7b00124204048c64f00590236007804f1ef60024840802d0bca001405a80010cea040c063864f0afe014c418808c809f42040278012811b001404881af05ea00f2000ce2b0cea004c087811d0001007600580f6800300742718001051501363c38012805b025401680048097023402584c7009900561d1801481430e9400a4097879a0052045c3d3002902261e88014810b0f9c00a407187ae0052036c4a7002900ee1d38014806f38ac044401f806e06ba00dc009002a0fe400d4013803e00dc03880130116135c0e582ad012d00de82780a08063182c22b84ba8027022c05680310bca11b428a8c931b76004a018c08b0006130401b808505a602b42f2818108da346c33a84070816062c641851520161e7c018865b0442175c09181ff0c3e34642bc849b007601c42bf8fdd00d902b60048015012a413c2ad800480430fdc0108014814f08fc00a400d801e0032052c00b04ed0286004801500371594002c0050035027e002901e80230014008409b800a098a04bc00501c5025600280f4812700140804091800a3f82047c005146902360028f66811700147b24085800a1d82041c0050fd502060028b9680ff001456b407d800a28fa03dc005157d01e60028b2a80ef001459c4073800a2682038c005136501b6002892a80d3001453f4065800a27e2031c00513d5017e00289ce80bb00144fe4059800a2f2202bc0051675014e0028be080a3001457f404d800a2e6a025c0051799011e00289ca808b001453a4043800a1f5201ec005156900ee0028970806f00144db4035800a2782019c005131900c60028952805b156c00a402b878a36b48504029909a074419f809900b2048200dcbbf00360b9c3c38b308037006c5ec8af105b600a45c688330baa31fc30082ad0e021c1c345869d024e396c19689a9040a0954133849713e100a6578800317b221b417381811a3619d41c58103021e36f42998689096a35fc1458df7155d009621f85dc8037003c52e401980362c5c8278b130032002400a855b1d4a) (ReplayFast.packedGroup 3 0x10e400c8013001604f400287f9002e167469e40058006004c0088031006e10e400c800b014616740038005054a019a005c00b1785005e6f58bec8023021400980111fda022c6a34011806e004c0088d43012e351c1e3834d1a71004601b801301a6022469f83c7069a34c2006c0030062005c019800d00123bea006c031002e00cc0008013001a029c1e380db00820082006c013006200040168017006613840138037027a000c02185f9001a00bc8098037085a004412182450f9d005e01185bd000200c40098003002e0024053868d0089005e01185bd02b90036006801b004616ec2de80370026000c01e8139008d)) (q (ReplayFast.packedGroup 2 0x1c00580f7005a17e40068aa517022ef416c85a3004900360018557154e003c07b8003209e002c0068f6f0aae2e144cf813104ed002e4858557121d001e01b8439000e00340158662800f00dc21c8011003204f400180130062005c3fc800d1a72338c27a8c8b1a7a052c2ce890e800b00440018031006e) (ReplayFast.packedGroup 1 0x2401b802b0002000c00a8013213a34cc0388d3880070004827800300620014003800b0052155c00f400b806e004421c8019001e000c8278031000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23025 : (runProg 6 (evenMask 217) (s23025,get4 s23025 0) p23025).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h52 h64 h79 h84 h92 h93 h102 h106 h108 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u116 := (R u52 Z2666 52)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u118 := (R u126 (R u117 (R u102 Z2806 102) 117) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23025 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4504,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z5319 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u117 (R u102 Z1900 102) 117),(R (R Z6845 u28 28) u92 92),(R u117 (R u102 Z1900 102) 117),(R u117 (R u102 Z1900 102) 117)⟩,(R (R (R Z3234 u31 31) u61 61) u64 64)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4722,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1124 u118 118),Z5445,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z7193 u31 31),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,Z3545⟩,⟨⟨Z436,(R Z4876 u109 109),Z436,Z436⟩,⟨(R (R Z1337 u92 92) u122 122),Z5589,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R (R Z2502 u108 108) u110 110),(R (R (R Z7522 u28 28) u31 31) u92 92),(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,Z3882⟩,⟨⟨Z657,(R Z5001 u127 127),Z657,Z657⟩,⟨Z1706,Z5796,Z1706,Z1706⟩,Z2830,Z4263⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4614,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z909,Z5346,Z909,Z909⟩,⟨(R u7 Z1996 7),(R Z6908 u31 31),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3326⟩,⟨⟨(R u7 Z305 7),Z4779,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),(R Z5486 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2248,(R Z7274 u108 108),Z2248,Z2248⟩,Z3594⟩,⟨⟨(R u106 Z486 106),(R Z4897 u127 127),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1389 u92 92),(R Z5629 u109 109),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u52 Z2564 52),(R (R Z7649 u28 28) u92 92),(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z4014⟩,⟨⟨(R Z702 u110 110),Z5040,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1765,(R Z5820 u109 109),Z1765,Z1765⟩,Z2888,Z4307⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4646 u109 109) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z997 84),(R Z5389 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z2053 u38 38),Z6965,(R Z2053 u38 38),(R Z2053 u38 38)⟩,Z3390⟩,⟨⟨(R u7 Z335 7),Z4801,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1215 84),(R Z5523 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R (R Z7355 u28 28) u92 92),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3718⟩,⟨⟨Z546,(R Z4951 u127 127),Z546,Z546⟩,⟨(R Z1547 u93 93),Z5674,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2652,(R (R Z7742 u28 28) u92 92),Z2652,Z2652⟩,Z4060⟩,⟨⟨Z777,(R Z5214 u109 109),Z777,Z777⟩,⟨Z1813,(R Z5842 u127 127),Z1813,Z1813⟩,(R u121 Z2961 121),(R Z4375 u93 93)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4681,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u117 Z1062 117),Z5409,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2075,(R Z7018 u108 108),Z2075,Z2075⟩,Z3498⟩,⟨⟨(R u71 Z368 71),Z4836,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1251 57),(R (R Z5564 u93 93) u109 109),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R Z2452 u79 79) u127 127),(R Z7440 u108 108),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3830⟩,⟨⟨(R Z594 u108 108),(R Z4974 u93 93),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1646,Z5693,Z1646,Z1646⟩,⟨(R u52 Z2674 52),(R (R Z7787 u31 31) u108 108),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z4116⟩,⟨⟨(R Z805 u79 79),Z5283,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1831,(R Z5872 u127 127),Z1831,Z1831⟩,(R u121 Z3047 121),Z4447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4591 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z882,Z5324,Z882,Z882⟩,⟨(R u102 Z1954 102),Z6857,(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z270 u38 38),Z4735,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1128 u118 118),Z5449,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2198,Z7209,Z2198,Z2198⟩,Z3563⟩,⟨⟨(R Z462 u42 42),(R (R Z4882 u109 109) u127 127),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1341,Z5593,Z1341,Z1341⟩,⟨Z2507,(R Z7533 u31 31),Z2507,Z2507⟩,Z3974⟩,⟨⟨(R u46 Z667 46),Z5024,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u106 Z1740 106),Z5802,(R u106 Z1740 106),(R u106 Z1740 106)⟩,Z2843,Z4279⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4621 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z938 u20 20),Z5356,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u71 Z2012 71),(R (R Z6922 u28 28) u92 92),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3341⟩,⟨⟨(R u7 Z317 7),Z4784,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),Z5492,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2252,Z7302,Z2252,Z2252⟩,Z3614⟩,⟨⟨Z503,Z4931,Z503,Z503⟩,⟨Z1393,Z5635,Z1393,Z1393⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z7693 u28 28) u92 92) u108 108),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z4026⟩,⟨⟨(R u7 Z710 7),Z5045,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1776,(R Z5825 u109 109),Z1776,Z1776⟩,(R (R Z2925 u116 116) u118 118),(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4651,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z5394 u109 109),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R u102 Z2059 102),Z6976,(R u102 Z2059 102),(R u102 Z2059 102)⟩,Z3425⟩,⟨⟨(R u7 Z340 7),(R Z4814 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1222,(R Z5529 u93 93),Z1222,Z1222⟩,⟨Z2403,(R Z7363 u31 31),Z2403,Z2403⟩,Z3752⟩,⟨⟨Z551,(R Z4958 u109 109),Z551,Z551⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),(R Z5679 u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨Z2659,(R (R Z7751 u28 28) u92 92),Z2659,Z2659⟩,Z4071⟩,⟨⟨Z781,(R Z5229 u93 93),Z781,Z781⟩,⟨Z1817,Z5850,Z1817,Z1817⟩,Z3018,(R Z4396 u93 93)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4686,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1079,(R Z5416 u127 127),Z1079,Z1079⟩,⟨(R u57 Z2095 57),Z7076,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3505⟩,⟨⟨(R u1 Z392 1),Z4843,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R Z5569 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u46 Z2456 46),(R (R Z7450 u28 28) u92 92),(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3841⟩,⟨⟨(R (R Z598 u92 92) u108 108),(R Z4983 u109 109),(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R Z1655 u92 92),Z5699,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u52 Z2683 52),(R Z7799 u108 108),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z4220⟩,⟨⟨(R Z809 u79 79),(R Z5290 u109 109),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨Z1836,Z6742,Z1836,Z1836⟩,(R u121 Z3060 121),Z4463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4598,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z894 84),(R Z5334 u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6864,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R Z3315 u127 127)⟩,⟨⟨(R u102 Z288 102),Z4748,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u7 Z1139 7),(R Z5473 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2226,(R (R Z7251 u28 28) u92 92),Z2226,Z2226⟩,Z3570⟩,⟨⟨(R u106 Z476 106),Z4887,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1365 u28 28),(R Z5617 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2541 121),(R (R Z7594 u28 28) u92 92),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3988⟩,⟨⟨Z684,(R Z5030 u109 109),Z684,Z684⟩,⟨(R u106 (R u102 Z1749 102) 106),Z5808,(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,(R u117 Z2855 117),Z4290⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4628 u109 109),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z944 84),Z5361,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u71 Z2019 71),(R Z6928 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3355⟩,⟨⟨(R u71 Z322 71),(R Z4791 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1196,(R Z5498 u127 127),Z1196,Z1196⟩,⟨Z2262,(R (R Z7333 u28 28) u92 92),Z2262,Z2262⟩,Z3619⟩,⟨⟨Z523,Z4940,Z523,Z523⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),Z5641,(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2613,(R (R (R Z7733 u28 28) u31 31) u92 92),Z2613,Z2613⟩,Z4038⟩,⟨⟨(R u7 Z723 7),(R Z5050 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1792,(R Z5830 u109 109),Z1792,Z1792⟩,(R (R Z2930 u116 116) u118 118),Z4343⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4664,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R u84 Z1021 84) u92 92) u116 116),Z5398,(R (R (R u84 Z1021 84) u92 92) u116 116),(R (R (R u84 Z1021 84) u92 92) u116 116)⟩,⟨(R u102 Z2067 102),(R (R (R Z6992 u28 28) u31 31) u92 92),(R u102 Z2067 102),(R u102 Z2067 102)⟩,Z3443⟩,⟨⟨(R u7 Z344 7),(R Z4821 u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1226 84),(R Z5553 u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2415,(R Z7388 u108 108),Z2415,Z2415⟩,Z3778⟩,⟨⟨Z559,Z4963,Z559,Z559⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R Z5684 u109 109),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2663 u116 116),(R (R Z7758 u28 28) u92 92),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4092 u109 109)⟩,⟨⟨Z796,Z5249,Z796,Z796⟩,⟨Z1823,Z5855,Z1823,Z1823⟩,(R u57 Z3022 57),(R Z4411 u93 93)⟩⟩,⟨⟨⟨Z189,Z4698,Z189,Z189⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5425 u93 93),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z7131 u28 28) u92 92),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,Z3521⟩,⟨⟨(R u65 Z415 65),(R Z4848 u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5575 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2463,Z7468,Z2463,Z2463⟩,Z3860⟩,⟨⟨Z621,Z4989,Z621,Z621⟩,⟨(R u1 Z1663 1),(R Z5706 u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2761 117),(R Z7845 u108 108),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4243⟩,⟨⟨(R u65 Z840 65),Z5301,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1848,(R Z6770 u31 31),Z1848,Z1848⟩,(R (R (R Z3118 u108 108) u116 116) u122 122),Z4478⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4603,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z903 84),(R (R Z5339 u93 93) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1977,(R Z6878 u108 108),Z1977,Z1977⟩,Z3321⟩,⟨⟨(R u102 Z293 102),Z4772,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u71 Z1158 71),(R Z5481 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2238 u108 108),(R Z7258 u31 31),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3579⟩,⟨⟨(R u106 Z481 106),Z4892,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨Z1384,Z5623,Z1384,Z1384⟩,⟨(R u121 Z2548 121),(R Z7639 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3999⟩,⟨⟨Z692,(R (R Z5035 u109 109) u127 127),Z692,Z692⟩,⟨(R u106 Z1753 106),(R Z5815 u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R Z2876 u127 127),Z4295⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4640 u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z950 84),Z5384,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2030,(R Z6950 u31 31),Z2030,Z2030⟩,Z3382⟩,⟨⟨(R u71 Z329 71),Z4796,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1205 u20 20),(R Z5509 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2308,(R Z7344 u31 31),Z2308,Z2308⟩,Z3649⟩,⟨⟨(R Z541 u79 79),Z4946,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u126 Z1542 126),Z5650,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u52 Z2621 52),(R (R (R (R Z7737 u28 28) u31 31) u92 92) u108 108),(R u52 Z2621 52),(R u52 Z2621 52)⟩,Z4042⟩,⟨⟨Z771,(R Z5200 u109 109),Z771,Z771⟩,⟨Z1797,(R (R Z5837 u109 109) u127 127),Z1797,Z1797⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4362⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4671 u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1028,Z5403,Z1028,Z1028⟩,⟨(R u102 Z2071 102),(R Z7002 u31 31),(R u102 Z2071 102),(R u102 Z2071 102)⟩,Z3470⟩,⟨⟨(R u71 Z364 71),Z4826,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1239 57),(R (R Z5559 u93 93) u109 109),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2432,Z7405,Z2432,Z2432⟩,Z3821⟩,⟨⟨Z574,(R Z4970 u93 93),Z574,Z574⟩,⟨Z1635,Z5688,Z1635,Z1635⟩,⟨(R u52 Z2668 52),(R (R Z7767 u28 28) u92 92),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z4103⟩,⟨⟨Z800,(R Z5257 u127 127),Z800,Z800⟩,⟨Z1827,(R Z5862 u127 127),Z1827,Z1827⟩,(R u57 Z3032 57),Z4422⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4704,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,(R Z5435 u109 109),Z1108,Z1108⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z7162,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,Z3527⟩,⟨⟨(R u65 Z424 65),Z4871,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1320,(R (R Z5580 u93 93) u127 127),Z1320,Z1320⟩,⟨Z2489,(R Z7503 u31 31),Z2489,Z2489⟩,Z3868⟩,⟨⟨Z652,Z4996,Z652,Z652⟩,⟨(R u65 Z1694 65),(R Z5791 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z4251 u127 127)⟩,⟨⟨(R u65 Z849 65),Z5310,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1867 u116 116),(R (R (R Z6839 u28 28) u31 31) u92 92),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u126 Z3203 126),Z4492⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4506,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,Z5320,Z859,Z859⟩,⟨(R u117 (R u102 Z1903 102) 117),(R Z6850 u31 31),(R u117 (R u102 Z1903 102) 117),(R u117 (R u102 Z1903 102) 117)⟩,(R (R (R Z3235 u31 31) u61 61) u64 64)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4724,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1125 u118 118),(R Z5446 u109 109),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2189,Z7196,Z2189,Z2189⟩,Z3546⟩,⟨⟨Z440,(R Z4877 u109 109),Z440,Z440⟩,⟨(R (R Z1338 u92 92) u122 122),(R Z5590 u109 109),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z7525 u28 28) u92 92),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,Z3883⟩,⟨⟨(R u46 Z659 46),(R Z5021 u109 109),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1712,Z5797,Z1712,Z1712⟩,Z2831,Z4266⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4618 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z915,Z5347,Z915,Z915⟩,⟨(R u7 Z1997 7),Z6919,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3328⟩,⟨⟨(R u7 Z309 7),Z4781,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),(R (R Z5487 u109 109) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2249,(R Z7283 u108 108),Z2249,Z2249⟩,Z3595⟩,⟨⟨Z487,Z4901,Z487,Z487⟩,⟨(R Z1390 u92 92),(R Z5630 u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z7656 u31 31) u108 108),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R Z4018 u109 109)⟩,⟨⟨(R Z703 u110 110),(R Z5041 u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1767,(R Z5821 u109 109),Z1767,Z1767⟩,(R u52 Z2897 52),Z4308⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4647 u109 109) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z999 84),(R Z5390 u109 109),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2056 u38 38),(R (R Z6972 u28 28) u92 92),(R Z2056 u38 38),(R Z2056 u38 38)⟩,Z3413⟩,⟨⟨(R u7 Z336 7),(R Z4805 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1219 84),(R (R Z5524 u93 93) u109 109),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z7356 u28 28) u92 92),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3722⟩,⟨⟨Z547,(R Z4952 u93 93),Z547,Z547⟩,⟨Z1584,Z5675,Z1584,Z1584⟩,⟨Z2655,(R (R (R Z7744 u28 28) u92 92) u108 108),Z2655,Z2655⟩,Z4064⟩,⟨⟨Z778,Z5216,Z778,Z778⟩,⟨Z1814,Z5844,Z1814,Z1814⟩,(R u121 Z2962 121),(R Z4387 u93 93)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4682,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z1070 u93 93),Z5410,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2076,(R Z7031 u108 108),Z2076,Z2076⟩,Z3500⟩,⟨⟨(R u71 Z369 71),Z4840,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1265 121),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z7444 u28 28) u31 31) u92 92),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3833⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R Z4976 u93 93),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨Z1652,Z5695,Z1652,Z1652⟩,⟨(R u52 Z2677 52),(R Z7788 u31 31),(R u52 Z2677 52),(R u52 Z2677 52)⟩,(R Z4119 u127 127)⟩,⟨⟨(R Z806 u79 79),(R Z5285 u109 109),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u52 Z1832 52),(R Z6722 u31 31),(R u52 Z1832 52),(R u52 Z1832 52)⟩,(R u121 Z3048 121),Z4452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4592 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z887 u20 20),(R Z5328 u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1957 102),Z6858,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u126 Z3304 126)⟩,⟨⟨(R Z271 u38 38),Z4739,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1129,Z5451,Z1129,Z1129⟩,⟨Z2207,(R (R (R Z7248 u28 28) u31 31) u92 92),Z2207,Z2207⟩,Z3564⟩,⟨⟨(R u106 Z470 106),Z4883,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5595,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R u57 Z2509 57),(R (R (R Z7588 u28 28) u31 31) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3976⟩,⟨⟨(R u46 Z670 46),Z5026,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5804,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,(R Z2848 u53 53),(R Z4283 u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4623 u109 109),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),Z5357,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2013 71),(R Z6923 u31 31),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3351⟩,⟨⟨(R u71 Z318 71),(R Z4785 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R Z5493 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2259,(R Z7303 u108 108),Z2259,Z2259⟩,Z3615⟩,⟨⟨Z514,Z4935,Z514,Z514⟩,⟨Z1464,Z5636,Z1464,Z1464⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z7694 u28 28) u92 92),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z4027⟩,⟨⟨(R u7 Z714 7),(R Z5046 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1782,(R Z5826 u109 109),Z1782,Z1782⟩,(R (R Z2926 u116 116) u118 118),Z4319⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4652,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R u84 Z1018 84) u92 92) u116 116),(R Z5395 u109 109),(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨Z2061,(R Z6978 u108 108),Z2061,Z2061⟩,Z3427⟩,⟨⟨(R u7 Z341 7),(R Z4817 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1223,(R Z5530 u93 93),Z1223,Z1223⟩,⟨Z2404,(R (R Z7366 u31 31) u108 108),Z2404,Z2404⟩,Z3753⟩,⟨⟨Z553,Z4959,Z553,Z553⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5680 u109 109),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R Z2660 u116 116),(R (R Z7754 u28 28) u92 92),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4087⟩,⟨⟨Z783,(R Z5233 u93 93),Z783,Z783⟩,⟨Z1818,(R Z5851 u127 127),Z1818,Z1818⟩,(R u57 Z3019 57),(R Z4397 u93 93)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4687,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1082,(R Z5419 u93 93),Z1082,Z1082⟩,⟨(R u57 Z2097 57),Z7077,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3506⟩,⟨⟨(R u1 Z398 1),Z4844,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R Z5570 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u46 Z2458 46),(R Z7456 u31 31),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3854⟩,⟨⟨Z599,Z4984,Z599,Z599⟩,⟨(R Z1657 u92 92),Z5700,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z7808 u108 108),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,(R Z4223 u109 109)⟩,⟨⟨(R u1 Z814 1),Z5296,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u52 Z1837 52),(R (R Z6754 u28 28) u92 92),(R u52 Z1837 52),(R u52 Z1837 52)⟩,Z3071,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4599,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,(R Z5335 u93 93),Z897,Z897⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R Z6865 u108 108),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,Z3318⟩,⟨⟨(R u102 Z289 102),Z4749,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u7 Z1141 7),Z5475,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2228,(R (R (R Z7253 u28 28) u92 92) u108 108),Z2228,Z2228⟩,Z3572⟩,⟨⟨Z477,(R Z4888 u127 127),Z477,Z477⟩,⟨(R (R Z1366 u28 28) u31 31),Z5619,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R u121 Z2542 121),(R Z7598 u31 31),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3990⟩,⟨⟨Z686,(R Z5031 u109 109),Z686,Z686⟩,⟨(R u102 Z1750 102),Z5809,(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z2858,Z4291⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4631 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z945 84),(R Z5362 u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u71 Z2021 71),Z6929,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3373⟩,⟨⟨(R u71 Z325 71),Z4792,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1197,Z5500,Z1197,Z1197⟩,⟨(R u46 Z2296 46),Z7338,(R u46 Z2296 46),(R u46 Z2296 46)⟩,Z3620⟩,⟨⟨Z529,Z4943,Z529,Z529⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5642 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u52 Z2616 52),(R (R (R Z7734 u28 28) u31 31) u92 92),(R u52 Z2616 52),(R u52 Z2616 52)⟩,Z4039⟩,⟨⟨Z758,Z5054,Z758,Z758⟩,⟨Z1793,(R (R Z5831 u109 109) u127 127),Z1793,Z1793⟩,(R u57 Z2941 57),Z4347⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4667,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u84 Z1022 84) u92 92) u116 116),Z5400,(R (R (R u84 Z1022 84) u92 92) u116 116),(R (R (R u84 Z1022 84) u92 92) u116 116)⟩,⟨(R u102 Z2068 102),(R (R Z6995 u28 28) u92 92),(R u102 Z2068 102),(R u102 Z2068 102)⟩,Z3445⟩,⟨⟨(R u71 Z361 71),(R Z4823 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1227 84),(R Z5554 u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2418,Z7389,Z2418,Z2418⟩,Z3780⟩,⟨⟨Z561,Z4964,Z561,Z561⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5685 u109 109),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R Z2664 u116 116),(R (R (R Z7759 u28 28) u92 92) u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4095⟩,⟨⟨Z797,(R Z5250 u109 109),Z797,Z797⟩,⟨(R u52 Z1824 52),(R Z5856 u127 127),(R u52 Z1824 52),(R u52 Z1824 52)⟩,(R u57 Z3029 57),(R Z4415 u93 93)⟩⟩,⟨⟨⟨Z194,Z4700,Z194,Z194⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5428 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2123 121),(R (R (R Z7133 u28 28) u92 92) u108 108),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3522⟩,⟨⟨(R u65 Z418 65),(R Z4868 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5576 u93 93) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u46 Z2467 46),Z7474,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3861⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),Z4993,(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u1 Z1672 1),(R Z5707 u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u117 Z2764 117),Z4244⟩,⟨⟨(R u65 Z843 65),(R Z5302 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1851,(R (R Z6783 u28 28) u92 92),Z1851,Z1851⟩,(R (R (R Z3120 u92 92) u108 108) u122 122),(R Z4484 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4610,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z904 84),Z5340,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1986 7),(R (R Z6891 u28 28) u92 92),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3322⟩,⟨⟨Z294,Z4775,Z294,Z294⟩,⟨(R u71 Z1161 71),(R Z5482 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2239 u108 108),(R (R Z7261 u31 31) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3589⟩,⟨⟨(R u106 Z482 106),(R Z4893 u127 127),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1385,(R Z5625 u109 109),Z1385,Z1385⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R (R Z7643 u28 28) u31 31) u92 92),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z4001⟩,⟨⟨Z695,Z5036,Z695,Z695⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5816 u127 127),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,Z2878,Z4303⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4642 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),Z5385,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2036,Z6953,Z2036,Z2036⟩,Z3384⟩,⟨⟨(R u71 Z332 71),Z4797,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1209 84),(R (R Z5513 u93 93) u109 109),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2313,(R Z7349 u108 108),Z2313,Z2313⟩,Z3689⟩,⟨⟨Z543,Z4947,Z543,Z543⟩,⟨(R u126 Z1544 126),(R Z5652 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u52 Z2623 52),(R (R (R Z7738 u28 28) u31 31) u92 92),(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z4044⟩,⟨⟨Z772,Z5201,Z772,Z772⟩,⟨Z1799,Z5838,Z1799,Z1799⟩,(R u121 Z2955 121),Z4364⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4672 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1046 u53 53),Z5405,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u102 Z2072 102),(R Z7003 u31 31),(R u102 Z2072 102),(R u102 Z2072 102)⟩,Z3471⟩,⟨⟨(R u71 Z365 71),(R Z4830 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1242 57),(R (R Z5560 u93 93) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2449 u79 79) u109 109),(R Z7425 u31 31),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3823⟩,⟨⟨Z577,(R (R Z4971 u93 93) u109 109),Z577,Z577⟩,⟨Z1640,Z5690,Z1640,Z1640⟩,⟨(R u52 Z2669 52),(R (R Z7778 u31 31) u108 108),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z4111⟩,⟨⟨Z802,(R Z5277 u109 109),Z802,Z802⟩,⟨(R u52 Z1828 52),Z5866,(R u52 Z1828 52),(R u52 Z1828 52)⟩,(R u57 Z3033 57),Z4434⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4706 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1114,Z5437,Z1114,Z1114⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R Z7178 u28 28) u92 92),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,Z3528⟩,⟨⟨(R u65 Z428 65),Z4873,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,(R Z5584 u93 93),Z1322,Z1322⟩,⟨Z2490,(R Z7508 u108 108),Z2490,Z2490⟩,Z3875⟩,⟨⟨Z653,Z4997,Z653,Z653⟩,⟨(R u65 Z1695 65),(R Z5793 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z4254⟩,⟨⟨(R u65 Z851 65),(R Z5311 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1868 u108 108) u116 116),(R (R Z6841 u28 28) u92 92),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),Z4494⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4508,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,Z5321,Z864,Z864⟩,⟨(R u117 Z1909 117),(R Z6853 u31 31),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u126 Z3301 126)⟩,⟨⟨Z268,(R Z4727 u127 127),Z268,Z268⟩,⟨(R Z1126 u118 118),Z5447,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2194,Z7197,Z2194,Z2194⟩,Z3547⟩,⟨⟨Z443,(R Z4880 u109 109),Z443,Z443⟩,⟨(R Z1339 u122 122),Z5591,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2504 u110 110),(R (R (R Z7527 u28 28) u92 92) u108 108),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3885⟩,⟨⟨(R u46 Z661 46),Z5022,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5799,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,Z2834,Z4267⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4619 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,Z5354,Z917,Z917⟩,⟨(R u71 Z2007 71),Z6920,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3333⟩,⟨⟨(R u7 Z310 7),Z4782,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1171 71),Z5488,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2250,(R Z7287 u108 108),Z2250,Z2250⟩,Z3596⟩,⟨⟨Z493,(R Z4902 u127 127),Z493,Z493⟩,⟨(R Z1391 u92 92),Z5632,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2596,(R (R (R Z7688 u28 28) u31 31) u92 92),Z2596,Z2596⟩,(R Z4020 u109 109)⟩,⟨⟨(R Z704 u110 110),Z5042,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1770,(R (R Z5822 u109 109) u127 127),Z1770,Z1770⟩,Z2912,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4648 u109 109) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1002 84),(R Z5391 u109 109),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z2057 102),(R Z6973 u31 31),(R u102 Z2057 102),(R u102 Z2057 102)⟩,Z3415⟩,⟨⟨(R u7 Z337 7),Z4807,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1220 84),(R Z5525 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2401,(R (R (R Z7358 u28 28) u92 92) u108 108),Z2401,Z2401⟩,Z3735⟩,⟨⟨Z548,Z4954,Z548,Z548⟩,⟨(R (R Z1600 u79 79) u93 93),Z5677,(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨Z2657,(R (R Z7748 u28 28) u92 92),Z2657,Z2657⟩,(R Z4067 u93 93)⟩,⟨⟨Z779,Z5219,Z779,Z779⟩,⟨Z1815,Z5845,Z1815,Z1815⟩,(R u121 Z2963 121),(R (R Z4391 u93 93) u109 109)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4683,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1076,(R Z5411 u127 127),Z1076,Z1076⟩,⟨Z2081,(R (R Z7043 u28 28) u92 92),Z2081,Z2081⟩,Z3501⟩,⟨⟨(R u71 Z370 71),(R Z4841 u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1270 121),(R Z5566 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2454,(R (R Z7447 u28 28) u92 92),Z2454,Z2454⟩,Z3835⟩,⟨⟨(R (R Z596 u92 92) u108 108),(R (R Z4978 u93 93) u127 127),(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R Z1653 u92 92),Z5696,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨(R u52 Z2678 52),(R (R Z7791 u31 31) u108 108),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z4191⟩,⟨⟨(R Z807 u79 79),(R Z5286 u109 109),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R u52 Z1834 52),Z6725,(R u52 Z1834 52),(R u52 Z1834 52)⟩,(R u121 Z3058 121),Z4459⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4595,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z891 84),(R (R Z5332 u93 93) u109 109),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u102 Z1963 102),(R Z6859 u108 108),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u126 Z3305 126)⟩,⟨⟨(R u102 Z286 102),(R Z4743 u109 109),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R u7 Z1132 7),Z5452,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2210,(R (R Z7249 u28 28) u92 92),Z2210,Z2210⟩,Z3566⟩,⟨⟨Z472,Z4884,Z472,Z472⟩,⟨(R (R Z1363 u28 28) u31 31),Z5596,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R u121 Z2535 121),(R (R Z7591 u28 28) u92 92),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3983⟩,⟨⟨Z680,Z5027,Z680,Z680⟩,⟨(R u102 Z1744 102),Z5805,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u117 Z2852 117),(R Z4284 u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4624 u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z942 u20 20),Z5358,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u71 Z2016 71),Z6926,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3352⟩,⟨⟨(R u71 Z319 71),Z4787,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,Z5496,Z1182,Z1182⟩,⟨Z2260,(R Z7311 u31 31),Z2260,Z2260⟩,Z3616⟩,⟨⟨Z515,Z4937,Z515,Z515⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5638,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z7723 u108 108),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z4028⟩,⟨⟨(R u7 Z716 7),Z5048,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1787,(R (R Z5827 u109 109) u127 127),Z1787,Z1787⟩,(R (R Z2927 u116 116) u118 118),Z4334⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4655,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5396 u109 109) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2062,(R Z6983 u31 31),Z2062,Z2062⟩,Z3428⟩,⟨⟨(R u7 Z342 7),(R (R Z4818 u93 93) u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1224,(R (R Z5531 u93 93) u127 127),Z1224,Z1224⟩,⟨Z2407,(R Z7367 u31 31),Z2407,Z2407⟩,Z3756⟩,⟨⟨Z555,Z4960,Z555,Z555⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5681 u109 109),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R Z2661 u116 116),(R (R (R Z7755 u28 28) u92 92) u108 108),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4088⟩,⟨⟨Z784,(R Z5239 u109 109),Z784,Z784⟩,⟨Z1819,(R Z5852 u127 127),Z1819,Z1819⟩,(R u57 Z3020 57),(R Z4399 u93 93)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4688,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1088,(R (R Z5423 u93 93) u109 109),Z1088,Z1088⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R (R Z7128 u28 28) u31 31) u92 92),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,Z3517⟩,⟨⟨(R u1 Z402 1),Z4846,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1282 u93 93),(R Z5572 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2459,(R (R Z7457 u31 31) u108 108),Z2459,Z2459⟩,Z3858⟩,⟨⟨Z609,Z4985,Z609,Z609⟩,⟨(R Z1658 u92 92),(R Z5701 u127 127),(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u117 Z2757 117),(R Z7823 u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z4227⟩,⟨⟨(R u1 Z817 1),Z5298,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 Z1838 52),Z6758,(R u52 Z1838 52),(R u52 Z1838 52)⟩,(R u52 Z3079 52),(R Z4466 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4600,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z901 84),(R Z5337 u93 93),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6873,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,Z3319⟩,⟨⟨(R u102 Z291 102),(R Z4750 u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u7 Z1145 7),Z5476,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2236 u108 108),(R (R Z7254 u28 28) u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3574⟩,⟨⟨Z478,Z4889,Z478,Z478⟩,⟨Z1378,Z5620,Z1378,Z1378⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7604 u31 31),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,(R Z3995 u93 93)⟩,⟨⟨Z689,(R Z5033 u109 109),Z689,Z689⟩,⟨(R u102 Z1751 102),(R Z5810 u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u117 Z2863 117),Z4292⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4632 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z947 84),(R Z5382 u109 109),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2022 71),Z6931,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3375⟩,⟨⟨(R u71 Z326 71),Z4793,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1203 u20 20),Z5506,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 Z2299 46),(R Z7339 u108 108),(R u46 Z2299 46),(R u46 Z2299 46)⟩,Z3633⟩,⟨⟨Z535,(R Z4944 u109 109),Z535,Z535⟩,⟨(R u126 Z1539 126),Z5644,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u52 Z2619 52),(R (R (R Z7735 u28 28) u31 31) u92 92),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z4040⟩,⟨⟨Z768,(R Z5055 u127 127),Z768,Z768⟩,⟨Z1794,(R Z5835 u109 109),Z1794,Z1794⟩,(R u57 Z2946 57),Z4352⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4668,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z5401,Z1023,Z1023⟩,⟨(R u102 Z2069 102),(R (R (R Z6997 u28 28) u92 92) u108 108),(R u102 Z2069 102),(R u102 Z2069 102)⟩,Z3446⟩,⟨⟨(R u71 Z362 71),(R Z4824 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1232,(R Z5556 u93 93),Z1232,Z1232⟩,⟨Z2420,(R Z7392 u108 108),Z2420,Z2420⟩,Z3795⟩,⟨⟨Z564,(R Z4965 u127 127),Z564,Z564⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5686 u109 109) u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2665,(R (R (R Z7763 u28 28) u92 92) u108 108),Z2665,Z2665⟩,Z4096⟩,⟨⟨Z798,Z5255,Z798,Z798⟩,⟨Z1825,Z5860,Z1825,Z1825⟩,(R u57 Z3030 57),(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4702,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5429 u93 93),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2125 121),(R Z7154 u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3524⟩,⟨⟨(R u65 Z421 65),Z4869,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5578 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2472,Z7476,Z2472,Z2472⟩,Z3864⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z4994 u109 109),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1689 65),(R Z5789 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z4247⟩,⟨⟨(R u65 Z845 65),Z5304,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1857,(R Z6809 u31 31),Z1857,Z1857⟩,(R (R (R (R Z3121 u92 92) u108 108) u116 116) u122 122),Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4611,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z905 84),(R Z5344 u109 109),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1987 7),Z6895,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3323⟩,⟨⟨(R u7 Z302 7),(R Z4776 u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1163 71),(R Z5483 u109 109),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2240 u108 108),(R Z7262 u31 31),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3591⟩,⟨⟨(R u106 Z484 106),Z4895,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1386,(R Z5626 u109 109),Z1386,Z1386⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7646 u28 28) u92 92),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z4002⟩,⟨⟨(R Z700 u110 110),Z5037,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z5817 u109 109),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u52 Z2884 52),Z4304⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4643 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z958,Z5387,Z958,Z958⟩,⟨Z2038,(R Z6955 u108 108),Z2038,Z2038⟩,Z3385⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4798 u127 127),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1212,(R Z5516 u93 93),Z1212,Z1212⟩,⟨(R Z2321 u61 61),Z7350,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3696⟩,⟨⟨(R Z544 u79 79),Z4949,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u126 Z1545 126),(R Z5672 u109 109),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2626,(R (R (R Z7740 u28 28) u31 31) u92 92),Z2626,Z2626⟩,Z4055⟩,⟨⟨Z774,Z5202,Z774,Z774⟩,⟨Z1803,Z5840,Z1803,Z1803⟩,(R u121 Z2956 121),(R Z4367 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4674,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1053 117),Z5406,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2073,(R Z7006 u31 31),Z2073,Z2073⟩,Z3472⟩,⟨⟨(R u71 Z366 71),Z4832,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),(R (R Z5561 u93 93) u109 109),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z7433,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3824⟩,⟨⟨Z583,(R Z4972 u93 93),Z583,Z583⟩,⟨Z1641,Z5691,Z1641,Z1641⟩,⟨(R u52 Z2671 52),(R Z7779 u31 31),(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z4112⟩,⟨⟨Z803,Z5280,Z803,Z803⟩,⟨Z1829,(R Z5867 u127 127),Z1829,Z1829⟩,(R u57 Z3034 57),(R Z4439 u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4707 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1116,Z5440,Z1116,Z1116⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z7179 u31 31),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,Z3530⟩,⟨⟨(R u65 Z430 65),Z4874,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1331,(R (R Z5585 u93 93) u127 127),Z1331,Z1331⟩,⟨Z2500,(R Z7513 u31 31),Z2500,Z2500⟩,Z3880⟩,⟨⟨Z654,Z4999,Z654,Z654⟩,⟨(R u65 Z1698 65),(R Z5794 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R u117 Z2771 117) u125 125),Z4255⟩,⟨⟨(R u65 Z853 65),(R Z5312 u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1869 u108 108) u116 116),(R (R Z6842 u28 28) u92 92),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,(R (R Z3232 u61 61) u64 64),Z4495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4590 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z873,Z5322,Z873,Z873⟩,⟨(R u102 Z1951 102),(R Z6855 u31 31),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z269 u38 38),(R Z4732 u127 127),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R Z1127 u118 118),Z5448,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2196,Z7199,Z2196,Z2196⟩,Z3550⟩,⟨⟨Z452,(R Z4881 u109 109),Z452,Z452⟩,⟨(R (R Z1340 u92 92) u122 122),Z5592,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R (R Z2506 u108 108) u110 110),(R Z7532 u31 31),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,Z3886⟩,⟨⟨(R u46 Z665 46),Z5023,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u102 Z1739 102),Z5800,(R u102 Z1739 102),(R u102 Z1739 102)⟩,Z2842,Z4278⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4620 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z932,(R Z5355 u109 109),Z932,Z932⟩,⟨(R u71 Z2010 71),Z6921,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3339⟩,⟨⟨(R u7 Z315 7),(R Z4783 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),Z5491,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2251,(R Z7298 u31 31),Z2251,Z2251⟩,Z3613⟩,⟨⟨Z496,(R Z4903 u127 127),Z496,Z496⟩,⟨(R Z1392 u92 92),Z5633,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R Z7691 u28 28) u92 92),(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z4024⟩,⟨⟨(R u7 Z707 7),Z5044,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1773,(R Z5823 u109 109),Z1773,Z1773⟩,Z2914,(R Z4314 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4649,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1008 84),(R Z5392 u109 109),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u102 Z2058 102),Z6975,(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3422⟩,⟨⟨(R u7 Z339 7),Z4810,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1221 84),(R Z5526 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2402,(R (R Z7359 u28 28) u92 92),Z2402,Z2402⟩,Z3739⟩,⟨⟨Z550,Z4957,Z550,Z550⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5678,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨Z2658,(R (R (R Z7750 u28 28) u92 92) u108 108),Z2658,Z2658⟩,(R Z4068 u93 93)⟩,⟨⟨Z780,(R (R Z5227 u93 93) u109 109),Z780,Z780⟩,⟨Z1816,(R Z5846 u127 127),Z1816,Z1816⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4392 u93 93) u109 109)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4684,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1077,Z5415,Z1077,Z1077⟩,⟨Z2083,(R (R Z7072 u28 28) u92 92),Z2083,Z2083⟩,Z3503⟩,⟨⟨(R u1 Z389 1),Z4842,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z5567 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u46 Z2455 46),(R (R (R Z7449 u28 28) u92 92) u108 108),(R u46 Z2455 46),(R u46 Z2455 46)⟩,Z3837⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z4979,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R Z1654 u92 92),(R Z5697 u127 127),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u52 Z2680 52),Z7798,(R u52 Z2680 52),(R u52 Z2680 52)⟩,(R Z4199 u93 93)⟩,⟨⟨(R Z808 u79 79),(R Z5289 u109 109),(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u52 Z1835 52),(R (R Z6738 u28 28) u92 92),(R u52 Z1835 52),(R u52 Z1835 52)⟩,(R u121 Z3059 121),Z4462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4596,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z892 84),(R Z5333 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z6863,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,(R u126 Z3306 126)⟩,⟨⟨Z287,Z4745,Z287,Z287⟩,⟨(R u7 Z1135 7),(R Z5453 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2212,(R (R Z7250 u28 28) u92 92),Z2212,Z2212⟩,Z3568⟩,⟨⟨(R u106 Z473 106),Z4886,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z5597 u127 127),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R (R Z7593 u28 28) u92 92) u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3984⟩,⟨⟨Z683,(R Z5029 u109 109),Z683,Z683⟩,⟨(R u106 Z1746 106),(R Z5806 u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u117 Z2854 117),Z4288⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4627 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z943,Z5360,Z943,Z943⟩,⟨(R u71 Z2018 71),Z6927,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3353⟩,⟨⟨(R u71 Z321 71),Z4790,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1184,Z5497,Z1184,Z1184⟩,⟨Z2261,(R Z7323 u31 31),Z2261,Z2261⟩,Z3617⟩,⟨⟨Z522,Z4939,Z522,Z522⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5640,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),(R Z7729 u108 108),(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z4030⟩,⟨⟨(R u7 Z720 7),Z5049,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,(R Z5829 u109 109),Z1788,Z1788⟩,(R Z2928 u118 118),(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4663,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),Z5397,(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u84 Z1020 84) u92 92) u116 116)⟩,⟨Z2064,(R Z6988 u108 108),Z2064,Z2064⟩,Z3441⟩,⟨⟨(R u7 Z343 7),(R Z4820 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1225 84),(R Z5552 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2413,(R Z7379 u108 108),Z2413,Z2413⟩,Z3763⟩,⟨⟨Z557,Z4961,Z557,Z557⟩,⟨Z1606,(R Z5682 u109 109),Z1606,Z1606⟩,⟨(R Z2662 u116 116),(R (R Z7756 u28 28) u92 92),(R Z2662 u116 116),(R Z2662 u116 116)⟩,(R Z4091 u109 109)⟩,⟨⟨Z795,Z5245,Z795,Z795⟩,⟨(R u52 Z1821 52),Z5854,(R u52 Z1821 52),(R u52 Z1821 52)⟩,(R u57 Z3021 57),(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4691 u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5424 u93 93),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R (R Z7130 u28 28) u92 92),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3519⟩,⟨⟨(R u1 Z405 1),Z4847,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1288,(R Z5574 u93 93),Z1288,Z1288⟩,⟨Z2461,(R Z7458 u31 31),Z2461,Z2461⟩,Z3859⟩,⟨⟨Z615,Z4986,Z615,Z615⟩,⟨Z1659,Z5705,Z1659,Z1659⟩,⟨(R u117 Z2758 117),(R Z7827 u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z4231⟩,⟨⟨(R u1 Z823 1),Z5300,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1845,(R Z6760 u108 108),Z1845,Z1845⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4467 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4602,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z902 84),(R Z5338 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R Z6874 u108 108),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,Z3320⟩,⟨⟨(R u102 Z292 102),Z4771,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u7 Z1148 7),Z5478,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2237 u108 108),(R (R Z7256 u28 28) u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3575⟩,⟨⟨(R u106 Z479 106),Z4891,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1379,Z5622,Z1379,Z1379⟩,⟨(R u121 Z2547 121),(R Z7634 u31 31),(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z3996 u93 93)⟩,⟨⟨Z690,(R Z5034 u109 109),Z690,Z690⟩,⟨(R u106 Z1752 106),Z5814,(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R u117 Z2864 117),Z4294⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4639 u109 109),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z948 84),Z5383,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2023 71),Z6940,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3378⟩,⟨⟨(R u71 Z328 71),Z4794,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1204 u20 20),(R Z5507 u127 127),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u46 Z2304 46),Z7340,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3642⟩,⟨⟨(R Z540 u79 79),Z4945,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u126 Z1541 126),Z5645,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u52 Z2620 52),(R (R (R Z7736 u28 28) u31 31) u92 92),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z4041⟩,⟨⟨Z770,(R Z5056 u127 127),Z770,Z770⟩,⟨Z1796,(R (R Z5836 u109 109) u127 127),Z1796,Z1796⟩,(R u57 Z2947 57),Z4359⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4670 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1025,(R Z5402 u127 127),Z1025,Z1025⟩,⟨(R u102 Z2070 102),(R (R Z6998 u28 28) u92 92),(R u102 Z2070 102),(R u102 Z2070 102)⟩,Z3469⟩,⟨⟨(R u71 Z363 71),(R (R Z4825 u93 93) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1235,(R Z5557 u93 93),Z1235,Z1235⟩,⟨Z2423,Z7396,Z2423,Z2423⟩,Z3800⟩,⟨⟨Z573,(R Z4967 u93 93),Z573,Z573⟩,⟨Z1634,Z5687,Z1634,Z1634⟩,⟨(R u52 Z2667 52),(R (R (R Z7765 u28 28) u92 92) u108 108),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z4100⟩,⟨⟨Z799,Z5256,Z799,Z799⟩,⟨(R u52 Z1826 52),(R Z5861 u127 127),(R u52 Z1826 52),(R u52 Z1826 52)⟩,(R u57 Z3031 57),(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4703,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1103,Z5431,Z1103,Z1103⟩,⟨(R u106 Z2171 106),Z7158,(R u106 Z2171 106),(R u106 Z2171 106)⟩,Z3525⟩,⟨⟨(R u65 Z422 65),Z4870,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5579 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2488,Z7478,Z2488,Z2488⟩,Z3866⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),Z4995,(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u65 Z1692 65),(R Z5790 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z4248⟩,⟨⟨(R u65 Z847 65),Z5305,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6820 u31 31),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,(R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122),Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4612,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z906 84),Z5345,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1990 7),(R (R Z6907 u28 28) u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3325⟩,⟨⟨(R u7 Z304 7),Z4778,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R Z5485 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2247,(R Z7268 u108 108),Z2247,Z2247⟩,Z3593⟩,⟨⟨(R u106 Z485 106),Z4896,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R Z1388 u92 92),(R Z5627 u109 109),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2560,(R (R (R Z7648 u28 28) u92 92) u108 108),Z2560,Z2560⟩,Z4004⟩,⟨⟨(R Z701 u110 110),Z5039,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u102 Z1757 102),(R Z5818 u109 109),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R u52 Z2885 52),Z4306⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4644 u109 109),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z969,Z5388,Z969,Z969⟩,⟨(R Z2052 u38 38),Z6959,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3388⟩,⟨⟨Z334,(R Z4799 u93 93),Z334,Z334⟩,⟨(R u84 Z1213 84),(R Z5519 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R (R (R Z7353 u28 28) u31 31) u92 92),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3716⟩,⟨⟨(R Z545 u79 79),Z4950,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u126 Z1546 126),Z5673,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2632,(R (R Z7741 u28 28) u92 92),Z2632,Z2632⟩,Z4059⟩,⟨⟨Z775,Z5210,Z775,Z775⟩,⟨Z1805,Z5841,Z1805,Z1805⟩,(R u121 Z2957 121),(R Z4371 u93 93)⟩⟩,⟨⟨⟨Z141,Z4676,Z141,Z141⟩,⟨(R u117 Z1056 117),(R Z5407 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2074,Z7016,Z2074,Z2074⟩,Z3491⟩,⟨⟨(R u71 Z367 71),Z4833,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1250 57),(R (R Z5563 u93 93) u109 109),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z7439,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3825⟩,⟨⟨(R Z593 u92 92),(R Z4973 u93 93),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1642,(R Z5692 u127 127),Z1642,Z1642⟩,⟨(R u52 Z2672 52),(R Z7781 u31 31),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z4115⟩,⟨⟨Z804,Z5282,Z804,Z804⟩,⟨(R u52 Z1830 52),(R Z5868 u127 127),(R u52 Z1830 52),(R u52 Z1830 52)⟩,(R u121 Z3046 121),Z4443⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4708 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1119,Z5441,Z1119,Z1119⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z7192 u28 28) u92 92),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,Z3531⟩,⟨⟨(R u65 Z431 65),(R Z4875 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1336 u92 92) u122 122),(R (R Z5586 u93 93) u127 127),(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R (R Z2501 u108 108) u110 110),(R Z7518 u108 108),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,Z3881⟩,⟨⟨(R u46 Z656 46),Z5000,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u65 Z1704 65),(R (R Z5795 u109 109) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2825,(R Z4259 u93 93)⟩,⟨⟨(R u65 Z854 65),Z5315,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1870 u108 108) u116 116),(R (R (R Z6844 u28 28) u92 92) u108 108),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,(R (R (R Z3233 u31 31) u61 61) u64 64),Z4496⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23025 ok23025)
