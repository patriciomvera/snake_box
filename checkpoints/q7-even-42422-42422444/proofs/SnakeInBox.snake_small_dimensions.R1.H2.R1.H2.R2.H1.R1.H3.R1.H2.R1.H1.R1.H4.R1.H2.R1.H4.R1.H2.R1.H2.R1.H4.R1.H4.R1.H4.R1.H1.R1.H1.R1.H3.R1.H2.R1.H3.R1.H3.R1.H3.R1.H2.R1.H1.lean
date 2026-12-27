import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1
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
private def s30570 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 891820491110137924) (lf 57349)) (node (lf 6375596055) (lf 116553870311435) (lf 6375596055) (lf 6375596055)) (node (lf 12685107373) (lf 8412670160794827784246) (lf 12685107373) (lf 12685107373)) (node (lf 6376087639) (lf 101164197412872) (lf 6376087639) (lf 6376087639))) (node (node (lf 9740205143287027277830) (lf 3457383) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 12148056197) (lf 1117019160485757030) (lf 12148056197) (lf 12148056197)) (node (lf 55530505183301) (lf 8486457142587358347328) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099004218327990436) (lf 8781559983183671934988) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 11879587985) (lf 819749693805658123) (lf 11879587985) (lf 11879587985)) (node (lf 846773498580123812) (lf 6715425585324827770924) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1663051) (lf 8486529211176512684116) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 87971265249306) (lf 679987) (lf 679987))) (node (node (lf 7896026205551489900678) (lf 981884780365135883) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002857885867424759972) (lf 7379562419573154644020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14698569875) (lf 1103492970520854566) (lf 14698569875) (lf 14698569875)) (node (lf 3219847) (lf 891813892429758502) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1204359) (lf 3506491) (lf 122058542219358) (lf 1204359)) (node (lf 53330676293657) (lf 126453166161996) (lf 53330676293657) (lf 53330676293657)) (node (lf 864796144299327662) (lf 8265006138411358617658) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1004422578034032798) (lf 7674755336560062316552) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 9887797105876965343236) (lf 3252619) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15503515811) (lf 6863008534118911098904) (lf 15503515811) (lf 15503515811)) (node (lf 1026930679425286276) (lf 963880277192048712) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805726941351) (lf 12751896596) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14161207443) (lf 1026915282100977708) (lf 14161207443) (lf 14161207443)) (node (lf 16040452267) (lf 8264979109117012951084) (lf 16040452267) (lf 16040452267)) (node (lf 5436465223) (lf 9150612001129799385178) (lf 5436465223) (lf 5436465223)) (node (lf 2007221) (lf 909811794104107034) (lf 2007221) (lf 2007221))) (node (node (lf 101715094446217) (lf 900822184887795723) (lf 101715094446217) (lf 101715094446217)) (node (lf 105015642841239) (lf 954862082686812212) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641470487) (lf 134703731949642) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260681) (lf 96768432144426) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483134469) (lf 3342663) (lf 130855172161606) (lf 2483134469)) (node (lf 2617548835) (lf 1117009265149542484) (lf 2617548835) (lf 2617548835)) (node (lf 141300197744817) (lf 1116994970222952506) (lf 141300197744817) (lf 141300197744817)) (node (lf 9445746397716005126304) (lf 693631315408535564) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1302673) (lf 3539327) (lf 1302673) (lf 1302673)) (node (lf 101166882275492) (lf 8412580072309605793816) (lf 101166882275492) (lf 101166882275492)) (node (lf 127007083520195) (lf 8265123239698251857992) (lf 127007083520195) (lf 127007083520195)) (node (lf 16040878251) (lf 87970996813846) (lf 16040878251) (lf 16040878251))) (node (node (lf 14295408787) (lf 98965106819124) (lf 14295408787) (lf 14295408787)) (node (lf 1450157) (lf 963864884029259820) (lf 1450157) (lf 1450157)) (node (lf 16040714439) (lf 1103503963624030216) (lf 16040714439) (lf 16040714439)) (node (lf 16577781943) (lf 7453367399271520305184) (lf 16577781943) (lf 16577781943))) (node (node (lf 14698111123) (lf 1116994970222805003) (lf 14698111123) (lf 14698111123)) (node (lf 136902151184567) (lf 8412697181293080428596) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 828743704423596040) (lf 1794139) (lf 1794139)) (node (lf 3162391) (lf 999903582692818992) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7231862348606289805445) (lf 3359067) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140078338083) (lf 1026943867054456839) (lf 29140078338083) (lf 29140078338083)) (node (lf 97322144410151951708749891) (lf 8043681241621995257920) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1859747) (lf 104465953816588) (lf 1859747) (lf 1859747))) (node (node (lf 3288473613) (lf 963853892201398296) (lf 3288473613) (lf 3288473613)) (node (lf 1417261) (lf 8043735262827291246616) (lf 1417261) (lf 1417261)) (node (lf 57729796874309) (lf 1026940568519524428) (lf 57729796874309) (lf 57729796874309)) (node (lf 1958095) (lf 12751912982) (lf 1958095) (lf 1958095))) (node (node (lf 47832447049751) (lf 1035926879402246196) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170915) (lf 8412697176895033917484) (lf 12148170915) (lf 12148170915)) (node (lf 1728595) (lf 16442933274) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 7453250307880231714852) (lf 2007229) (lf 2007229))) (node (node (lf 12684894349) (lf 109956263641095) (lf 12684894349) (lf 12684894349)) (node (lf 172627285393450) (lf 8412580088802280210486) (lf 172627285393450) (lf 172627285393450)) (node (lf 999920078253801626) (lf 7453205256490795139080) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195173) (lf 909835988728627270) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548869) (lf 3424565) (lf 909835989131280454) (lf 548869)) (node (lf 14966595743) (lf 117657073008716) (lf 14966595743) (lf 14966595743)) (node (lf 1581245) (lf 8412679167994082541622) (lf 1581245) (lf 1581245)) (node (lf 105784551419033653416149022) (lf 12751798280) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 13490135177) (lf 3342697) (lf 13490135177) (lf 13490135177)) (node (lf 125906229502117) (lf 7379472332187444281368) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115943860034904130) (lf 8486466149786613104704) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 57731273482311) (lf 7453178241490100633620) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1204243) (lf 94563100622855) (lf 1204243) (lf 1204243)) (node (lf 846773498580074636) (lf 7896017206044386557996) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14698504387) (lf 8412697199984778100822) (lf 14698504387) (lf 14698504387)) (node (lf 2007251) (lf 93468823470106) (lf 2007251) (lf 2007251))) (node (node (lf 13745439023113) (lf 1008906378532012043) (lf 13745439023113) (lf 13745439023113)) (node (lf 1499191) (lf 8043645206227906461748) (lf 1499191) (lf 1499191)) (node (lf 186922681647172) (lf 134701315325990) (lf 186922681647172) (lf 186922681647172)) (node (lf 3293443) (lf 1071957877524906022) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1335435) (lf 3408193) (lf 891820485338775620) (lf 1335435)) (node (lf 10805829785) (lf 136348770959436) (lf 10805829785) (lf 10805829785)) (node (lf 860289795624386718) (lf 7822320309438543102010) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 193520556818464) (lf 114358336749576) (lf 193520556818464) (lf 193520556818464))) (node (node (lf 774698310208405636) (lf 3449251) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8486322024707295297670) (lf 8412535036313332006936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630279) (lf 1035937872303718472) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846502) (lf 891794097059708948) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1220629) (lf 1035922479140667403) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 7822284272944942678060) (lf 1450033) (lf 1450033)) (node (lf 6375989323) (lf 9150621011627589025888) (lf 6375989323) (lf 6375989323)) (node (lf 8121147479) (lf 7453223284083444187168) (lf 8121147479) (lf 8121147479))) (node (node (lf 828750302635278484) (lf 963872583899070522) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 7010591510958326464662) (lf 1026919677798481972) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12618104422856248672278) (lf 1103496271069052996) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244301) (lf 12349423658) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3260747) (lf 13959495760) (lf 4630814725)) (node (lf 2886000675) (lf 1008923970718318603) (lf 2886000675) (lf 2886000675)) (node (lf 106115288670369) (lf 8412679170193105797178) (lf 106115288670369) (lf 106115288670369)) (node (lf 6913040483) (lf 855774098549407756) (lf 6913040483) (lf 6913040483))) (node (node (lf 1433739) (lf 810731504870522904) (lf 1433739) (lf 1433739)) (node (lf 101166882259080) (lf 7896107267041817853976) (lf 101166882259080) (lf 101166882259080)) (node (lf 7896134315035445444742) (lf 8486529204579442917448) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15973761194) (lf 855775198732140566) (lf 15973761194) (lf 15973761194))) (node (node (lf 14295441557) (lf 954862086377865268) (lf 14295441557) (lf 14295441557)) (node (lf 12953460881) (lf 1035922479140929580) (lf 12953460881) (lf 12953460881)) (node (lf 53331750412361) (lf 1103464382010146836) (lf 53331750412361) (lf 53331750412361)) (node (lf 206716307161192) (lf 891800694129475616) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 120409073868947) (lf 105562445021248) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953526453) (lf 9150593965840568942644) (lf 12953526453) (lf 12953526453)) (node (lf 1558297154224275530) (lf 855766401699463176) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293463) (lf 11812012080) (lf 3293463) (lf 3293463)))) (node (node (node (lf 319495) (lf 3539291) (lf 319495) (lf 319495)) (node (lf 55528894275589) (lf 1035951068658057312) (lf 55528894275589) (lf 55528894275589)) (node (lf 15235326147) (lf 9150485886046581620800) (lf 15235326147) (lf 15235326147)) (node (lf 57731139264549) (lf 12349177868) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 5435957257) (lf 981868287690473483) (lf 5435957257) (lf 5435957257)) (node (lf 24741897609229) (lf 8043744270026546003992) (lf 24741897609229) (lf 24741897609229)) (node (lf 12101532530700077023300) (lf 1117015860944044108) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16040730801) (lf 107762206408726) (lf 16040730801) (lf 16040730801))) (node (node (lf 84023517546408279781031942) (lf 837769590141796363) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 9150593961442522431532) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 1103492970118201376) (lf 6107619411) (lf 6107619411)) (node (lf 25636552814) (lf 104465954013220) (lf 25636552814) (lf 25636552814))) (node (node (lf 846764701211852940) (lf 963880280480464968) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 105016045559979) (lf 8043681236124437119030) (lf 105016045559979) (lf 105016045559979)) (node (lf 1810651) (lf 91268592222216) (lf 1810651) (lf 1810651)) (node (lf 3211559) (lf 1071965575314260038) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548883) (lf 3359031) (lf 936859785918808138) (lf 548883)) (node (lf 12819095703) (lf 123154362794060) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405495) (lf 9150566945342316298294) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025162959) (lf 7453367386077380771848) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 221195) (lf 3342703) (lf 221195) (lf 221195)) (node (lf 1368103) (lf 8043555118842196099096) (lf 1368103) (lf 1368103)) (node (lf 125907571876035) (lf 9150566950839874437184) (lf 125907571876035) (lf 125907571876035)) (node (lf 65427989127239) (lf 90169885884436) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1812127763) (lf 954857688062918700) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 9150395803058917769260) (lf 3154468903) (lf 3154468903)) (node (lf 44535388921869) (lf 9150593984532266614870) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023603) (lf 12349292570) (lf 2023603) (lf 2023603))) (node (node (lf 1261025489527668744) (lf 1035927978913873974) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1396180759362289702) (lf 900818886621462580) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 117112149942421) (lf 134701986414640) (lf 117112149942421) (lf 117112149942421)) (node (lf 3449251) (lf 999903582021730342) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597603) (lf 3547567) (lf 13154189380) (lf 1597603)) (node (lf 12953329817) (lf 1008922871206674439) (lf 12953329817) (lf 12953329817)) (node (lf 175926222913568) (lf 8412616119798322495546) (lf 175926222913568) (lf 175926222913568)) (node (lf 141302345490641) (lf 130851011411976) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 385041) (lf 3187075) (lf 385041) (lf 385041)) (node (lf 12416589991) (lf 7896044216647034552344) (lf 12416589991) (lf 12416589991)) (node (lf 47834057990211) (lf 8265096218100487585864) (lf 47834057990211) (lf 47834057990211)) (node (lf 9076870067985174806694) (lf 122055723565076) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 46732801155093) (lf 819754097288069172) (lf 46732801155093) (lf 46732801155093)) (node (lf 1369129474381430828) (lf 8412580083304722071596) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14027448523) (lf 1103469878763061256) (lf 14027448523) (lf 14027448523)) (node (lf 974903) (lf 7453250305681208459296) (lf 974903) (lf 974903))) (node (node (lf 1269787) (lf 981886982677020730) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 8486457135990288580660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804653068487) (lf 1103512763877933126) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244303) (lf 7674755355251759988778) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074084997) (lf 3375445) (lf 11074084997) (lf 11074084997)) (node (lf 12013838499) (lf 1117010363385823243) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933595545760) (lf 8486511182484352008250) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15504023779) (lf 7453232280287582666764) (lf 15504023779) (lf 15504023779))) (node (node (lf 1695879) (lf 819738704393715736) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 8486403077401597247512) (lf 102816082665643) (lf 102816082665643)) (node (lf 8486466157489704943750) (lf 1026937269984591948) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 827469) (lf 882806692101259286) (lf 827469) (lf 827469))) (node (node (lf 14295408773) (lf 981883680853491723) (lf 14295408773) (lf 14295408773)) (node (lf 1466419) (lf 8412670155297269645356) (lf 1466419) (lf 1466419)) (node (lf 12396644407632502292496) (lf 1103490770423824406) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140754200477940) (lf 909815092638990368) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 12684894363) (lf 981890277923356683) (lf 12684894363) (lf 12684894363)) (node (lf 136901614280857) (lf 837769591349788726) (lf 136901614280857) (lf 136901614280857)) (node (lf 12765570287405265141786) (lf 7674521149379438624776) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162395) (lf 114361961480272) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1368199) (lf 3342687) (lf 1368199) (lf 1368199)) (node (lf 12148056227) (lf 1117015862219309152) (lf 12148056227) (lf 12148056227)) (node (lf 14161633475) (lf 1008911876090331200) (lf 14161633475) (lf 14161633475)) (node (lf 7047258181) (lf 999903580276899852) (lf 7047258181) (lf 7047258181))) (node (node (lf 82209907429036952849055752) (lf 1026904284635267079) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 3288703013) (lf 8412697165899917639704) (lf 3288703013) (lf 3288703013)) (node (lf 110514274869385) (lf 8043744303011894837332) (lf 110514274869385) (lf 110514274869385)) (node (lf 15973613744) (lf 111060741341206) (lf 15973613744) (lf 15973613744))) (node (node (lf 118208171548823) (lf 100064618446902) (lf 118208171548823) (lf 118208171548823)) (node (lf 1482805) (lf 819754093328646196) (lf 1482805) (lf 1482805)) (node (lf 14430150867) (lf 1103512761327796256) (lf 14430150867) (lf 14430150867)) (node (lf 17249018081) (lf 909831589339938852) (lf 17249018081) (lf 17249018081))) (node (node (lf 990895282450497676) (lf 1026930672914726919) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 102816351084699) (lf 963870381587398710) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 96766150443016) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 111063023288394) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1071967774740168778) (lf 1204357)) (node (lf 1318945) (lf 125351037075467) (lf 1318945) (lf 1318945)) (node (lf 106115691372703) (lf 9150611981338590085174) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926708973774) (lf 7453376393276635529224) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1269899) (lf 3424627) (lf 1269899) (lf 1269899)) (node (lf 10847144907794593103878) (lf 7084360455804573614104) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 125907571875973) (lf 8486529200181396406336) (lf 125907571875973) (lf 125907571875973)) (node (lf 56631493189671) (lf 909828289731313684) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 12013707411) (lf 981879282806915083) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 8486322023603420708908) (lf 12819243183) (lf 12819243183)) (node (lf 5436448837) (lf 8412724223781565628506) (lf 5436448837) (lf 5436448837)) (node (lf 1108019663920054450) (lf 108861986488346) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 88520954929289) (lf 1116992772475125814) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015777091763) (lf 8265042163909842763828) (lf 105015777091763) (lf 105015777091763)) (node (lf 1098995421161226388) (lf 2007224) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3383707) (lf 108862791794726) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409359877) (lf 3342661) (lf 114362497499206) (lf 1409359877)) (node (lf 15101075617) (lf 1026937272333533268) (lf 15101075617) (lf 15101075617)) (node (lf 106115691389105) (lf 981886979388571706) (lf 106115691389105) (lf 106115691389105)) (node (lf 141302345375905) (lf 6272586616372495335436) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 647199) (lf 3383707) (lf 647199) (lf 647199)) (node (lf 11879620745) (lf 9150422813661565763608) (lf 11879620745) (lf 11879620745)) (node (lf 98530627489893313900199942) (lf 8043744296414825070664) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 84672461881366) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 10268876947) (lf 837768496066019380) (lf 10268876947) (lf 10268876947)) (node (lf 11879702701) (lf 8043681230626878980140) (lf 11879702701) (lf 11879702701)) (node (lf 13893198023) (lf 1103489669972656136) (lf 13893198023) (lf 13893198023)) (node (lf 16712130791) (lf 12349341728) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671579283) (lf 1026922976333217799) (lf 10671579283) (lf 10671579283)) (node (lf 101717107974297) (lf 8412679166894570913844) (lf 101717107974297) (lf 101717107974297)) (node (lf 1108007568553951382) (lf 134705073422430) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3490065) (lf 909828291610361904) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221601413) (lf 3539285) (lf 13221601413) (lf 13221601413)) (node (lf 12013887651) (lf 1026940568519524359) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 9150620990736868098106) (lf 4765294659) (lf 4765294659)) (node (lf 1892579) (lf 93467883945996) (lf 1892579) (lf 1892579))) (node (node (lf 7600842271574581133446) (lf 900803497418096664) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550774955) (lf 1008889885857775640) (lf 12550774955) (lf 12550774955)) (node (lf 40136939708425) (lf 1026938369496236108) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927759) (lf 999900282413105174) (lf 7449927759) (lf 7449927759))) (node (node (lf 30238247673875) (lf 1008905279020367883) (lf 30238247673875) (lf 30238247673875)) (node (lf 3557187603) (lf 8265105209906579554348) (lf 3557187603) (lf 3557187603)) (node (lf 15101206729) (lf 134700241584150) (lf 15101206729) (lf 15101206729)) (node (lf 2105589) (lf 828753601907441700) (lf 2105589) (lf 2105589))) (node (node (lf 14832328845) (lf 1026926274868150283) (lf 14832328845) (lf 14832328845)) (node (lf 16711622809) (lf 7822284278442500816950) (lf 16711622809) (lf 16711622809)) (node (lf 122610245001371) (lf 855768600722751496) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178785) (lf 909834889216999492) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9739988966106397196292) (lf 3490145) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229436579) (lf 1117018059967332359) (lf 125906229436579) (lf 125906229436579)) (node (lf 46734143692867) (lf 7896161332227578953792) (lf 46734143692867) (lf 46734143692867)) (node (lf 13134550210374361710628) (lf 108861046964236) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 14026940557) (lf 1116976279532273688) (lf 14026940557) (lf 14026940557)) (node (lf 103915728511147) (lf 9150593950447406153752) (lf 103915728511147) (lf 103915728511147)) (node (lf 936859236700815496) (lf 8412697198885266473044) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 974931) (lf 936831192845123606) (lf 974931) (lf 974931))) (node (node (lf 118209782210711) (lf 954863182198259723) (lf 118209782210711) (lf 118209782210711)) (node (lf 169328347742228) (lf 8486322028001467220020) (lf 169328347742228) (lf 169328347742228)) (node (lf 14698602707) (lf 1103503965503078436) (lf 14698602707) (lf 14698602707)) (node (lf 17248821441) (lf 8191264186018032074788) (lf 17248821441) (lf 17248821441))) (node (node (lf 2214846487) (lf 1035937872303685639) (lf 2214846487) (lf 2214846487)) (node (lf 846779546229620890) (lf 1035927976699068470) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690001999) (lf 909828288926007304) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260715) (lf 14899675230) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 90117) (lf 3309873) (lf 909834889619652676) (lf 90117)) (node (lf 10805829787) (lf 116557561364556) (lf 10805829787) (lf 10805829787)) (node (lf 1548475) (lf 8486457137089800208438) (lf 1548475) (lf 1548475)) (node (lf 6376087583) (lf 882809989696618504) (lf 6376087583) (lf 6376087583))) (node (node (lf 13490004101) (lf 3178857) (lf 13490004101) (lf 13490004101)) (node (lf 15369412773) (lf 1117019160754192486) (lf 15369412773) (lf 15369412773)) (node (lf 55531042054213) (lf 9150539929242110165056) (lf 55531042054213) (lf 55531042054213)) (node (lf 134155788124324) (lf 9396092940) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 14027071633) (lf 837764092583575563) (lf 14027071633) (lf 14027071633)) (node (lf 792728653582860428) (lf 7084360466799689891884) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12175202411205714526218) (lf 9150611997831264501844) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1666396739890462770) (lf 7453223280784909303834) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7896026205551422750854) (lf 981884783653765174) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9002857885867424759956) (lf 864790089602433076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8043744303020015894674) (lf 1103496269055787046) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3227907) (lf 12349390886) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335431) (lf 3522875) (lf 7674737355146901635140) (lf 1335431)) (node (lf 53330676293649) (lf 136347495530503) (lf 53330676293649) (lf 53330676293649)) (node (lf 864796144299327646) (lf 8412580091001303466042) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843297) (lf 111059801817096) (lf 1843297) (lf 1843297))) (node (node (lf 81000834017446539126980612) (lf 3375481) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282355879) (lf 7084369463003828371480) (lf 12282355879) (lf 12282355879)) (node (lf 8412670170696942895236) (lf 981894675969966152) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 107762072190996) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013756563) (lf 1026915279751708683) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 8412553061706957799468) (lf 12819226791) (lf 12819226791)) (node (lf 6376005711) (lf 9150621008329054142554) (lf 6376005711) (lf 6376005711)) (node (lf 2023543) (lf 8781559990880253329434) (lf 2023543) (lf 2023543))) (node (node (lf 101715631349897) (lf 102259682131979) (lf 101715631349897) (lf 101715631349897)) (node (lf 100617327796375) (lf 963869282075770932) (lf 100617327796375) (lf 100617327796375)) (node (lf 47834326425623) (lf 2007230) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293449) (lf 104465954062378) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630618117) (lf 3424585) (lf 936859780147445834) (lf 4630618117)) (node (lf 2885984291) (lf 981902375571374166) (lf 2885984291) (lf 2885984291)) (node (lf 141300197744801) (lf 8265096210403906191418) (lf 141300197744801) (lf 141300197744801)) (node (lf 1153045214564843680) (lf 8781343810401557757964) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1433745) (lf 83571943604235) (lf 1433745) (lf 1433745)) (node (lf 96768164659336) (lf 8486367048604578218008) (lf 96768164659336) (lf 96768164659336)) (node (lf 118211393167559) (lf 8412697192288196706376) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040681643) (lf 7453223278585886048278) (lf 16040681643) (lf 16040681643))) (node (node (lf 117110136283283) (lf 98961147199499) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751766673) (lf 981879282807177260) (lf 106114751766673) (lf 106114751766673)) (node (lf 16040845519) (lf 134699302060040) (lf 16040845519) (lf 16040845519)) (node (lf 16577650871) (lf 107762877497376) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698373275) (lf 1116994971498381370) (lf 14698373275) (lf 14698373275)) (node (lf 12416639129) (lf 9150566944242804670516) (lf 12416639129) (lf 12416639129)) (node (lf 52232909905947) (lf 7453151213295266594824) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211543) (lf 107763951239216) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1105927) (lf 3391835) (lf 1105927) (lf 1105927)) (node (lf 55528894275619) (lf 1026943869403299936) (lf 55528894275619) (lf 55528894275619)) (node (lf 13356277955) (lf 8265042170506912530496) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 882806691430170636) (lf 1876069) (lf 1876069))) (node (node (lf 5435957261) (lf 963853892469833752) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131685) (lf 8265096191712208519192) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 1117012562409111628) (lf 44535120437257) (lf 44535120437257)) (node (lf 1958063) (lf 999903580947988502) (lf 1958063) (lf 1958063))) (node (node (lf 84022336846697872777953286) (lf 1116991672695062580) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 8486484153190006341676) (lf 12148170899) (lf 12148170899)) (node (lf 5839167571) (lf 1103503964831989786) (lf 5839167571) (lf 5839167571)) (node (lf 1810621) (lf 93469494558756) (lf 1810621) (lf 1810621))) (node (node (lf 14832377997) (lf 109960223096904) (lf 14832377997) (lf 14832377997)) (node (lf 172627285393434) (lf 8486367065097252634678) (lf 172627285393434) (lf 172627285393434)) (node (lf 990912328639266970) (lf 87970057289736) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227941) (lf 936857586492899398) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 286727) (lf 3473717) (lf 13289111622) (lf 286727)) (node (lf 10671579287) (lf 119852807847943) (lf 10671579287) (lf 10671579287)) (node (lf 12685058221) (lf 9150548930943806783542) (lf 12685058221) (lf 12685058221)) (node (lf 123710025195735) (lf 999903580008464392) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 7379382255801213173892) (lf 3244399) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125905692565637) (lf 774702703892070424) (lf 125905692565637) (lf 125905692565637)) (node (lf 97926681079912863791333380) (lf 8265123235300205346880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273482279) (lf 828750302298767380) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 1543675923) (lf 94567060308012) (lf 1543675923) (lf 1543675923)) (node (lf 3288719403) (lf 8043591158634331406380) (lf 3288719403) (lf 3288719403)) (node (lf 981897982089117834) (lf 9150566962934502342742) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007219) (lf 891813891624452122) (lf 2007219) (lf 2007219))) (node (node (lf 18143619768329) (lf 1026920779659116598) (lf 18143619768329) (lf 18143619768329)) (node (lf 30239992635415) (lf 8265006135112823734324) (lf 30239992635415) (lf 30239992635415)) (node (lf 186922681647124) (lf 1103512761730449446) (lf 186922681647124) (lf 186922681647124)) (node (lf 3318163) (lf 891817190964641830) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3440961) (lf 114362363281476) (lf 1597579)) (node (lf 12953329823) (lf 963886877550231636) (lf 12953329823) (lf 12953329823)) (node (lf 1581121) (lf 7896107285733515526202) (lf 1581121) (lf 1581121)) (node (lf 1585320401457250336) (lf 936823496263729160) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 139275) (lf 3473785) (lf 139275) (lf 139275)) (node (lf 11879637157) (lf 8486322012608304431128) (lf 11879637157) (lf 11879637157)) (node (lf 47834058006599) (lf 1117002666804346952) (lf 47834058006599) (lf 47834058006599)) (node (lf 1071983720075411622) (lf 111060607123476) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 29138736029715) (lf 1116987274648551468) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737416622125) (lf 7896071249239915102252) (lf 35737416622125) (lf 35737416622125)) (node (lf 6375989319) (lf 9150621013826612281444) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 828753601639006240) (lf 8121147447) (lf 8121147447))) (node (node (lf 828746454143238280) (lf 963872580610506763) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651925158) (lf 1116991671688069172) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12618104419007622332438) (lf 16443277380) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3293453) (lf 999900283755282474) (lf 3293453) (lf 3293453)))) (node (node (node (lf 78582687194285503361908741) (lf 3178833) (lf 14899019870) (lf 78582687194285503361908741)) (node (lf 3422871587) (lf 1026938371845161046) (lf 3422871587) (lf 3422871587)) (node (lf 141300197695665) (lf 8486466146488078221370) (lf 141300197695665) (lf 141300197695665)) (node (lf 6778806307) (lf 7453223273088327909388) (lf 6778806307) (lf 6778806307))) (node (node (lf 1695883) (lf 810731505138958360) (lf 1695883) (lf 1695883)) (node (lf 1400875) (lf 8043681219631762702360) (lf 1400875) (lf 1400875)) (node (lf 8486430125394151096454) (lf 9150611991234194735176) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15973564586) (lf 91269531746326) (lf 15973564586) (lf 15973564586))) (node (node (lf 117108257235077) (lf 963869285364187188) (lf 117108257235077) (lf 117108257235077)) (node (lf 1581233) (lf 1116987273641558060) (lf 1581233) (lf 1581233)) (node (lf 53331750395977) (lf 1103469879702585366) (lf 53331750395977) (lf 53331750395977)) (node (lf 206716307161192) (lf 7674755349754201849888) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 8043618172539877081226) (lf 954868683447631936) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115288703129) (lf 8486529193584326639668) (lf 106115288703129) (lf 106115288703129)) (node (lf 1558297154224275482) (lf 7231799291609604079624) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3326231) (lf 107764891713604) (lf 3326231) (lf 3326231)))) (node (node (node (lf 581639) (lf 3211615) (lf 581639) (lf 581639)) (node (lf 10773348923200854310916) (lf 1117015860944044039) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13624729795) (lf 954868679756578880) (lf 13624729795) (lf 13624729795)) (node (lf 6778806341) (lf 891817189219811340) (lf 6778806341) (lf 6778806341))) (node (node (lf 3288604689) (lf 981868290979348504) (lf 3288604689) (lf 3288604689)) (node (lf 3020251173) (lf 8265105198911463276568) (lf 3020251173) (lf 3020251173)) (node (lf 12101532526851584983048) (lf 1035953265466703948) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 17248690353) (lf 882787997316579350) (lf 17248690353) (lf 17248690353))) (node (node (lf 100615582834835) (lf 837769595577647158) (lf 100615582834835) (lf 100615582834835)) (node (lf 12550824099) (lf 8486529189186280128556) (lf 12550824099) (lf 12550824099)) (node (lf 5839151171) (lf 16442982432) (lf 5839151171) (lf 5839151171)) (node (lf 25636552798) (lf 891813892295540772) (lf 25636552798) (lf 25636552798))) (node (node (lf 990879889287708812) (lf 963880280748900424) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 105016045559963) (lf 8265042165009354391606) (lf 105016045559963) (lf 105016045559963)) (node (lf 15101305045) (lf 855777396815904776) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 936859785516154954) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408183) (lf 13557547082) (lf 77978150488493595035746308)) (node (lf 14966579351) (lf 123151745384459) (lf 14966579351) (lf 14966579351)) (node (lf 106115691405487) (lf 8412724203990356328502) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025162911) (lf 7674728314962298044424) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 352267) (lf 3482023) (lf 352267) (lf 352267)) (node (lf 56628540137507) (lf 8412490000317058220056) (lf 56628540137507) (lf 56628540137507)) (node (lf 125908377182403) (lf 8412724209487914467392) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731273252903) (lf 855775198597922836) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5570224147) (lf 954857684640038923) (lf 5570224147) (lf 5570224147)) (node (lf 7449468971) (lf 819749695282135084) (lf 7449468971) (lf 7449468971)) (node (lf 5167996997) (lf 8486529212276024311894) (lf 5167996997) (lf 5167996997)) (node (lf 1859795) (lf 909831588668850202) (lf 1859795) (lf 1859795))) (node (node (lf 88520954929301) (lf 1035927979182309430) (lf 88520954929301) (lf 88520954929301)) (node (lf 1396180759362289686) (lf 7822320306140008218676) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 121510330671253) (lf 16443228344) (lf 121510330671253) (lf 121510330671253)) (node (lf 3457285) (lf 104464745562150) (lf 3457285) (lf 3457285)))) (node (node (node (lf 7158066364012550996100) (lf 3457347) (lf 999906876395864132) (lf 7158066364012550996100)) (node (lf 15100813465) (lf 1008922873824018516) (lf 15100813465) (lf 15100813465)) (node (lf 175926222913568) (lf 8486403096093294919738) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025113761) (lf 855766401967898636) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 647185) (lf 3219847) (lf 647185) (lf 647185)) (node (lf 11879637129) (lf 8043618169236979400728) (lf 11879637129) (lf 11879637129)) (node (lf 56630151012419) (lf 8412670170690432434248) (lf 56630151012419) (lf 56630151012419)) (node (lf 66527500755045) (lf 9932963860) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 46732801122309) (lf 819754091852234763) (lf 46732801122309) (lf 46732801122309)) (node (lf 1369121227842879504) (lf 900814488574951468) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027448519) (lf 1103472077786349576) (lf 14027448519) (lf 14027448519)) (node (lf 7986798679) (lf 104465953980448) (lf 7986798679) (lf 7986798679))) (node (node (lf 32437673615379) (lf 1008908577555300359) (lf 32437673615379) (lf 32437673615379)) (node (lf 9076653868811560468630) (lf 9150539922645040398388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976533143) (lf 16443326538) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260687) (lf 111062083518506) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221568645) (lf 3391829) (lf 13221568645) (lf 13221568645)) (node (lf 15235063971) (lf 1008926169741606919) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595480224) (lf 9150593969139103825978) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1876195) (lf 828755799320117260) (lf 1876195) (lf 1876195))) (node (node (lf 1433759) (lf 837753102634795032) (lf 1433759) (lf 1433759)) (node (lf 11745468587) (lf 9150485864056349065240) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 1035944469373550668) (lf 1646665) (lf 1646665)) (node (lf 827437) (lf 891813891356016662) (lf 827437) (lf 827437))) (node (node (lf 14295670933) (lf 981883684142137396) (lf 14295670933) (lf 14295670933)) (node (lf 3691421747) (lf 8486457131592242069548) (lf 3691421747) (lf 3691421747)) (node (lf 12396644407632502259728) (lf 1103496267982045206) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1153058410315284664) (lf 8781559994178788212768) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10403094669) (lf 1008911878707740736) (lf 10403094669) (lf 10403094669)) (node (lf 12953526425) (lf 8264979114614571089974) (lf 12953526425) (lf 12953526425)) (node (lf 122610379350219) (lf 82472499068936) (lf 122610379350219) (lf 122610379350219)) (node (lf 3195163) (lf 1556664) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1630343) (lf 3375457) (lf 1630343) (lf 1630343)) (node (lf 15369281699) (lf 1035953265466703879) (lf 15369281699) (lf 15369281699)) (node (lf 15235375299) (lf 1026926274868248640) (lf 15235375299) (lf 15235375299)) (node (lf 7047258149) (lf 7453367388276404027404) (lf 7047258149) (lf 7047258149))) (node (node (lf 9731940489) (lf 1026904286984699928) (lf 9731940489) (lf 9731940489)) (node (lf 3288702989) (lf 8486484142194890063896) (lf 3288702989) (lf 3288702989)) (node (lf 114912455614601) (lf 8265105231896812109908) (lf 114912455614601) (lf 114912455614601)) (node (lf 140753461969072) (lf 8191264178321450680342) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 118209782161559) (lf 100060658843659) (lf 118209782161559) (lf 118209782161559)) (node (lf 29140480991253) (lf 7822239241346715402292) (lf 29140480991253) (lf 29140480991253)) (node (lf 14698586323) (lf 1103473179177041956) (lf 14698586323) (lf 14698586323)) (node (lf 17249018049) (lf 12752027684) (lf 17249018049) (lf 17249018049))) (node (node (lf 990895282853150860) (lf 1026930675263766600) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 855787295844221098) (lf 981884780365316150) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332690034775) (lf 104465953783816) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162411) (lf 1071967774337515594) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 13960200272) (lf 1335429)) (node (lf 35736342749209) (lf 125353654517836) (lf 35736342749209) (lf 35736342749209)) (node (lf 105015911309487) (lf 9150620988537844842550) (lf 105015911309487) (lf 105015911309487)) (node (lf 1008928926708973726) (lf 7674737322161552801800) (lf 1008928926708973726) (lf 1008928926708973726))) (node (node (lf 1400971) (lf 3473779) (lf 1400971) (lf 1400971)) (node (lf 88859811120685952352403462) (lf 810731500911099928) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182341) (lf 9150611986836148224064) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808136231) (lf 12349243412) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14161191059) (lf 1008900883591462956) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 9150404810258172526636) (lf 16040468655) (lf 16040468655)) (node (lf 44535388872717) (lf 8486511200076538052698) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040053) (lf 7674755346455666966554) (lf 2040053) (lf 2040053))) (node (node (lf 101715631349911) (lf 864793387331960843) (lf 101715631349911) (lf 101715631349911)) (node (lf 101717107957911) (lf 8412616116499787612212) (lf 101717107957911) (lf 101717107957911)) (node (lf 9003002017000365523092) (lf 134705074077790) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3178761) (lf 111061815083046) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 936857581124190278) (lf 2483101701)) (node (lf 106113677861009) (lf 1026937269984591883) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115691389089) (lf 1008908577555447866) (lf 106115691389089) (lf 106115691389089)) (node (lf 1153045214564942032) (lf 828747003226963980) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 81605370723245044590002182) (lf 3408255) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416491657) (lf 7379562404179991855128) (lf 12416491657) (lf 12416491657)) (node (lf 98531217785703672605851654) (lf 8265105225299742343240) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1621361843598311496) (lf 828750302432985110) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 99516071190675) (lf 864790088797028363) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450159) (lf 8412616112101741101100) (lf 1450159) (lf 1450159)) (node (lf 14966972619) (lf 1103492968507588616) (lf 14966972619) (lf 14966972619)) (node (lf 16712130775) (lf 999900283084193824) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550660251) (lf 1026922976333217803) (lf 12550660251) (lf 12550660251)) (node (lf 136901614297269) (lf 8486466143189543338036) (lf 136901614297269) (lf 136901614297269)) (node (lf 1108003719927611542) (lf 855760904141242376) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178773) (lf 936849889374634032) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074183301) (lf 3359063) (lf 11074183301) (lf 11074183301)) (node (lf 15235113123) (lf 1026940568519524363) (lf 15235113123) (lf 15235113123)) (node (lf 5033730115) (lf 900825483691229248) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 828759097855049740) (lf 15504007363) (lf 15504007363))) (node (node (lf 1187857) (lf 83571944030232) (lf 1187857) (lf 1187857)) (node (lf 12550791339) (lf 1026904284635693080) (lf 12550791339) (lf 12550791339)) (node (lf 57729796874311) (lf 1035945568885194828) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927727) (lf 101165136936982) (lf 7449927727) (lf 7449927727))) (node (node (lf 30238650343447) (lf 1026919677798285319) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959873587) (lf 8412679162496524402732) (lf 3959873587) (lf 3959873587)) (node (lf 14027399313) (lf 1103512760656707606) (lf 14027399313) (lf 14027399313)) (node (lf 2105565) (lf 855775199671664676) (lf 2105565) (lf 2105565))) (node (node (lf 10805747853) (lf 1035933476740448320) (lf 10805747853) (lf 10805747853)) (node (lf 9150449853405433594008) (lf 7896071254737473241142) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 120410684874907) (lf 7453178234893030866952) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211553) (lf 936856486981271620) (lf 3211553) (lf 3211553)))) (node (node (node (lf 79791760533807327459983364) (lf 3514795) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12148121765) (lf 1117018060974129252) (lf 12148121765) (lf 12148121765)) (node (lf 46734412128323) (lf 8043735284817523802176) (lf 46734412128323) (lf 46734412128323)) (node (lf 125909316706469) (lf 7674755338759085572108) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10805715081) (lf 1116976278524854283) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292621) (lf 8486529178191163850776) (lf 97318390292621) (lf 97318390292621)) (node (lf 110514207752328) (lf 8412724220483030745172) (lf 110514207752328) (lf 110514207752328)) (node (lf 974899) (lf 122055857782806) (lf 974899) (lf 974899))) (node (node (lf 6715326495144419672198) (lf 963870384875814966) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 101716973740181) (lf 837768491838160948) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134467) (lf 134701181108260) (lf 14430134467) (lf 14430134467)) (node (lf 3162371) (lf 11006705700) (lf 3162371) (lf 3162371))) (node (node (lf 6375612447) (lf 1035937874518523976) (lf 6375612447) (lf 6375612447)) (node (lf 855786745484361882) (lf 1116992771199696950) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6510338135) (lf 936849886690279432) (lf 6510338135) (lf 6510338135)) (node (lf 3309867) (lf 1507432) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155653) (lf 3375413) (lf 13154893892) (lf 155653)) (node (lf 10805829783) (lf 117656804573260) (lf 10805829783) (lf 10805829783)) (node (lf 12953559221) (lf 8043744286519220420662) (lf 12953559221) (lf 12953559221)) (node (lf 6376054863) (lf 891817188951375880) (lf 6376054863) (lf 6376054863))) (node (node (lf 10268844169) (lf 3211625) (lf 10268844169) (lf 10268844169)) (node (lf 15369281669) (lf 6641602569237720039448) (lf 15369281669) (lf 15369281669)) (node (lf 55531042086981) (lf 8043744292016778559552) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 828744804740546580) (lf 1892455) (lf 1892455))) (node (node (lf 14027202705) (lf 864785690750451723) (lf 14027202705) (lf 14027202705)) (node (lf 846773498580123788) (lf 7379508371979579588652) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 13893198019) (lf 9150621005030519259220) (lf 13893198019) (lf 13893198019)) (node (lf 2023669) (lf 855775199000576026) (lf 2023669) (lf 2023669))) (node (node (lf 1253401) (lf 1008906378532012039) (lf 1253401) (lf 1253401)) (node (lf 9002857884217955877012) (lf 7822284277342989189172) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 16443031590) (lf 1744981) (lf 1744981)) (node (lf 3252619) (lf 999900283486847014) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597575) (lf 3350935) (lf 108864805060676) (lf 1597575)) (node (lf 10625612834976808763408) (lf 136348502523980) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 864796144299262110) (lf 8486367067296275890234) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332689952801) (lf 8191264170624869285896) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 11611021453) (lf 3408249) (lf 11611021453) (lf 11611021453)) (node (lf 15503581351) (lf 819738700165857304) (lf 15503581351) (lf 15503581351)) (node (lf 1026937276495052932) (lf 1008916274136842312) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 135805189808295) (lf 7453376399873705295892) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14161240211) (lf 1026915282369413164) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 9150422824656682041388) (lf 16040452263) (lf 16040452263)) (node (lf 7449747535) (lf 8486529217773582450784) (lf 7449747535) (lf 7449747535)) (node (lf 991351) (lf 122056126218266) (lf 991351) (lf 991351))) (node (node (lf 6789122479188201341064) (lf 102263910137914) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135802505322663) (lf 981883680853688372) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232641372183) (lf 16443228264) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326217) (lf 909828291207708714) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483200005) (lf 3457353) (lf 8781587038866296668234) (lf 2483200005)) (node (lf 3422855203) (lf 981902372551442443) (lf 3422855203) (lf 3422855203)) (node (lf 106115557171377) (lf 8412670162993851039802) (lf 106115557171377) (lf 106115557171377)) (node (lf 1153045214430625952) (lf 7453205258689818394636) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 1695889) (lf 117656804573195) (lf 1695889) (lf 1695889)) (node (lf 101166211170440) (lf 9150449835259330035736) (lf 101166211170440) (lf 101166211170440)) (node (lf 127008023060679) (lf 8412724213885960978504) (lf 127008023060679) (lf 127008023060679)) (node (lf 15235375275) (lf 90170020102166) (lf 15235375275) (lf 15235375275))) (node (node (lf 10268876933) (lf 954862086109429812) (lf 10268876933) (lf 10268876933)) (node (lf 12953460909) (lf 1008900880974053420) (lf 12953460909) (lf 12953460909)) (node (lf 1712209) (lf 1103512759717183496) (lf 1712209) (lf 1712209)) (node (lf 1117028512710705334) (lf 7453376406470775062560) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 102815008776339) (lf 900825487650652224) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622839) (lf 8412724202890844700724) (lf 16711622839) (lf 16711622839)) (node (lf 52232909840411) (lf 81372987424776) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 108863462883376) (lf 3227927) (lf 3227927)))) (node (node (node (lf 73735) (lf 3440987) (lf 73735) (lf 73735)) (node (lf 29140078338053) (lf 1026943867054456843) (lf 29140078338053) (lf 29140078338053)) (node (lf 13624713411) (lf 8412616123096857378880) (lf 13624713411) (lf 13624713411)) (node (lf 7047258211) (lf 909828289194442764) (lf 7047258211) (lf 7047258211))) (node (node (lf 2214731785) (lf 981868287690473479) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131661) (lf 8412670144302153367576) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259970569) (lf 1026943867054456908) (lf 57729259970569) (lf 57729259970569)) (node (lf 17248936145) (lf 104463671820310) (lf 17248936145) (lf 17248936145))) (node (node (lf 84023517438318590189256710) (lf 1116991671687872523) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550856883) (lf 9150566939844758159404) (lf 12550856883) (lf 12550856883)) (node (lf 6107603027) (lf 1103472079396962336) (lf 6107603027) (lf 6107603027)) (node (lf 140753864720572) (lf 855780697229885476) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 12684796045) (lf 954873081225707592) (lf 12684796045) (lf 12684796045)) (node (lf 172627285327898) (lf 900819986133090358) (lf 172627285327898) (lf 172627285327898)) (node (lf 15101305051) (lf 90169080578056) (lf 15101305051) (lf 15101305051)) (node (lf 3309861) (lf 13289062470) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548875) (lf 3506485) (lf 999907981678854214) (lf 548875)) (node (lf 12819095707) (lf 119852807847947) (lf 12819095707) (lf 12819095707)) (node (lf 1548469) (lf 8265123229802647207990) (lf 1548469) (lf 1548469)) (node (lf 123710025195727) (lf 104462732296200) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1138699) (lf 3285391) (lf 1138699) (lf 1138699)) (node (lf 125906229436549) (lf 7822194189957278826520) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681115943859833552900) (lf 8412697187890150195264) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 61029942616135) (lf 7453205263087864905748) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1812111379) (lf 94563100622859) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 8264952087519248678956) (lf 3288719399) (lf 3288719399)) (node (lf 44535388921925) (lf 8412724221582542372950) (lf 44535388921925) (lf 44535388921925)) (node (lf 2023651) (lf 909828290133966874) (lf 2023651) (lf 2023651))) (node (node (lf 18143619751945) (lf 1026920777309929483) (lf 18143619751945) (lf 18143619751945)) (node (lf 65424633159703) (lf 8412580087702768582708) (lf 65424633159703) (lf 65424633159703)) (node (lf 1531270608053633044) (lf 16443064362) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326211) (lf 909831589474156582) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3506497) (lf 936856481612562500) (lf 1335443)) (node (lf 15100813471) (lf 963886874261880843) (lf 15100813471) (lf 15100813471)) (node (lf 21475369008) (lf 8043681238323460374586) (lf 21475369008) (lf 21475369008)) (node (lf 193520556703776) (lf 122054918258696) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 139271) (lf 3506553) (lf 139271) (lf 139271)) (node (lf 12416508069) (lf 837753098675372056) (lf 12416508069) (lf 12416508069)) (node (lf 56630151028807) (lf 7896161336625625464904) (lf 56630151028807) (lf 56630151028807)) (node (lf 1108012517094375590) (lf 8781559987581718446100) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 46732801122323) (lf 1116987273641295883) (lf 46732801122323) (lf 46732801122323)) (node (lf 35737416605713) (lf 8043645201829859950636) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449731143) (lf 1103464381204840456) (lf 7449731143) (lf 7449731143)) (node (lf 974951) (lf 91270202834976) (lf 974951) (lf 974951))) (node (node (lf 828750302635278472) (lf 963872584167505978) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076653869361651925142) (lf 8265096207105371308084) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12618104422856248573974) (lf 134703328591940) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3162383) (lf 909831589742592042) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9463472261) (lf 3211601) (lf 15972810856) (lf 9463472261)) (node (lf 11208532131) (lf 1035945571099918422) (lf 11208532131) (lf 11208532131)) (node (lf 141300197695649) (lf 8412697184591615311930) (lf 141300197695649) (lf 141300197695649)) (node (lf 6913024067) (lf 90169349013516) (lf 6913024067) (lf 6913024067))) (node (node (lf 1302663) (lf 819738698689216519) (lf 1302663) (lf 1302663)) (node (lf 10994466657705893576714) (lf 8265042148516679974936) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8486466154191170060422) (lf 963886874261880908) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15168258218) (lf 7453250300183650320406) (lf 15168258218) (lf 15168258218))) (node (node (lf 117110136316053) (lf 963869282075574283) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450129) (lf 7896161321232462676012) (lf 1450129) (lf 1450129)) (node (lf 12396644407632502292552) (lf 1103472078725873686) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 25233924214) (lf 111061412429856) (lf 25233924214) (lf 25233924214))) (node (node (lf 10805797013) (lf 963875882433953856) (lf 10805797013) (lf 10805797013)) (node (lf 12416622745) (lf 9150611980239078457396) (lf 12416622745) (lf 12416622745)) (node (lf 1558297154224209946) (lf 7305586267904576503816) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3408153) (lf 108864403341382) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122439) (lf 3277151) (lf 1122439) (lf 1122439)) (node (lf 10773348927598900822020) (lf 1117015861950873696) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14161600707) (lf 963875879145537600) (lf 14161600707) (lf 14161600707)) (node (lf 6778806309) (lf 909831587729326092) (lf 6778806309) (lf 6778806309))) (node (node (lf 5436088337) (lf 1008889888475185176) (lf 5436088337) (lf 5436088337)) (node (lf 3020251149) (lf 8412679151501408124952) (lf 3020251149) (lf 3020251149)) (node (lf 12101532530700077023240) (lf 1117018059967332428) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 17181819088) (lf 108861718052886) (lf 17181819088) (lf 17181819088))) (node (node (lf 118207768879251) (lf 864791193341919286) (lf 118207768879251) (lf 118207768879251)) (node (lf 12550824083) (lf 9150611975841031946284) (lf 12550824083) (lf 12550824083)) (node (lf 5839151123) (lf 1103503965234642976) (lf 5839151123) (lf 5839151123)) (node (lf 25636487262) (lf 909828290805055524) (lf 25636487262) (lf 25636487262))) (node (node (lf 990895282853200020) (lf 981894678989979720) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 105015911276715) (lf 8412616117599299239990) (lf 105015911276715) (lf 105015911276715)) (node (lf 1843421) (lf 7453250292487068925960) (lf 1843421) (lf 1843421)) (node (lf 3260711) (lf 13557497930) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 999910180702109770) (lf 1106053)) (node (lf 14966841503) (lf 125351037075463) (lf 14966841503) (lf 14966841503)) (node (lf 106115691405471) (lf 9150593966940080570422) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610245099727) (lf 107761266884616) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 614411) (lf 3359091) (lf 614411) (lf 614411)) (node (lf 56628540203047) (lf 8486276976612030644248) (lf 56628540203047) (lf 56628540203047)) (node (lf 125908377215173) (lf 8486511185782886891584) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029808365639) (lf 828755799856988180) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 10134659219) (lf 963864884028997639) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 8043600165833586163756) (lf 7449468967) (lf 7449468967)) (node (lf 42336231399437) (lf 9150611998930776129622) (lf 42336231399437) (lf 42336231399437)) (node (lf 1859763) (lf 107762474844186) (lf 1859763) (lf 1859763))) (node (node (lf 84122774184073) (lf 1116992772206690358) (lf 84122774184073) (lf 84122774184073)) (node (lf 11437512780695877238806) (lf 7896107282434980642868) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1098999269653364932) (lf 134703329247300) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3514795) (lf 107763280150566) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 3195205) (lf 7674755370644922777670) (lf 1089541)) (node (lf 12953329809) (lf 1008922871206674443) (lf 12953329809) (lf 12953329809)) (node (lf 106115691421881) (lf 954865381221695546) (lf 106115691421881) (lf 106115691421881)) (node (lf 141302345490593) (lf 7453160222693544607756) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 253963) (lf 3416479) (lf 253963) (lf 253963)) (node (lf 12416508041) (lf 8412553050711841521688) (lf 12416508041) (lf 12416508041)) (node (lf 56630687883331) (lf 8486457146985404858440) (lf 56630687883331) (lf 56630687883331)) (node (lf 57731273498697) (lf 7305604289999667413014) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10182836929063844724740) (lf 819754097556504628) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1369129474381414416) (lf 7822320301741961707564) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14966989007) (lf 1103473177297993736) (lf 14966989007) (lf 14966989007)) (node (lf 7986798647) (lf 891813892027105312) (lf 7986798647) (lf 7986798647))) (node (node (lf 10404224882845061103626) (lf 1008908580172857402) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115288719541) (lf 8043744285419708792884) (lf 106115288719541) (lf 106115288719541)) (node (lf 1108007568553951430) (lf 16443490398) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293455) (lf 909820590197129258) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 10000375941) (lf 10000375941)) (node (lf 11476983971) (lf 1008926172358901850) (lf 11476983971) (lf 11476983971)) (node (lf 9445602263833815416992) (lf 8486529196882861523002) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15369789635) (lf 855777397084340236) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695903) (lf 837753102903230488) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 963853888912982040) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535120453701) (lf 1117009263874179148) (lf 44535120453701) (lf 44535120453701)) (node (lf 630829) (lf 909828289865531414) (lf 630829) (lf 630829))) (node (node (lf 7822230218758660702340) (lf 1008905279020367879) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3959857203) (lf 9150539918246993887276) (lf 3959857203) (lf 3959857203)) (node (lf 123709085573321) (lf 16442900502) (lf 123709085573321) (lf 123709085573321)) (node (lf 1153058410315284664) (lf 122056528871456) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12684845205) (lf 1008911876090232843) (lf 12684845205) (lf 12684845205)) (node (lf 16711688377) (lf 8412553067204515938358) (lf 16711688377) (lf 16711688377)) (node (lf 122610245066955) (lf 675614717875765256) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 12752191592) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1122313) (lf 3408225) (lf 1122313) (lf 1122313)) (node (lf 99517413499043) (lf 1035953267681312868) (lf 99517413499043) (lf 99517413499043)) (node (lf 8338874188302428700867) (lf 1035933474257207360) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 107761535320076) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 10805715085) (lf 1026904284635267083) (lf 10805715085) (lf 10805715085)) (node (lf 3020201997) (lf 8412724187497681911832) (lf 3020201997) (lf 3020201997)) (node (lf 114912455598217) (lf 8412679184486756958292) (lf 114912455598217) (lf 114912455598217)) (node (lf 17181573296) (lf 8781559988681230073878) (lf 17181573296) (lf 17181573296))) (node (node (lf 100615985488019) (lf 100064886882358) (lf 100615985488019) (lf 100615985488019)) (node (lf 169328347856932) (lf 8264961099116549947444) (lf 169328347856932) (lf 169328347856932)) (node (lf 14295916739) (lf 1103490771363348516) (lf 14295916739) (lf 14295916739)) (node (lf 2105569) (lf 108862657576996) (lf 2105569) (lf 2105569))) (node (node (lf 1302559) (lf 1026930672914726923) (lf 1302559) (lf 1302559)) (node (lf 855787295844221082) (lf 1008906378532192310) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690034767) (lf 882806691161735176) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195179) (lf 13960151120) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 14899724382) (lf 1597573)) (node (lf 53330676293663) (lf 126452897726540) (lf 53330676293663) (lf 53330676293663)) (node (lf 105015911309471) (lf 864793388137316410) (lf 105015911309471) (lf 105015911309471)) (node (lf 1008928926708908190) (lf 108860778528776) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 1663115) (lf 3506547) (lf 1663115) (lf 1663115)) (node (lf 11745419427) (lf 8264952076524132401176) (lf 11745419427) (lf 11745419427)) (node (lf 1026937276696404162) (lf 9150620994035402981440) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 108203214782563847118798918) (lf 891817189756682260) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403111059) (lf 1008900880973791243) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 7379535393577343860780) (lf 11745452199) (lf 11745452199)) (node (lf 1695823) (lf 9150593986731289870426) (lf 1695823) (lf 1695823)) (node (lf 2007269) (lf 111061009776666) (lf 2007269) (lf 2007269))) (node (node (lf 88520954912905) (lf 864793392365174842) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015777091735) (lf 8486403092794760036404) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098999269653250196) (lf 16443179112) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3211529) (lf 11140923430) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630585349) (lf 3227975) (lf 122059079008326) (lf 4630585349)) (node (lf 123708011454617) (lf 1117009264881107028) (lf 123708011454617) (lf 123708011454617)) (node (lf 141300197744825) (lf 1026922976333365306) (lf 141300197744825) (lf 141300197744825)) (node (lf 1013431976714698912) (lf 855768600991186956) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1187979) (lf 3441023) (lf 1187979) (lf 1187979)) (node (lf 12416589961) (lf 864774696439644184) (lf 12416589961) (lf 12416589961)) (node (lf 98531217821735768159698950) (lf 8412679177889687191624) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1621361843598295112) (lf 855771900197208086) (lf 1621361843598295112) (lf 1621361843598295112))) (node (node (lf 117108257235091) (lf 864790093830291508) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460911) (lf 8486403088396713525292) (lf 12953460911) (lf 12953460911)) (node (lf 16040714443) (lf 1103496267042521096) (lf 16040714443) (lf 16040714443)) (node (lf 16712130743) (lf 909831589071503392) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698143899) (lf 1026922978950807610) (lf 14698143899) (lf 14698143899)) (node (lf 12953526455) (lf 9150548929844295155764) (lf 12953526455) (lf 12953526455)) (node (lf 1108007568553853078) (lf 7453115184498247565320) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3195157) (lf 12349472816) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 8338730055520019054755) (lf 1117012562409111563) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033746499) (lf 7822320312737077985344) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 855780695619272716) (lf 15504007331) (lf 15504007331))) (node (node (lf 1140957193) (lf 954846692946640920) (lf 1140957193) (lf 1140957193)) (node (lf 12550758563) (lf 1035911484024651800) (lf 12550758563) (lf 12550758563)) (node (lf 44535120453641) (lf 1117010363385823308) (lf 44535120453641) (lf 44535120453641)) (node (lf 1648378493358686254) (lf 891817189890899990) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 47832447000599) (lf 1026919680147488820) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282405043) (lf 8486466138791496826924) (lf 12282405043) (lf 12282405043)) (node (lf 15101206673) (lf 1103475377529241626) (lf 15101206673) (lf 15101206673)) (node (lf 2105533) (lf 828755800930730020) (lf 2105533) (lf 2105533))) (node (node (lf 12684894357) (lf 1116998269764829248) (lf 12684894357) (lf 12684894357)) (node (lf 1531963) (lf 8043645207327418089526) (lf 1531963) (lf 1531963)) (node (lf 999920078253867210) (lf 84671522357256) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244321) (lf 13154844740) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9740205138888510980100) (lf 3391845) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611185285) (lf 1117018059967332363) (lf 11611185285) (lf 11611185285)) (node (lf 55531042021443) (lf 8265096213702441074752) (lf 55531042021443) (lf 55531042021443)) (node (lf 134155788370116) (lf 111060070252556) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 11879456905) (lf 1116976279800709144) (lf 11879456905) (lf 11879456905)) (node (lf 103915460059301) (lf 9150611964845915668504) (lf 103915460059301) (lf 103915460059301)) (node (lf 114362699792520) (lf 8486511196778003169364) (lf 114362699792520) (lf 114362699792520)) (node (lf 811091) (lf 10067181590) (lf 811091) (lf 811091))) (node (node (lf 7895918115861830975622) (lf 963870385144250422) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916265447573) (lf 8043618184630142189620) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 1103512761596231716) (lf 14430134419) (lf 14430134419)) (node (lf 3187075) (lf 855777398829170726) (lf 3187075) (lf 3187075))) (node (node (lf 2080595991) (lf 1117002667811340360) (lf 2080595991) (lf 2080595991)) (node (lf 12953559227) (lf 8043735279319965663286) (lf 12953559227) (lf 12953559227)) (node (lf 6510338127) (lf 12349145096) (lf 6510338127) (lf 6510338127)) (node (lf 3178801) (lf 122058139566174) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 107764891058244) (lf 286725)) (node (lf 12819112095) (lf 117653516156939) (lf 12819112095) (lf 12819112095)) (node (lf 12953559213) (lf 8265105215404137693238) (lf 12953559213) (lf 12953559213)) (node (lf 6376054815) (lf 909831587460890632) (lf 6376054815) (lf 6376054815))) (node (node (lf 13490069641) (lf 3309929) (lf 13490069641) (lf 13490069641)) (node (lf 99517413499013) (lf 7084324427007554584600) (lf 99517413499013) (lf 99517413499013)) (node (lf 55531042021381) (lf 8412679173491640680512) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029942616163) (lf 82473304375316) (lf 61029942616163) (lf 61029942616163))) (node (node (lf 7674638256168252833928) (lf 900814492534374444) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 846771849111306380) (lf 810742496027377708) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14698537163) (lf 8265123247394833252438) (lf 14698537163) (lf 14698537163)) (node (lf 2007267) (lf 7453250302382673575962) (lf 2007267) (lf 2007267))) (node (node (lf 18143619768341) (lf 1008906381149601846) (lf 18143619768341) (lf 18143619768341)) (node (lf 9002857885867424645268) (lf 7896071253637961613364) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 1103503965637296166) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260675) (lf 101166210678822) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204363) (lf 3375425) (lf 8191246189211708604484) (lf 1204363)) (node (lf 10625756950164884619280) (lf 136347495530507) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 864796144030826654) (lf 900822185156345914) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 193520556818512) (lf 8781559980984648679432) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 11610988677) (lf 3424633) (lf 11610988677) (lf 11610988677)) (node (lf 15503646887) (lf 8043600154838469885976) (lf 15503646887) (lf 15503646887)) (node (lf 1026937276696404100) (lf 1026930672914759752) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1108016365720846534) (lf 108861583835156) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 7748434236364146507923) (lf 1035922481355735084) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 864785691555921964) (lf 16040583343) (lf 16040583343)) (node (lf 5302214727) (lf 9150612004428334268512) (lf 5302214727) (lf 5302214727)) (node (lf 8121147495) (lf 10335617050) (lf 8121147495) (lf 8121147495))) (node (node (lf 720660063086346376) (lf 954865381221548043) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 135801968320663) (lf 1008905279020564532) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104422856248672326) (lf 1103490773510832196) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3195149) (lf 936849888971980842) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630683653) (lf 3195211) (lf 13556842570) (lf 4630683653)) (node (lf 6644080675) (lf 1008923973335646294) (lf 6644080675) (lf 6644080675)) (node (lf 106115557171361) (lf 8265105217603160948794) (lf 106115557171361) (lf 106115557171361)) (node (lf 1859683) (lf 828752500785184780) (lf 1859683) (lf 1859683))) (node (node (lf 1302667) (lf 774702701744422923) (lf 1302667) (lf 1302667)) (node (lf 101166882275464) (lf 900803493458673688) (lf 101166882275464) (lf 101166882275464)) (node (lf 127008023044291) (lf 8486511190180933402696) (lf 127008023044291) (lf 127008023044291)) (node (lf 15973761226) (lf 828753600967917590) (lf 15973761226) (lf 15973761226))) (node (node (lf 12147957909) (lf 954862082686615563) (lf 12147957909) (lf 12147957909)) (node (lf 11879686289) (lf 1026915279751970860) (lf 11879686289) (lf 11879686289)) (node (lf 53331750412365) (lf 1103466580496564236) (lf 53331750412365) (lf 53331750412365)) (node (lf 2039929) (lf 108862389141536) (lf 2039929) (lf 2039929))) (node (node (lf 120409073901723) (lf 105558217064459) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614297241) (lf 8486511179185817124916) (lf 136901614297241) (lf 136901614297241)) (node (lf 50033349713947) (lf 828744803935240200) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277079) (lf 111062486171696) (lf 3277079) (lf 3277079)))) (node (node (node (lf 188423) (lf 3490139) (lf 188423) (lf 188423)) (node (lf 55528894341157) (lf 1035951066443415559) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161584323) (lf 8486403099391829803072) (lf 14161584323) (lf 14161584323)) (node (lf 57731139264581) (lf 936849886958714892) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 3288473609) (lf 981868290710913048) (lf 3288473609) (lf 3288473609)) (node (lf 3288703019) (lf 8486457120597125791768) (lf 3288703019) (lf 3288703019)) (node (lf 57729796874249) (lf 1035951066443415628) (lf 57729796874249) (lf 57729796874249)) (node (lf 17248936113) (lf 7674728322658879438870) (lf 17248936113) (lf 17248936113))) (node (node (lf 84023517546408279848181766) (lf 1116991672963498036) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12282388643) (lf 8412724198492798189612) (lf 12282388643) (lf 12282388643)) (node (lf 5704933443) (lf 1103473178908606496) (lf 5704933443) (lf 5704933443)) (node (lf 210014640652382) (lf 96768029491236) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14832279693) (lf 954873081494143048) (lf 14832279693) (lf 14832279693)) (node (lf 1414162721943142426) (lf 7896107283534492270646) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853205) (lf 855775197792616456) (lf 14832853205) (lf 14832853205)) (node (lf 3162407) (lf 108864000032838) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286739) (lf 3522869) (lf 108864402686022) (lf 286739)) (node (lf 14966579355) (lf 123151745384455) (lf 14966579355) (lf 14966579355)) (node (lf 1548461) (lf 8412697182392592056374) (lf 1548461) (lf 1548461)) (node (lf 123710025195679) (lf 7305793433487435923464) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 106507) (lf 3309935) (lf 106507) (lf 106507)) (node (lf 8412526040113556504708) (lf 7895981166252251250712) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 117111478853827) (lf 8486484164185122619456) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616103) (lf 87970862596116) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5570207763) (lf 94567328743468) (lf 5570207763) (lf 5570207763)) (node (lf 7449485359) (lf 8412526040109193527340) (lf 7449485359) (lf 7449485359)) (node (lf 5436448843) (lf 8486511197877514797142) (lf 5436448843) (lf 5436448843)) (node (lf 2023635) (lf 936849887898239002) (lf 2023635) (lf 2023635))) (node (node (lf 10330320810210796666888) (lf 1026920779927552054) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1396146124410372118) (lf 8486367063997741006900) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 186922681532436) (lf 16443113520) (lf 186922681532436) (lf 186922681532436)) (node (lf 3350935) (lf 12752044070) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3522881) (lf 122058944790596) (lf 1597587)) (node (lf 10805780625) (lf 981901273039798283) (lf 10805780625) (lf 10805780625)) (node (lf 21475368992) (lf 8265042167208377647162) (lf 21475368992) (lf 21475368992)) (node (lf 123710025212113) (lf 9127657480) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 253969) (lf 3539321) (lf 253969) (lf 253969)) (node (lf 11208532105) (lf 7822257240352062128152) (lf 11208532105) (lf 11208532105)) (node (lf 56630687899719) (lf 8043735289215570313288) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720617126) (lf 114359142055956) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 29138736029701) (lf 1116987274916986924) (lf 29138736029701) (lf 29138736029701)) (node (lf 11215908654132681342992) (lf 8265006130714777223212) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449862223) (lf 1103466580228128776) (lf 7449862223) (lf 7449862223)) (node (lf 974935) (lf 828755800662294560) (lf 974935) (lf 974935))) (node (node (lf 828750302635262088) (lf 981886979388424203) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9076626847213796245654) (lf 8412670159695316156468) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122609976631495) (lf 16443293766) (lf 122609976631495) (lf 122609976631495)) (node (lf 3211535) (lf 7453376411968333201450) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10000343173) (lf 3342673) (lf 10000343173) (lf 10000343173)) (node (lf 11476967587) (lf 1117010364392734806) (lf 11476967587) (lf 11476967587)) (node (lf 9445602264933595545776) (lf 8412724206189379584058) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913024035) (lf 855775198061051916) (lf 6913024035) (lf 6913024035))) (node (node (lf 1433735) (lf 819738704125280280) (lf 1433735) (lf 1433735)) (node (lf 10994520702000933650442) (lf 8412616101106624823320) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8486466157489772093574) (lf 1008922871206674508) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 130857051963562) (lf 104465953898518) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 12147925125) (lf 963869285632622644) (lf 12147925125) (lf 12147925125)) (node (lf 12953460881) (lf 8265096202707324796972) (lf 12953460881) (lf 12953460881)) (node (lf 12396576851988690042896) (lf 1103473178237517846) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 25233924200) (lf 8191264183819008819232) (lf 25233924200) (lf 25233924200))) (node (node (lf 10805797005) (lf 963875882702389312) (lf 10805797005) (lf 10805797005)) (node (lf 16711622837) (lf 9150620987438333214772) (lf 16711622837) (lf 16711622837)) (node (lf 1558295504352788506) (lf 7453160220494521352200) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3424537) (lf 111063426596938) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1237127) (lf 3318163) (lf 1237127) (lf 1237127)) (node (lf 11611185315) (lf 1117015860944044043) (lf 11611185315) (lf 11611185315)) (node (lf 15235342531) (lf 981890277923455040) (lf 15235342531) (lf 15235342531)) (node (lf 55531981545509) (lf 12751831052) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 5436219409) (lf 1008889885857349643) (lf 5436219409) (lf 5436219409)) (node (lf 26941055082509) (lf 8265123213309972791320) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912455614661) (lf 1117019159478976588) (lf 114912455614661) (lf 114912455614661)) (node (lf 17181819056) (lf 8191246163922941165590) (lf 17181819056) (lf 17181819056))) (node (node (lf 100615985504407) (lf 900819990092513334) (lf 100615985504407) (lf 100615985504407)) (node (lf 6863008549520194945170) (lf 9150620983040286703660) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6107586627) (lf 134700912672800) (lf 6107586627) (lf 6107586627)) (node (lf 2105593) (lf 936849888569327652) (lf 2105593) (lf 2105593))) (node (node (lf 990895282853200012) (lf 1008916276754251848) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 105015911211163) (lf 954863182198439990) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810645) (lf 93467615510536) (lf 1810645) (lf 1810645)) (node (lf 3309863) (lf 999910180299456586) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3473719) (lf 111063425941578) (lf 1138821)) (node (lf 8191210140627843104918) (lf 125353386082380) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691372719) (lf 8486529194683838267446) (lf 106115691372719) (lf 106115691372719)) (node (lf 122610245099679) (lf 882780300735184904) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 1155211) (lf 3391859) (lf 1155211) (lf 1155211)) (node (lf 10846928735012479320070) (lf 9150359763266782461976) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 117111478853765) (lf 9150593972437638709312) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029808365607) (lf 7453250299084138692628) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 10403094675) (lf 963864887317676076) (lf 10403094675) (lf 10403094675)) (node (lf 11879702699) (lf 8412535047308448284716) (lf 11879702699) (lf 11879702699)) (node (lf 5167996941) (lf 9150621006130030886998) (lf 5167996941) (lf 5167996941)) (node (lf 1728691) (lf 7453376403172240179226) (lf 1728691) (lf 1728691))) (node (node (lf 101715094462613) (lf 1116992771199516683) (lf 101715094462613) (lf 101715094462613)) (node (lf 1396180759362191382) (lf 8043681235024925491252) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 1098999269653364884) (lf 134703731900490) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3547567) (lf 8191237165519779430438) (lf 3547567) (lf 3547567)))) (node (node (node (lf 872488965) (lf 3227973) (lf 111063962566726) (lf 872488965)) (node (lf 15100813457) (lf 1026937269984591879) (lf 15100813457) (lf 15100813457)) (node (lf 106115691421873) (lf 963872580610654266) (lf 106115691421873) (lf 106115691421873)) (node (lf 123709890896033) (lf 6125012663782550487052) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 647179) (lf 3359103) (lf 647179) (lf 647179)) (node (lf 12416589989) (lf 8486340027006813945880) (lf 12416589989) (lf 12416589989)) (node (lf 56630687948871) (lf 9150539933640156676168) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500755017) (lf 7453178242589612261398) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10182981044251920580612) (lf 837768490630152203) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11879702701) (lf 7896107278036934131756) (lf 11879702701) (lf 11879702701)) (node (lf 16040730831) (lf 134702523547656) (lf 16040730831) (lf 16040730831)) (node (lf 7986667575) (lf 909828290536620064) (lf 7986667575) (lf 7986667575))) (node (node (lf 10404368998033136959498) (lf 1008908577555300363) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12416639157) (lf 8265105214304626065460) (lf 12416639157) (lf 12416639157)) (node (lf 999917328870719638) (lf 2007144) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3326223) (lf 11409358890) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074117765) (lf 3490133) (lf 11074117765) (lf 11074117765)) (node (lf 12013854883) (lf 1008926169741606923) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 9150611983537613340730) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 7453250294686092181516) (lf 15369789603) (lf 15369789603))) (node (node (lf 1695919) (lf 864774700667502616) (lf 1695919) (lf 1695919)) (node (lf 11611234467) (lf 981868287690899480) (lf 11611234467) (lf 11611234467)) (node (lf 57729259987013) (lf 1008923970718318668) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 12349259798) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 1008905281637974068) (lf 1237015) (lf 1237015)) (node (lf 3557187619) (lf 8043744281021662281772) (lf 3557187619) (lf 3557187619)) (node (lf 14027448521) (lf 1103503964563554326) (lf 14027448521) (lf 14027448521)) (node (lf 140754200461496) (lf 10738270240) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 12684845197) (lf 1026926274868150279) (lf 12684845197) (lf 12684845197)) (node (lf 136902151184537) (lf 864791189114060854) (lf 136902151184537) (lf 136902151184537)) (node (lf 122610245066907) (lf 828747002958528520) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 891820490707484740) (lf 3277083) (lf 3277083)))) (node (node (node (lf 40133852209157) (lf 3440993) (lf 40133852209157) (lf 40133852209157)) (node (lf 125905692565667) (lf 1035953265466703883) (lf 125905692565667) (lf 125905692565667)) (node (lf 1613893) (lf 1116998268757835840) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 7453376395475658784780) (lf 6778560549) (lf 6778560549))) (node (node (lf 11879456909) (lf 1035911486239457304) (lf 11879456909) (lf 11879456909)) (node (lf 97318390292645) (lf 8486511163792654336024) (lf 97318390292645) (lf 97318390292645)) (node (lf 114362699792580) (lf 8265123246295321624660) (lf 114362699792580) (lf 114362699792580)) (node (lf 974947) (lf 114359276273686) (lf 974947) (lf 974947))) (node (node (lf 118209782145171) (lf 954863185621057590) (lf 118209782145171) (lf 118209782145171)) (node (lf 169328347856916) (lf 8412535051706494795828) (lf 169328347856916) (lf 169328347856916)) (node (lf 14295916691) (lf 16443015204) (lf 14295916691) (lf 14295916691)) (node (lf 2105537) (lf 111061680865316) (lf 2105537) (lf 2105537))) (node (node (lf 2214846491) (lf 1026930675532202056) (lf 2214846491) (lf 2214846491)) (node (lf 855787295844155546) (lf 1026920777310109750) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510338139) (lf 891813890416492552) (lf 6510338139) (lf 6510338139)) (node (lf 3244331) (lf 114361558171728) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 1556584) (lf 1138823)) (node (lf 35736342700049) (lf 126450682920971) (lf 35736342700049) (lf 35736342700049)) (node (lf 7084410014100092207262) (lf 8043645209526441345082) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1008928926440472734) (lf 891787499989942280) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 9887652990688889487364) (lf 3539315) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12282290339) (lf 8412526029114077249560) (lf 12282290339) (lf 12282290339)) (node (lf 954873085387358340) (lf 954873077803089992) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108203214755541699262988326) (lf 909831588266197012) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 12013723795) (lf 1026915279751708679) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 837764093791649836) (lf 12819226795) (lf 12819226795)) (node (lf 5436465227) (lf 8486529214475047567450) (lf 5436465227) (lf 5436465227)) (node (lf 2007253) (lf 8191264180520473935898) (lf 2007253) (lf 2007253))) (node (node (lf 101715631349909) (lf 900822189115768890) (lf 101715631349909) (lf 101715631349909)) (node (lf 135802505339063) (lf 9150485879449511854132) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761367) (lf 134703463514182) (lf 1761367) (lf 1761367)) (node (lf 3227913) (lf 855780697632538666) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 13288407110) (lf 1409392645)) (node (lf 8265006124671624741008) (lf 1117009263874179083) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 106115691323553) (lf 1035930175722324026) (lf 106115691323553) (lf 106115691323553)) (node (lf 1153045214564941984) (lf 7453178237092054122508) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 1187975) (lf 3506559) (lf 1187975) (lf 1187975)) (node (lf 828759099600830600) (lf 8043645190834743672856) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 118210990497987) (lf 8486466154184659615816) (lf 118210990497987) (lf 118210990497987)) (node (lf 16040878283) (lf 7453205264187376533526) (lf 16040878283) (lf 16040878283))) (node (node (lf 12147925139) (lf 900818890580885556) (lf 12147925139) (lf 12147925139)) (node (lf 12953460909) (lf 954857684640301100) (lf 12953460909) (lf 12953460909)) (node (lf 14966972615) (lf 16442785800) (lf 14966972615) (lf 14966972615)) (node (lf 16577781975) (lf 12751994912) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627475) (lf 1116994971229945914) (lf 12550627475) (lf 12550627475)) (node (lf 106115288719513) (lf 8265123228703135580212) (lf 106115288719513) (lf 106115288719513)) (node (lf 9076798001593970114710) (lf 76974940848136) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227925) (lf 12752126000) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221798021) (lf 3490135) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 1117012563684425818) (lf 1351717) (lf 1351717)) (node (lf 5570617411) (lf 7896107289032050409536) (lf 5570617411) (lf 5570617411)) (node (lf 1859779) (lf 96766418878476) (lf 1859779) (lf 1859779))) (node (node (lf 2214731789) (lf 954846689523597323) (lf 2214731789) (lf 2214731789)) (node (lf 6862972516324592599178) (lf 1116976278525280280) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 57729259986953) (lf 1008926169741606988) (lf 57729259986953) (lf 57729259986953)) (node (lf 1958119) (lf 909831588400414742) (lf 1958119) (lf 1958119))) (node (node (lf 47832446984211) (lf 1026919677798285323) (lf 47832446984211) (lf 47832446984211)) (node (lf 12550840499) (lf 8265123224305089069100) (lf 12550840499) (lf 12550840499)) (node (lf 1008921229322158224) (lf 1103492969715548186) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007261) (lf 855777398694952996) (lf 2007261) (lf 2007261))) (node (node (lf 14832378005) (lf 1116998270033264704) (lf 14832378005) (lf 14832378005)) (node (lf 32439015923739) (lf 8265006136212335362102) (lf 32439015923739) (lf 32439015923739)) (node (lf 999920078253867162) (lf 828750301493461000) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3277089) (lf 107764488405060) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9740205143286557491204) (lf 3424615) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15369347237) (lf 1117018061242564708) (lf 15369347237) (lf 15369347237)) (node (lf 46734412161093) (lf 8412670166292385923136) (lf 46734412161093) (lf 46734412161093)) (node (lf 134155788370084) (lf 909804097522712588) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 14026940553) (lf 810742494416699403) (lf 14026940553) (lf 14026940553)) (node (lf 97318390243469) (lf 9150620972045170425880) (lf 97318390243469) (lf 97318390243469)) (node (lf 114362699776136) (lf 9150593983432754987092) (lf 114362699776136) (lf 114362699776136)) (node (lf 811059) (lf 7453205266386399789082) (lf 811059) (lf 811059))) (node (node (lf 7896026202252887867526) (lf 981884783385329718) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 101716973625493) (lf 8412553066105004310580) (lf 101716973625493) (lf 101716973625493)) (node (lf 14698569923) (lf 1103490771497566246) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 104465954029606) (lf 3195139) (lf 3195139))) (node (node (lf 6375596059) (lf 1117002668079775816) (lf 6375596059) (lf 6375596059)) (node (lf 12685107381) (lf 8265096208204882935862) (lf 12685107381) (lf 12685107381)) (node (lf 6510338079) (lf 999900281473581064) (lf 6510338079) (lf 6510338079)) (node (lf 3211569) (lf 130854232637544) (lf 3211569) (lf 3211569)))))))
set_option maxRecDepth 524288 in
private def p30570 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x42c0c38162a34700bc25251a1840a0362836c16b024d1ece029906c853301a414c40bb8f6602ea8cfc10d03694676082853301b1466e082853501b1465e2ac86f4a27b20ec3cd478b80ca02543c59196a23b0cec06c48478622447241ec8b3108d1ec604d831701b10d1e1a380d88f5b02ec89e8164801302ec3d687b1116222843cd883d00f6002425c51998f3e1fda8cbc51f00ca117426e84ba8f6f1edc05d519580ca062c0b2511f8f5a02ea45ad11f0531225e45a88970e05464e3ee82248fdf01943f7519188c613228c7c18b228b0394893c06501011fbe01d80788f93062c072830d000d003e3128552800f01943e4886f0fde0a5c0078007224d1f2603287a30f9245128c6c5f3044d462e3e287d4a257004c05d912b0efd1fee43787fa906f228441b5189849e0c128c3c11522c11ebe3d780baa30b0c6c3765183a2e610ca8c0d15d04491ea603280dd013e01ec3cf87a8a2ff15a42f985caa2fb0c64212517b8402440c1f191799176207645a881ca2ef22343fc51758ff621bc3d55173914e20aa889c56522251e563ca8856a13f427c31451718e4a1d2a8b7c8bb10c722d443148a79152229a3dac7b50175437e42f887b117d214e45a8852a11f061c1bb47f386aa0dda197c7f3211e0cba40dc42d21be206a87fd0ff06e945b639785fb0ed545ae1aa8374a2d3083421451678696113a8b2c35b07c5458e29b80d8a2c301bc108839d02f545661aa91588feb0b3405d912b0fe9457e45887f28fd722843f5515d8fba1e7e450879ea2a701a48a9515b80ce02ec89e8168a2b30dd485f83e2911722e440d47858fd61e1444586dca2af0dd48a0d0ff0e951e9e8a087a6a2ab1fd48a0d14106650676027819ca2a700e403c514981d6451a45bc8b30f4d1e663cc88b70ed544e618791469083024c034824922920b343f4883f91661fd23f3c06922911e3e026804f03e11e2e42080bb0f1e1eda3bec7e70fde1df43c5879b107e44e28a8c7b1017544e689c807ca29f228441e514d8fce45228a5c7ef10de20fa401c803066545261248298a28f02ec3d6877d0ffa0cca8a2c079000a058a8a1c09f065e1e9c8a0c8b30ffd44fe04e853101b144ee89d80ba8f8b22843e2513d8f8a22843d8513b8f6642240b148038f16200a89cc00909751f0645887c08f03019c3c0511b80f202ec88d879aa26f22343eb513589de1282899c3890841448e89187e6a26307f40b1512f86460eba896c8b10fcd1f4e45987d2907722c441d512b91661eba424c7d7111a21223ecc7d9044d44a611280bb22361f623c0c11101761eb43d787b10efa1e043c287d90fa61f1411381b70be605923f6c11502f51f1e3e3888d0fd9449e0b18079224b1f04891c8b10f351f6e3ed87bd91661ef2890c34b08a9447e3f780bb0f161ed20e5c099039544761248296839704740e5511b91621eb288cc0990395419629f862090331c9483244238a7e18ea210c42301a610823cbc7971031445e38f81290bde165a85fd0bf1035445638f8754a227162c888c8570e9a1e563ca88aca21f434c87dd0fb116d44361a5910b8eee1bd2884c173075d441e39386b70e91441642b83550f2a20341bb51038e4a1daa859d0b3103544061bb90ff914a201e45a8806a1fb22943a650f58e4243d23c8c8a70f2220ac216485b90b643ee3cc88a30e9943e6194842ca1ef10343b247338e6612bc2d350f586ba0e0a879c76f21e31cf485850ef82520dda876c79510f218a21e0c73d0e361dcc1e087548ea71c6c3b78752a1d71d0c874c71b0ede1d42873c70106ed4396392874ca1c7094401950e18e3e04a42cb50df8f32209a86ec6290ac621dc86dc8550b15436643c879521af20b421750cf8e3615c486750d58aca172a869c7310ed54346110842ea19f054c2cb50cd885e0e4c865c827102322e440850c98c4e214c45a8874a18f05240f650c58ad2172a861c71f0ae217bc0a485969013202421787911055430645b90bf9172201285ec5ef0ec942ee1a98376a173022427e50b782ba0e4a44cc8990e05215645488549043219c43d8820a16b2144430c8b910c142ce45c88a2a1631c6c3a850af8f2220541c950ad90a242ae45c885a869f22a4404433d869e0cf406c50a98e6e429e0ae85a8a14b10243b250a3863e0b7a850c627213f229c45488768cfb1c7433e509d8e620e4284dc5630b11426600c802f093d425e12782fd05bd425620383fd163d41de2359076a1271c841e484050701424671484db1c391d5e3b88756a11f22c43fe508d88020fe2845c4070ec9067603680fb033a022a844c88d0f8d094e1ff835f0701094612882530e3116de39f85b700e614e4265508780e614e426450858e761862841c6ed0dea0c6c840c54301b141fe38687130b7141f63b98756a0f717dc31550798e361d5a83bc09d0a72142a2dec5bd0e1e16da31cc6390c6e1d9283ac6310c5e1d92839c72105061a0a838c5b90b6e1cfc30d506b813a1194835461b8a6601cc27784630995186630d80d50c3141be036853309e6132a836c06d01fe13d4045506b8a62142a13cc28d04f200ca834c40f0ec9419e12a82de90fb22d443e50658e96418e3b490619146417e45c88b6a0bb1ca43a6505b8e561d3282cc5750aee00ca82bc35b07c1415612a831d0551414e2f990518ad21722827c4af09d1) (ReplayFast.packedGroup 6 0x44c46e748b59c460aec45a8f769fc31b343298661051d22d607588b49cf7118c8bb4d3b80f200dc7324899849244b48af8297852e0b3c1c483dd083d154634291771ced01267cd804909a3039c17391b488b306d43eb82ce8887118c26540b381ce0c2c1719198813f1c8438d83da80933e6c04f80b300910cbe17280e1236501260c2832f01de03846de8e7b0f6639cc732824906160aec2688e4b059a01243fb87e304d619d473f432f849246e48e18dbc8167027c0c28f9b06160cbc6f080f3009a022c26991c1016603bc7a587b309e63d047a88f4508b21a4c44c87e6865f027c7cd84431c4603bc07a9013012e013419782bb23760614045806d040e21042a884f30c6b3fc43498fe0865f078407a804d065d154682186930d1e40d48df9044888746dc7114331873a452a0cec8310aa1027e7cd9013013e03841988e451b7a067415d8e64833b03840778e7b04920c2c26882cd0fee1fac14b83891cca081c06d843b034608fc31a855903390cc604f8f4d01de036c7cd9013040e0cc469d8e2103c2078c3b28443238a37e422182072379471e2999176a38b08fc0f086388663036c19882e11c3301340544331a026081c7cd82490616210416687f7107e1fac3ff82970712386415d833108563fc434791611fe5386602680db03c20cbe18080a8813f3e6c124832f013e470c7224e1184221eae08a817a813f0924034830b012646e46de82e510820b3434287f70ff61f143f587ab052e0e2404f81931b9e07f408881650f6a167c25b851d1c3245dc22b84630f12010c708409f9b7a027c6e151b9a3720aec1248e6523870b948d951bf864e150406c51b98492450e26891b28c6b081c11f85ed03e2100c8dc86ca813f00fc04f432f9f36404c31a81db1bc207948df824906160b8c19782cd08561fdc3f586cd052e1c541c491428c6b3e6c31a8de1238322d48dfcf2905763cda45ac24906160b8c45a46359f36404c8db8df91b860434103843b03c2078c31a91bd833646fc6e746359a7603d4103824900d20c2c049823f0c721d9471086351c4a07fc29180bb22a244dc3f581b5052e44ce1ee9132a36f46f48db51bfa2620e248b086caa263211c3e39130a37b013407a91bb85c202a28dcc327083d46de7cd91b5849246ce18588b4a3631e7c03c51a581f202a2401c8030f454666121803b059a466403c51758082090c04f917505990cbe04982e304860cba8cec82f085d465623484670e3145ee0ff8830a24b01e48929130a2c30c9c21351558c6a1d928a5d161023e450e1fc8420a23f204440248b986160b8c12188b5a2aa0b32459c76f20f122c63f187f6915321e431348a18206157a44fc56508fe162244ec79d116e0bcc04f47a78f4e027a44dc18b22610ec61de823e87530ea438883b09133452c25d478183fe1e02197c30b065d22560479142912701a445a478b8a4e1e2a448c1fd22f51df6035877c8b6f16dc2dc400f8a46003a3d4c08f0f51223e0fc91a4911b01cc8ce488983f246523e4c1f90f912106188884080fb019403e407980ca01e203fc06500fd01ee032807a836b02440da429780d20a5a051c08f01450b3604982cc836f02440db44bb80d612ea04fc08f013d140e04a8502897301ac25c44bd80d612f214dc069053505a6033816882cb019c0b2416780ce059a0b1c06702c5028604780a0859f024c16747518e361d4243fc8a9113121ee454887e90bb22a442e48439152210a40ac8a910291f3e45487ce8f0722843c147e391421f8a3dfc8a10f7d20c6458911e8ef722c43bd482f906220ba411c8311045203e418880e81e321ec078487990f621e2433c87b10cd217e43d885e90af21ec42b446191261182025c893009522064498880908b224c422478d91721e32412c8251121221e412888890e32094438484f904a213a41cc825107121be437888e90db21bc44347e590de1f9241ac88d10d91f7e44687de8eff22cc3bf4833916620d23f0c8b30fc11c0e44f87028f732274381479391361c0a3c6c8950e051186419846081e31ee4078404b8f26012a009c78d00251e263c480128f0f1e1c00947838f06004a3bfc77f00251dee3bd80128fdb039403287eca35f01940fb80e7031a00e43f6484780d2211a898c11100ce44c28a9c1f722a546b639c90b0a19f17bc86751158e764452851c09b21451d5e38d8756a12f026c84b507d8e3641f2285c09d0a1502a604b80a88cff1c7433f43858e420e12154c07105510b7e04d82dea0cf026c83345978e3e165a265c073099505ee037817a830301bc0c0418380de060a045c06d011505fe037817e82fb01bc0be46838e3a1a0a340c71d0d01167638f859c8b331c7c2cc45958e3e16522cdc71f0b350e0e3908382870f1c841c343818e420e023aac71b0ea9133603984cc899f01cc26744c980e613228c3c197230d467e39c90e884a71c84129508788d6421a82ac07120a946461939162865f0cbc166518180de08140cd817a8fdb460403c4193840a01bc0c987eca2a702448cf514d8cbe00ca801c0e722a507ae3ba863a83d307ac3b181e88ea31cec3a844d185ca0b8c725408180d20204268879b0d0a22c48a6408180f2020401e84d32322400a2a8c84b0aa146ae0ed8e88a2ef01cc26847d7a2ee1f5a8d4c75b0ec6113a8d3c5fb16ad1f4645887d0a34b)) (q (ReplayFast.packedGroup 6 0xc641888249017207fc722803700f21e6c896915f108e0b3c1c483dd085107fe05c82ed006a07d418c8311087e12da05cc03522ea03dc04b81ff03ee02e40fa83190622212c7a7806f0a4613447e3853f1ea63d2c7a2869b09ba1df43f342ed806a07d418c8311087222643cd87ef08f500d601a82490622110c16684b105da399225bc8990f3634ea258c2490622110c16783dd063210e477a851d056e09241888443059a12dc04980690a8e1e6c3d0883111321f7c10a8f291d8612c47bc44b78622024c01d82e91c6a391408884b68a8f1fbc03c80371c95147677a843906320c441038899083e0adc3cd83890fde44c47614035a2ea0c4401a879b0492457c16783dd0f421f7c89688470712147479b8fef0449148e037821101b1147601a879b225a211c1c483110492457c16783dd08721082258c227022217e201ac7ef00f200d423d80f71eda0bfc054447b856e3dda040c0811e251186319823e836711143b240819f36010404080f71cda0c440598f71056e3f3a050c21302f5020607e8f9b062209240498069008212c40ab808123221474736803700f21e6c3ce912d22be22dc3de88470fce0b3c1c4873507be06cc0c980a10ef63a7c32681370ace11ec3c984610d26405a28ed19106220924049806903b63a7c086803900f21e6c3ce912d22be1dec3de88470fce0b3c326873507be04dc2b387030f2e0e4a040c0411f3603f425883110492024c034808108860b3c1ef8e6d006e01e43cd879d0f4244b441888b70f7a1f7c42387e707121cd428e8e9f03263cf405082270a8e404437490190d1e405a28ec7d10f09110e188809300d21fdc41f879f0fd61ebc03c91270fce147401e803709a612b43428e73088639da040c0411f3603f425880811f9d12ce37387648103020479e8157065212cc291831104921fbc3cd912d22be211c3f382cf0e6a0f7c1c985b3a19610b2259c7ed056e00ec7b84081812e01bc1888249012601a410281db1d3e043401c80790f3644b4418877b0fce147422b84b301b2402418d8081203216cc29790148f0b04343bd81b7014204dc32684b30ade11ec3d344b19dbe466c7e781110962148e15b8f7089630c44124809300d200ec3f7879b0f8244b4418877b02ca1f9c28e84570b3e12c43429177201103f67cd80411c4e03f48e542978a5e148c79186e91e3503f61888249052e030407e81011bc207dc3c28dcf1bf2461c77a8dc307ba043422c478583ee0c641888249022211641ee8425087237e214bc31104920a5c3c28e219b9e37e421c91871dea370c1ee82cf0ff244dc8a98de103360cc620183308f0b37e421c811103fa0c641888249012647346f0845907ba3fc420f82151c4a38843c04297a3920a5a2a9c6530cf90a5e2a98785052d3bd6108831908720e7420f47858aa6471403682110632025c06c851d06223bd40fb81ff1e9e134429f8f531e8a1a6c3c287e69deb01b41088319012e036428e804d0622092404980690f6a1fec779d1bb05990a5e8e282bd012e212c03683190622092404980691dea3afc14b8ef322a21ed405d87eb0ff61f7c42382cf044a0e241ee8fef88561082779c2151de53bd615e8097109601b418c831101263cdc14b82151fde1e04297852321023fca14bc311012601a406c851d052e10ac8944ef39de614bc2918ef521031ba47f5484b83ee07f475f4553a386154c8e24555884a109c20190808aa7081c21f8199047e188c03683190622025c026914b01b2022c26985551132212c2a9429786220924049806922a21ed43f587fb052d154e18c809701b214742a98feaa387470c8e6c207087e0c64188824903fa044422c83dd083e0e2489851cb9bb60af478651c9862202cc15c82bd1ed9470e15e8ed49c4f381c8e180409c43148c2978e210dd2389a8e2c2bd1cc9470e15e8fcea34301bc8d0519b83fa3b7a8c8c1f71e791bae3758764a2eb081c21f831903c21094213908186ca0fe2821c40f060d105620a80d89f8f0c6410a919a9f73085426848b184860b34458826a9d9b196436640498dc20362020c04100923ee244ec21100de4642024c04100923e923d3c4610f2513461939080865f194c366404980823c347cd9043009101060208fc681670ba48ba40418166404c7cd832f0082134472b87a7031a062c74b91871d991e9e01b80eb113a01e22a8c35507c112de0c5824900d201e43cd87c1225a20c43bd88890fce147422b859f096e1542020c0eb0f4e395c0208dec8f4f1e9c71151438712107a783ce770d2639fa3d3c24901d60aec8a1432f9f3602cc3d38f071c7e092419747a780923eca020c30d05763d8417780410f4d02ce0598fc6a38314cc26451bf86ea46f64038829085946e60b290890f0d46de299855e816702cc7d9514b8876066c0f0833081673e6c059904385ce410a059c0b3229546d60c58ef09e3b118c24f4eb78062128245ac7a10fbe089a059c1851f36092418588b50092376c77f80b3033e066c7448eb70072400c0858f1ca3331d7437a514b9f36092418588b5202601246ed8eff0876076c0f08e89066200e475b8189021602cc8018f1d8f361e748af87bd059e456409a48b59f8e3ecc78e80751169411609f82710065410e07591b48fb320c43ec48b59f3622d402445f98bf217d481ac165231606da7f8c389073a) (ReplayFast.packedGroup 6 0x470e43f88bc9ec3101c7b051bb8ec611523b9c7730ea946d640382f506f1096612c825b0e3146ae20791a4a3370254294883085f703dc17d80a8a3231cb43b4518b8202461e10380d8a2b7040410480d88fd7150426747af862e0bdc25ac24f05bd0a6e08881fd00ce1ebc8a8915b0efe1fac25a829aa2ff0144045515f840e08fc8af8207084e0c643ba86eea2eb120c818446f8af616c42378718872f01bc1cb4dbd8af236f28b4c5ed0ae211628afc20722c1453682a82c2a297436c06c809907f144f689e89e30906285a89ec48508fe27ca899c77d20b507fe0ff84b8a26345bc2e5439780e616f21c7c38f0df60e5a774c4e31dd144a602d8154a24f1a8c15451238ee21d92890c6330abd436e04d831f01b102060f180808247048c88c50818efe1e723d6c0670f5941be0fe81b52316059280cc73b202f1dc48585013841604740c150118a7e133a50fc539143d40261ae840d07053fce10683ef063e107a7f8c3ef21453fbe07b80a89f8f0d3c4154fb588220d941f94fb3a0be1d9a7d8c5630b153dde2b18f769f5f17ec7d6d16d1f3718a47bcc879117d3dde8b6858b1ee3215445e4f6d8bda18fa7b0c33f08a93d4e1ea907c9ea3051c1c14f4f84f60e027a6c14d07960e0a7a5c5eb0ec93d162f585949e831c948894f3d8af2177a79bc5950e2619f2798c31f084d29de1909096943f11ac2654929943e1b54368892914ee129e13f8546893b127400e84a69e531c6c3b787649e47119424f4f2184be151a78dd0b10e1a19fa78bc5f70c513c0e2f385730b2d3bd61198e969de722948724ef186be0fe22e8c6010ba13b7e2b188530b113b562b9859a9d87070c0f84ebf8e8616fa756c74307593aae3bb834b0ddd3a962b885989d3f17ec3144e99820218ec10490829d2f1dd42ac86449d1b0d4c1c94e738e2619fc33e805f08ce127a72bc5eb1c9715c42cb4e45880a1d9271ac5f1220537866f08e27903e0d3c3f94e258e8605cc1d64e2185b2423270cc4031bf31dd43b24ded8ca61b1a6f0c09101260f926e7c5e91b79370e3a181730b7136f60e185de9b43194c6cbc4950cf935a63ae86ec9a7717bc2ca48998bee173243bc08909fd212e048809508ae1594423d0db10c92106392883f8e9a20ce392879911451fde3bb91208917122c419884c8fdf1ddc3b247ed90ea21dc42988a70b161be43a647e982a2166a3ddc6570caa00ca3d3c5730bb91e8638e8764868f0ce41a3479f88021d923c9c7290f0b1d343bed173085d1dee11b822d01b11c0e0a983848c8705242cb463d892a165231ac7070d8d17e616c86c88a8f194c33f451d85b20fca1f3c35507cd134619f844e896f17a43b244b1a2fe219423dc8a70e9911b629a855d01b111660a9859688af15942e74443863e0fbc8b4443f88ba137c25d8439a27a01f2198c03d01ce139403e40a38cb21b1a021c0e10a2a010c05142ed8bda07ca0ffd13d00f5079630a85790bb902ce321875b0c7902c60cb817a808315e42f2860b0bb900d67d98035008202cc07280dd1e9a3fb405881db1cf902c60f28e7d2296404a040c1e10ec9010602080b3006a0204058901281b719848a640b18162461c7f640b1a36a3d32040ceab031a3d32020c041006a3e6c059808103fe3f3c18881db0161020604080db040a0bb418c843f0aa90bb67e78081830a1124809808103cb3aac0c48ef081b73b540c48e9881630adc05840b39c46010415e8fec816339b40598f70815f11bc236871881030cc477a407f881a0e0201ac0411f3600d405880af010237b407280e901ba3cc47d88e5703b601fc7b082b71f4901fe74b8039012e09047d68319040e22347d78fb509be1a4c03f9123053102060208081015f00d40588f9b0082036c07280e901ba02bc77f8f1b1c7e46ac04b80391e260c6421f8207111a226478b879b00fe137c79040af806a036c06e8e7d015e00d406d80e901ca01040ed8d691e96079c0f286ea815f00d406d8f9b00820bb407280ab015e02c48ba8e8d1e6e00e40868319049210e47a8845907ba3bd475f91310712107c06a84430f361eec03f813709a6139426f85851e823d1402c8f1c8887092403487c1225a1dec0b287e708ae167c25a868522ee3d12220d195093d0bb601a80db01ca3cf401a80db008203a48088da103c6078437542978a66132a06dc041239600d47cd80411c4e0a5c06d82ed1b7a037c6f08df9230e47346e7443782aa17bc0f741958ae2165206dc2971c46015412480b101b610dc1088115032a05ec1c488470fd220fc7794437816202bc15e81e7086e092476a8111226244cc22c4437886e11046cb8764852f0924058829705da36f406f8de1239a3882176c2bd03fe399406f8f36852f0a5c71142cf90fe21942e4429781b602c40ff82bd012e0c64124829704223cdc0768feb113a223470c82e1059a21043fb87f90fd644dc4238389067e107c1ee91531d5a1a6c7524297815602c406d8f3701da3fac15c8f6d1daa013412481111d32011414b87f71de50a5e12480690fd61e0c3f384570d0a41bc31a41ff887e081c18c8554806b00d47d940fd8e1a1d5205cc35d0701020615e8fa4806b3e6c02080fd010200d47868319062210e415b8f030fde02e43cd81f5113102e618c8311012601a43f7879b1062226414b82151e3d00d601a81f703ea))) (q (q (ReplayFast.packedGroup 6 0x245c95386e90d5638c415b892712c20c542968de504c2224a48bc07100da37a40398e1d0d26037c047806f1ba607e40678023061a245c1728def08060b7a48bc063124e451c8568916a55b01b469f8764a55700548d58764a55301b469f52a780da37c2945c025002a1c7c38e84a2922f12ac48b528983860d941fa528591a647668ec87f2a5034a2c942928125123a2c536806d254e29a435b8e2ea54f0344066928d0c3e4932951c7491f673ecc4515281a51601b494092a3254b385426b8e2ea547134c950c025002a127a940d2891d1629b494584d909be28cc940874ea53f137c26c9030a53b4094272903ea5174a247458a6d00e640fc94586b714d14a6e452880721754a6681c84e7207d4a0645288530b1d1abe3579281252d3abe26e8eaea52f01b46e2529580da01bc10c81a6a513188c9344e1389ae384a934d28924d2134c06880bf00da157c71452938ca219fa948c7130e1a16ea947c06d05854a3639f924ea51703440668073207a187c39f8e84a51349a426980d1017e01cc942855f20714a1e3bb920ea50b134c26f80d1017e49a42af9048a5071abc940c4df1d6549fe40383788d5f01cc75346ab8d5e1c34355527d80e649e293dc1dd0ec949e67f284df1ff549de850874ea4eb13647ed52738e9e49c63ca909a9d0f062c74350ad8e7e42b2937c7250ecd49a693784e724d201cc81f526fa4d249b603680731c3949ae3bb90a4a45f0904917526989ba136c0368e2ea4cf427c3a75265819e033421a8426a4c7201c1ba51e1a3c21d3a930c1870c51370606680bf030a08fc6e0525fa4ae37da92ec3c50ee5496e10c81a4a47b100c91e4dc180de01b46e05259881242f292bc4dd09c63f5a92ac79b107612e2929c1310b1d49261ec88b2a37f0d4c8df4e8b9d164922742c0d1019a01cc037861f1d0a1872928c07100de01b46f48ecb03163cb2927c07300de15c42dd5249a4920f5492480cf019a0f14213901ca49b01b4716524b84423d52924cff91d170344066807300de187c30e873b1d0b15e42dd4dc19d0a3a2c6e0806f00da061c6e34e8b80de3a140368dde9d0b3a2c0c5818d1d093a2e74581891d753cee0c58f3aa48f033405f8409047d49163b588a9915222fa3b9c0cf019a01c403783a90e7a0ebc3b983650849490e8699241885a48fe41788c0a47b17a40e181eca477201c1bb523984be0ca4161523793de236411089c4a46b1d942f7849ea15b01cc03886510d5942a62b19233215a42a2919c1311f6148c636186c50d4d48be1868892a45b432c217522b848248a618a8298a44f34ec0aa5225809a03cc04552238a82132a910c4650a15175e2eb911882d307f40888168a43f019c10087b4a43b15ec90dc4730e31486605f80bd08ca0174019521783fa04440c39034a42b0884909c77d0e9d48463bd92069f6b0ff47da4667900a203c3c688af0cce1d2211ec06f00da08f40d3520f87fa1d92906c57124171d0c38c508b8ef2422a8e3c4fb238e13fa904c5750941473e3a185b88df71be437d91cea40f17b432043b98772402286dc20721b529de329832f14ee1b1a902c6510cf93c8e33f867d00be3c8a901c65305a61b22900c36302860e128ffc03320b205042cb51fd8bee17228fdc491093200ca8d1c01923453b3604e809b1d9947de8fb91d6a3f3025c04d8289060d47de04b809b067e09ec18151f581120b228f9c09d01361c3436651f1925e027404d832f23df1b4c53f51ed813a02642f485e0a3d708f422a47b98f72215c2c451e9813a026c19751d7a15e475a8eec5ef08124772857c6d5215d479e36b8768a3cb1b7c37751e3850619fa8f0c8a5100e1fca8ebd1d7121d477e09891daa3bb1c7c3f751d7813a026c8eb51db86ee476640788af0e991fb63f68628a3af1b4419789249cbb0ba41718e5c9ecb2294403916a9c9339241728f64a15f027404d86d3215d47562b2858aa3a7027404c85e7230142de39b90b6a3a3159409891cf8b1647361bb91c9901e216221bc097004e005c04c843703d1471604b809b060946062b985e2a19b1dbc8e44fe1880e3f8221fc0370a4e10fa4bac39312ea1d2a7f0c09701363f82857c32f14353f8619f83049c8b1cac7224f69a15e22f2722c3930e9a25d63cb88ae92931c84722493990ae22b482d48518bee172a28bc027018e05ec7b48fd30a2e009c063817b0306430c49c81570192027404b809b0132107c204823103d207bc09481470bd221444ba86d1065e263a428c09d01360d6c3958fe11292254c2b2858b10a21e3432386cc9fc31cac1ad8fcf86ee447c1c94fa3812e02642f6823303dd3986395835b2199145e01380c702f63da40c180c90a2e1d742078409081a107c7304f69812e02640cd819703d1398604e8097002e026c8e4892f1f4639841748fe11ed1145e01380c702f6060c49c80c9013a025c04c91c50462064c8c0841f03e21d6c8e48a291cc2145c7e751c5804e031c0bd81832186025c04c81e903de04a40a381970eb617a48e48a2914be29044b38565013a026c3f9880d10ae1634242832f14fd24e601380c702f6060c04b8099238a065c0c98939138647243ad875d03dd24e601380c702f647140a3893912d60d4c0948377101e472e457905aa38b009c04b809903d246048e289a4a3931cec3aa51c5813a025c73485171fd9) (ReplayFast.packedGroup 6 0x16bc8324125824a175a6dfc5730bbd354638c91950cbb197401949618e4a4a8a357c463238118e63bb86f28c6f10a421383fd07f1176e09285db223118c629d85d90c390e6e2f6840f1bf102c608a839b016114b612682a8895b0b6418044ab8d3648a2003c06f1aa2001c25584df1df912ae037806d1ba511360378dcb09b2137477344478e121c142df44358aca16221f5c3eb115908f687d876683c31b7c355403f87d2425a01cc1f901d61eb2003cd5112c235449348007007e078426f8f570c4600e445a41e1a4d2354401f8007031218cc1cb81e111c2169421a41e1800e04a4934823d0c660e5c10c8d51007e137c7e284350b4a078490989cc886b354426f904a83c316940f0429b80de01cc2de80d1019a0a6a1f5c8790c590a6e781861c83c30f64527403f800e354409484d300de01b401f81e1034e0a6c29084ad0956149c71488f711c2388c946902911ba385423f88da853700fc0368007025201bc0f081a71bc634fc7e28d5109a6034405f829b071238243188e2f09ae3854777855f05da07a421a83ea8537230c0fc806d1a7e042c2698063088e44ec07680df1c520a6c6df444780e201b46f4830d062a37c471886e90d5d07866a8896109a6034405f8d51007e07842af429b9dde4a920f0c06d0c660e5c71685a50466238201fc06d1aa2001c09484d3019a02fc0c281871bc600fc70a84d51c52078411f86370c6616741cb8e2d0b4a28ac23f8a0483c308e4826403f80da001c0c38de3030a34fc7e284d3019a02fc0128015007e08fc923844d246900fe26980071f8a01b40c38de31a7e384c01f844d088e1d9201fc4d31c26354403680070252061c6f1852d1c5200fc0368d3f1bf100fe290807100da37a406780cd004607840e8840f080636fc6ee82df011e00fc0718def0622092414d91431c1114b60368d3f2052388c8268e130c6618e41cb8e2d0b4a07442968ddc9f9301bc76b483d907a140a7e2c06d24fa37f2777c0d1017e00542af91ab0eea384c3b247e58fca09aa753c2010b4a05926a8d26d00e649e46a8926d000e01cc7538fc51dde3544003926d1f9204a42698073253240a40c480e701a202fc039807100c63e6481b830d20061e6c8909023207940a6012801520d63c0c24f50238402466a7e4c07300de3bb2777d26d00e64a7275aceb509c6139481d4eb5a046139c8144ea780e604a426980d1017e009400a9299253a157c24f84a10c6e165c38982b70cfd35466a880731e8d35466a886ae90b71ca442d85a687d7033c06683eb083d22d60fc80e51169354606780cd00e601bc75381f903ee3b4c75a8edd1aa210d41f584249aa33a9c0fc806f00e607ec7778d5120ea48aa753c4d301a202fc753855e9d5f01c49474ea7a4da001c0c680e500723a9c8d887dc9d4f188c9368007031a03941134e2b8e860eca70dc397149d385e2f78e4a9c27009400a85eb093d383e38785969bcb01cc0368de51c1e386c2708e1e9bcb379470b84d51c55374603980710e7e1ab26e5c06f00da372c26a8dd09bcb136c70948b5831622d403c48718eea1902225c60910e21f2a0d9c44b0365245e3ca874e918b01cc03787130e1a16fa418c859101e0de2296c5e10b8a290a130c7170e2216fa003c0070bda48ac00384d300e6009400a8eaf12c249b481c84e30a5a4092003c6af00de410400384df1dfa134c1308917208248ac00384d909be23146f285f1072e3acc7e4902f106218e40c58f56918b01c47ce400780e601c47cc807300de3bb448b80731f8a0984820922b0be201cc003818b1d4e36bc7a3902f0c71001e186904101ce0984100922b0be2001c1c480731d4e36bc805902f0eca033c0668779084d20c6295806304021694462800581ce0c3441887ad0f36001403c5041a08248ae269904d81a202fc2af504184c201cc0368e1d00de374c2d280711bd234fc2f89297205e0e5c7178693149a1aac3728764a05f1d740ee863e922f01b448b8dc5122e4a0a757c073252e3abc753491784c2245c357875d0be2134c06880bf03ba18fc2af4917922e1aba4b0c62f0c61245e48b87590dd5245e26980730eca4a2c954929f1b5d1abe318862f12c118c6039806d212238ba317c4dd09be4122130c4d30d5e4a04130891709ba136426f862f2082412426984dd09b218bc6f284df0eea01cc3b281dd24f201c403782b71ef63d5c7ce8efd007603940c580790f3644b4374904d0d3648aa317c631205e18bc81550ad8492224a820c6af2502098448b904103ba137c039807100de49e47ab8f9d1dfa3f243e4838924ca407a820c4d309b237e46f2d28b1b55245e357928104c21dd46f2807309a640e46d784e3204a18c448b4de5a50209846f28775019a01cc038806f0c5e18cc7f28eed1f323d1c6d780e5031640fc3b290411f8a1f241c4900b086a4584377504180e60adc7ba803b00e601c47cc80790f3644b437490410d1e48aa3f3c3110fcd3796039903c92c301cc94c4261a5021abc039806d04c2387403684d31a7e38a426a8e150c621dd448b4927906645c248bd27b0c8918c601280150a5b164c24f426180da37f494086af249a01cc0368e1d254a01b4317863109a634fc9558dbf004a00542508e2f0c5e18c4956837d081e01c40368de900e63874349862f0c624ab43198de301be023c0378dd303f2)) (q (ReplayFast.packedGroup 6 0x1e343dc866711460dd433a8748a61b1cac98653b1869a156c378458da392163299bc569266d4ebe24293aea66f4cdc2e553af8906329241ac0bb106a18229d6c72f0ad21804898876a8ba318042e893aba2de434a9d4c60119ad4e9e1a9813106ed4e960d881ec9f373e6c3b553a38bde06529d0c3d90ea5469e2fb91a6a73f434c86092ee95d317dc2fd8ae8a73b120c21a539ba1a23f1e7e38376a733065c0cd81eca66f4cdc2d451818bde070c8c0534b83864d2a9cbc5f30c514e562dc85bb0a7e18729c9c1ed03de01540aa4831826220c28e6c13123994e46062861ea0c7418c3a644b18e5212c29c7c0d50abd4e361108a90a71704840bf5389879a3d4283ec875117641f29c3c57b0e314e162fb8840a7070884314428d829e0a341c252f588fe152c8648434a0fb1cbc2fd92f487af0f5c83e5381a6d64dfe02c81f0a6fb17a4794537ba3f619f2798c3f91e620fd29bcc72d197d4bde09892f686570cb419580baa6ef04c41bc537588fe426a9b9c13123a94dc61e19108a6df131496a536d87a606ba888c72b222210d2850d0a10e994dae0f681f101ea02a2428c56510a14da61428682a6cf0a44838c3530e560e420c9c19320e14d9629d861e91b3001c46c536380da01bc0d653618132007c9ab535fa6a20fca430c2212265173631388610b994be62f792f8976b17ec2fb8bb4a6bb114415b8452a6b708640f9534b88064d2c1fa9359840e07b29abc3f507ee026c9a853558132026c1fb5353817a031c11f8436a0373cfc80d862520394d461b5836d00654d3e04c809703e12f6e3a6872b0e522f6a9a6c23f03dd4d2e0f681f101ea08fa9a4c7290e56301a9a3c3f30d821c623edc1370fb6089a9a2c72523b54d0e2a58626a66b17bc99a50ef8ac21c048775341a4821da2264c6ad0d521504264533fa4824aaa877d0ef0b354a062b29280a67b20a4219533b85e24bba99cc57125314cde42e8864a66b05242ce53338362174295fc5f7257d344630085f71a214cc61a991daa65f430c65e50ed844243b2996c36521f54cae3008d0ca6531c541f9509fa13e1d32993c5e70ae61654781932588ca4c8e02e84a0a64304a485d531f8cae09cc33f531d8ae6179c2ca528d8e9a097c946531b81d648ba98cc71b06ca1cf438c47918f221d2a98bc42707e50fee1b283faa62b04c42c553138bda18ea97ac76725ea189a988c4830b114c3e1a090668947017c251530d86a6225c87e530b82621bea8e6d1cd0b1d4c262fd8766a60f0d4c39a878ca60b0d3437a52f18da62ca2941c6d725e146168c286f490bf21e442f88570e5e4a0a981d2ef05e210b2941c5630bf64a0a980c64725ff097c33f52fda3f23ec297dc73b21d14be62018f28a59b4b3482d50ff86a643fc3a652e38806070c97152f7a39a48ca88ec34d22394bd62a286d70dd94b6e39392daa5e7151436b86f2a5e30ca437852ef86a60dd2814c5e9080640a290dc47124354bb63b786eca5d74a4c974c6ab25cf0aac37852e584ce0de2971c5df0e121d92970c52f228d439e19483008df71bec87352d186824b4296fc5310a7a1bca96ec5810392177a96dc6b30e954b661a086f4a1bb17ec86e52d7890a426a96ac73f0d4d4b4e27b805309f946768ce88c0a5a309fc180519b88ca466a967c00713dd4b361a990fea59741642ca52c98fe60ddc1a98bd48d631cfc3585235880e48d2963d28d0e994b1604e90590b2a165c232814100654b0e06a8426a5831be43b552bf8bf6342295ec81f25771c9423d52b9800e27f295bc00713894ad61068424a567086421751238e36448a958c57b0065460e8c1874ca55f04c488952ad86820c22955c7310ed14aa611480d8a54f06ec0f752a58eea1bb285fd0bf0aa14a8e8b890b30aa120864108456a53f11cc232867ca53b43043b450e78e9a2294403885321cd42d682990b51f614a6e40490baa5331cec2da5297883a0eb2947c7390d4d33c62fb85fb19e14a3693f88a4a51715948fe52838b12169c26a86269b9715f438c462f8c5e372a940d1fd216a162242cc859105e10b293ec5f7220549ee2fb8926a4f31ae44934873a0be434a430c86110e549b61a78864a4d3034c11f526587ce42fc8b55235867e0c22915c1570b5148a620387eea41b4a6c82d51f990b2203c85d51c1840603628d8c3450c7125863498960a33709fc3405197911621ca8c5c007127d457e13f8682a28709fc33f48319062163a89dc00713c9443e27882c2a1cf439c2c550458e62443a72ec2812089225607088949c93397472451278af2370a3c5c0e90f1516ae39485aaa2434a7c94e50fb8e3e48327b6c2331ed9424618c918aa0df044483745d18ad21742833c775232d003e076800e8f5300dc3d44eef8bce3bba318c20f0c613d462068f508537395c14d4f618eee3d827a6c4051e9941961929126a08308548b04dbd8bd236f2447c067111d07fe1af81fe824b083c092403f863e00fa81dc40b23f10ee60a383b8863b0c74833503780ae0a3a817d003137540a60e190238bbe1c5c1fc50038122024c1f34fc586420362777c1c31b7d3b9e38790b083ff0ffc1f940098012000c00681fe9c631c5c1d74e238876457a6f8c35f07fe0fd26f7c543042a18722d5c5630b5537a62f585968c5f18bc8484dcb9c5e18be31792988baf34142428cee8b5f) (q (ReplayFast.packedGroup 6 0x51a49fb86e5020e3474688936b03760fc411f80fb0c5e085c418d38726ee2b4c5cf8831196d4dde872823d114a2ba4a118cf1087f201c9bb4217a0aa0f6c163410788064aa40f781bb01b20214083417da8f21b349ae849f08c6009484c875b0bd2085c688948d06ca4e1c30c843f284e1bd4060810301fe05f40f48dc51fe22ba480e443f856e10faa46d05507b610fca1386f501fe0b1a21fc3dd069a0ae43d881bb03d208241028ed71fca3fe474d8dfd1e2206242d2906e842f17a4a3c86cd26ba127c231802500564aa4a46948f06ca4e1c22086191ff6085c06c834d010a10fc1d381aca91f1d6c82a948f284e0214163548f8bd20ca48318c692482507aa46c5e90eb651e49ae849f08c611dc20183c3056e509c37a80c127e6151430e8b1b03d20fd40cb87110b7e522ea458d0b20392c6e23b81b12916514ca0f8b1b117e21e436a86270bee338aa45d0e5047a2294451885320be4aaca2a85f7162a1b545f9535da132100c3bb834b284e08d49ae93710822110c68881e8a6a717bc9a7814926a5522632b82770cfd49a60619268a90f080c88c4d1d83e607bc08b91289a2301740aa4d0b9a22342c68e5485840e07a2a41c033037e4d5aa40c16d024d44261b29108a70f1d0c9c3506d827241b2a3fc149046618fc0f481250b2d4a7694e916aa8fb1b8c364547b83a218fa305c60b1e7951e62018bb2a8ef0524781547583620f92a39c2e3085951b6265861d0b7d515e36f86c8a69b0b8c2a84f15a80e45648b582cb0362201436485df20be1b5c2f8876c9d0f510c7a18f15049e3a1a6e5c73f1b953e7ea3686550cfd3d7e18e946a9cab026404d83f89c931d740f942ef9c923e7c72a82ef1ebd3e8605e80c726993d9e04e94569ec718743188e5f842a0fd2726c75d0ddd0ba67268fa11cbe0ba47b34e4d9c9a0b8c1778e589c9b39341728f62a8e35094905546f8a6a187aa36c40d0cfe1a0c38a828d093d51ae35593fb210d408e0e09022a41715e49054317862e0c6c36454698ca61c74a3487650dce3c8c6f654698806516ea2d8546a8cf0c5c16f5465a33a507a9c7c0c1271d518e105817ca8c3017c33e545f86be0e0aa2ec20b023a05eaa2dc6531e46510aa2cc20d2231515e23280329d1f119496f850a9d0f035c16f4dc59bc63a3c7438dc4a35f042c0b24f438ca61b2436686e11e2b4a7c2854de39bc6374c0c68ec09bc7061c0c48de29d473d0c70a8fc31d4646bc78a545597fe10d4606447188e2142aa29cb690daa33a2404c80906e951460378032a83b1dac869941ca89f207444b85c307c551360a381aaa8974d942f154498a7e132a0dcc1b9289207b258dcb5516362da44288b64a893081409354478e623a32a22d0c122d5510e3298ded0d9a093ca18544186ba482a3e4cf8f1f7e382479f87c91dc150fe26b8e1ca87b4bbc88f8e8ca87706f42ef54398dbe37b2a13c6f5284e1bba10bc1bb083a08a40b78216a86f50c46f65435875e048438c54338e86372aa18c6cd0dc60b7aa17c67f0e2a195432b8385285b04fc019436386c20d8c019542586ce5092a15c059234950a62bc9408a84f14dc2af542586d200ca831c72520c5508e5da8b98847b1c9411e400580d20012a0dc6f90b11342e2fd8d0a99e333c4a0d54218c32187c0de822903d910fe7348fbd1fda3e0c7f28dfd01c21a4c21f52f589221c74039917723f647fe3a1857d06d21c625e1c5690c021cca5dec5ef23fd2ece2f68df8973f2eac5e48bb317862e7c5de92f498d331a464b4e2b9bde187430c82131c55507e3b691911a4617dc69451098e864422a0ec72d183531a66488c68977b2f0c3008bbca83733cc3008cf695d32ba4577860115d500260358008a8331d1438c54178bd206f42f1541582f23afa648cc910bee325aa09c815117950462f691228233046408d8718a1bb04c486e540f818a035411f540d8412187a954c22f2551502e1038424a81317a42ee5407a17e45aaa02c23f03d126d64da85fb1351500e7b2917098d331dc6488c8325ea31a2a00c5f725e9466e05281eea04716042ef4415881e194c16c86c9233610540e185e920460fdc19382150aa94f4e0528304a3371c749e9841585b2194c36686c90a7a466c285441388261052845c5ed21150d0e20780a506860c129ffc015004a01b403984a509f54ff629f84fca7f71cfc35440a18b7602842da53f9800e241a9fbc1c30bc54fd63878594a7e7030c0608426857f097c15f53f188c613329f7c2c722fe0b029e4c72f27914fb62ac84fca14f180485353eb87921fda9f4c15d1dad4f9e2f890d286330c6421353e5a76e0e02853c569214d4f5e24293d6a7c722f495553e18c1636f29efc72f21be1d9a9eed23f0ed14f6e8ce92aaa7b31ce480b51318e5e18042b491310ecd4f5e2418caaa7ab17bc2cb53d38bd24a1a9e8c67708694f3e3688b42a79b1b445d253cb815207ba32ec73f0e32196c32e46678e56199a9e4d05f0c021daa9e3c1c307e94f163008832a78718047fc53c18e5e057486990dfa1be16a29dfc73f1aa14ef6429907ca7770ef48b3c77722cd4aee8b692bb11794ee620181c31b7a185c79853b784e20a0401953b58e820a9c32d84c10d594ece213832706461aaa9d5c3530e6221fa9b8c3d30fed44e63a1937090a317dc9d588508e9303bc89c466786a6) (ReplayFast.packedGroup 6 0x4ae41cb8a250c3a4c7424a89418da229ea490c2450e7e03440668007124227ec1cb8a1d0c3a4c7424a86d114e924861228941000e248406880bf0abe278c36a890712af1ddc1a286f492431d0c06880cd072e0a6c30e8129263a12544ab83531242285c88092da9243179c38286d10daa48a4490495792e21b444c5494181a203341cb861d263a462c24a89410da22572122c73b072e17c4122884112c50916122891b872e23b62f8884087af086484f424581a203341cb861d0e7e1d0c39d8711017e01bc0368a81147a0f5c47688f9026237141228e9b248e388c9e348ed80de01b411881a687af01bc0368021002a055411883d30359091606780cd00e601c44df84290fe620147498e9d20be1a6c8c840238bee20ca00fc91b130e0914523874307ae29b44e98a690e4e01cc038806f002a007c01192910b76493c38487170af228cca1a8a5507860edc47692af12ad246e1228a4700e201b400389ef1422246c1618a6312ae0a0c1bf829b27fd298e12f83d7259a29b2508c07100da0b1c48dc34112361b5450849d380e601c44e9424580e20914534807313a71aac36b8ebc90b301cc0388f810b4a3e12122c3d714da1ca44e980070e9627bc4528853048a298c329948e848b0f5c536872913a621644c3824512ae0d4c038806d22ae097c13382c30682246a122c24510b2261c0ae88ed00e201b41e682c5050609ec53186d31235274e1228859130e057447683d714da01c403686b314c6274c4ab8283079a0b124e9c859130e0f5c53686b713de1acc53189d30b3e1ca41a9874d114a228c42994910c8e1e324e9c5630ad228cca2f8a5490b309141eb8a6d0e5201c4036885907860ef41db88ed13a6255c82e88af105e10b42178329030e4a3416148599f923e64038806d058e0ca42cf8341123621643698a6290b3274c967885929213f26038806f0e2a1c341d74f9980e201b41a582c69d8b0d543c64ec181ce03942184ebd87ae418c53644ab80e601bc769869b10310916039806f1dda3f2412283cd12ae0f0c4c3835307ae391453642459f92001c75e83d714da01bc03688ed1ba63e647608dc501ca09141db837f130e3b1482e82410076228c03e905f0f3644b425592aa848b01bc03683d714da23b46e98ebd1f923e6476080e51bc6001c394895723b64b1c122803b00fa1e6c89684ab20c53e6603780cd017e08fc21d8ee09d9701bc036814903553af603780711d9537262f387648eab420403e43d780e201bc1eb8ecb1d1617c41cb8a4707ae01cc03885a51f310f5e1eb90f3130d0f5e1eb8e8b0be201cc1cb8a470b4a057447683d91fc90f5e06780cd00de1d54476925d07ae109c77047559b92255c1e7807100da0b1c039806f1db63b4c3498a690e72523437387549b9349744c3949907aa061405f80cd047e261c1a980cf00de01b421387311d1a372475e8813031a48eaa4cc07100da0b1412f943d8e6250f2a4bc35b0721525612f82cb0601524e3bb83450ddd5246523948f8cfa11dc24a909b14651476200851ca91b01cc03886aaa91717e416c9328a8bf125498e533d830e4cf29f5c40527d54fde2f493f6851b103414644ad880212b27b6c7711ed9182e2f2860aa04717a4811545187fe517a3c0c0910f0150d63a19435075e4e1ca28533d83f246ba8dac2f3236a4cf2a40c5eb0c8951a62079410a8cb013c0454f4f88163d3aa2ac67d263e47eaa29c40b0ec9458e08191628efb1df43a5431b8636456a7e3cfc7085d478e32891e2a87f02240b981aaa8733a6c6fe81891dad50ce2fb90d29f3f041c20682830cfe1c541c281531f3d3e8604c80971f4144868908e15287e38ba81ec1770b7651242dc4e2da09640f426f8e2ca8475094a19539988423f4a9bbc3db1fa54d8615e862ea6bb0abc1d7526b86761b8c37850158e3a49aa7e0c4030132026c06380c90aaa4d827c8d351006604e40df857d2901041e253810689931d0415384c89e3b03cc05446558caa124c33e4f15881208e43fb42178bd2085a743c49b26d131a60f490130349195e32b8273053e0d9c12e4b9f87520aac33f87150e1a0eb258dc29f04b920c6101823e8c8717bc3214107906217bc08386530cfa19fc249849b04be09cc74385731636462c0038f15133d2c6e8e98bbc9063041ca2d478b8be218fa220c74302e616ea1f8d2930ca20a9c0be82851e390bee10a8424842f50242f181e5041e03620bec7410d59041e38e840328f2194c33e867f050a09cc08385ef09264a1c9a98bbd27f2001c36a89e2820f1c74a3c86530cfe0a1412f867d08ee39cc791849f287237b436684630dae041c054942b05f603cc37a875b0eee4fdc0be82170c5e0d94418417d8e3a194c791867f050a041c054867d0d9a0bec07980f502fa0f0c1b282c7035a0e9c220417d8e3a51e43298f231bda1b8433f8285020e02a40608e730cfa50ac36682fb0dea1d6c9fb861d0eee03cca1c916120aa0b1c24f8463080605f49cc85bd1bda1b5c23b948a82fb41546f686d7163637b436b849f08c611dc0be8c6928a6519410e86251f22382c8109015201a3f0418686930f1505f6872823d114a228c429905f255651542fb8bf30a962fa2083c71d28f2194c79186cd1bda0c8437086d70cfa19fc142849f08c6009401594391ce64264139825f08ee100c9ae817d0eca))))) (q (q (q (ReplayFast.packedGroup 6 0x190639f8b411cc2434c8b685f10c022d145a185590eea179482d86f10c8222bc1948219105e10c20a1cb131aa21cac32c8143167e416c451905f102242ac73086a70d5212a426282911682525c2d58b1f02ba094c1e68a8a9cc31b5c955414396263b4c5458e61168215c40a14ed39f323e0a730c72b20ba228c8558e610ae6429c5a14e6182ba1c847a28b450442398458f835f0e313a961ff838482873e0c26280a102863a926a8d10f0e261c543868d5121ea2cfa6a8c7211216243c24b8d512402050c769510fa21e2cfc24b890f1216123c1b1872120b6228c82f912d25561b5c38c86a905424162896c73f168245b48698b450be207ae2f5855903d5443e395905b114622bc408882f21ea1c441af8b1f292e10b41488329221e1ab287ac72121ea01742068384a1eb16148d184a508ce11dc485890f20b6229442993bf21362d021ddc16d0b7504860908b4b0e7a0eea090c121210342045a44121876e0d74390890b121e1d0415383ab075e08448f18b470d722ccc9da90f5276e0484880c6590e3143d684990f487770eec3a950f584a645f416050818d662d1c7d6c2830a8d3e6638b93889f0b156427f4f83829a16627b4d1c30ed53d5629d850a90d7054c78146098c1206dc3e9886a9e7719643544ed9a5be1b843634ed38ec6165a767c5090bb93af61fe83f708a6080c8b143b5876a43d2758c05f1ecd3a8693890e49d3b1a6c3478fe69c371cc47b490d29bff149c22e84b89b8304340fb81b684b70b7c12d86c69257129c4954a7b8ca61b22519ca33105129d62f38dbe948f102450ec71f217927363958dff21fd26a63f991c91f611a0634088f2931719642fc49218e5e3da48b641cd81a2033430f801f039a2484037806d035650e44c38ff89243007c49090e51146417c8b6892121ca22944298725039a0344066861f129621044c58f0314562734470813123b2162c2b089a8939b4394457882f00de01b40d38219046210bc4e64921839a0344066861f00de01b4490894b149e3a2c4c58f0314560f644708dc5019a02fc470823f026210ec7504921803e01bc03685fb1d16493477d8eb1031223e40d382191f590ec60e1871707e90736094801f039a0ec42fd8e8b0bf621047bb8a3c8763008400a81cd02aa007c0948245129628ac1d886fb274224821d8ce8b0df6293a0e6c1cd13163a2c1d88841149d0ec60e6898b10820344066861f249a3a2c05f806f1ff2052447c8efb02ba062c4ca83b11ea9274e397909e839b0344066861f0ae6179c2ef89d3143a4934523806f1df6190c0e68a7b1191291e98e8a4714e929ee0c58f5494eb3a2c95c8941892a25045124a47a49a1cbc2b985e70bbe190c0378efb0252373c0e68f5503164a1250ece8b0ae604a44a58a4f13520d549a249d3803e17ec98e8007148e25c215fd0c10fe5091653d8245057e2874068859f019a187c745801f14ea1c3c05f89d3147a190c47c823f249529ee12282bf14ea2874745896300e201b45278743132a490c91c939e943b091415f80cf019a01cc03885f1143a386c39e87390e76109c526900b1f1e1a4c80f4a75803e2774745873b13690afe12282bf108217c400f8a6d872e26d62fd89cc857f21042f8801f0e461c343878a6d0e9a2294403885314ea29ec74982bf0be6388c97789b504be28ac21a84770cee1a0452542bf94ea210400f8a6d057e370453d87230e9a22bc417806f00da25fc1a991db02524acc0d349efa13627bc3164e938be20e5a6e0c5f711cd0afe4208a7514f61c8c00f8a6d0e9a22bc4178747048a01c40368185044210cc19483db1b8204a415f92c694f71d0c4c54a758bd21c8c536874d114a207442085f10e1e01cc03785df036229d425585bd135129d6122884114da1c3c2f885df03623a4c1c48747019e033453d83db1b9e107c53a4a7b908229b4391870f0be2177c0d88a7b1d260d4c8ed812925293a4e00f85f10e461d34452881d0bf61c3c7118743095626a2711c07300de16f44bd49a99b9e26a26ffc25f058529ee391878494db29b44204a7580e601bc76785a51f9929b62f8801f00e601bc2fd85bd129529a6077843294c7042c2b685a892c325847c14a559db23cec6ff4a438bd24d2a4aec40307e920fe28086c6848b091441f895c94672074255483f8e4620fa50bc5e921492846089810b0b1526d650289b5264216624dac00713d2125452148db91b6125436888f289570d541f1424589560804508801f12ba0914391870f131628740038971142e26d41aa8a33130e476c09481310bd228ac2cd8a47892a2814521c6d1149528ce1aa85c10e4601bc03681850e9a476c4528129021646bc40e87c30fa608c40db81a522ca0efc4bd4a1d8bf6007a50bc245131617c43878dce8957007c2fd824512ba284450e897b0e8229344c585f1003e1c8c387874d114a201c25583bf130e373c4da87f3025204c450b44ab80e601c40378ed31d8e1a4c2554a1d86a6391250bcf03145528464ae801f048a4aec4a549618d36258203dd15d00f52576122895d1ea6293c51e801f1242274e2b1807300da274c45d88bf10a621e442f85890c4e27f44f7c47709f3151427c49d38e461daa4dfc1b122c9262e00f85fb0bee290a4c3c5fb11c125c62fd89e892bb1c143bb9258924317ec5274245848a248439d80d1019a) (ReplayFast.packedGroup 6 0xa415480c7013602649a387150c6e379aa4cc09d01361b2aa48c0cb018e187480c8620a91f026c04c948d87fa0fda778c09b01320ffc7784753a3e61d4a1b7c031005e0dbaa3ec01b0115518e01981c926ad517e329802f05b20db42fc832f211a14f40e4850aa8af102c13d8300a7bb4f742174a33946610baa1fc0fb22fd50d67f091d6a8471d6437a526390fa498c37f8678849709041258374a2831cac8a092eea7ff1b4456f53c985b20c129e3c2390c7d4efe3688ba6a60f192498353b58e0e51f29d0c7590ddd4db6395877ca6971c1c9a3c09b013a1b32965c7590dda461496587050e12420c06c85410b694d163688caaa64303543ac853521054c163688ceea5eb08c49b652e1878650fa96ac6e30ddd4b3e2ad9304a5971c14384806f00e616ea963c33b05460b1a74cc75f0eb23a6218dc31b0dd93a662ac90671d323a5a952caff02622f3a94ac6590d91439e82b842d0596439a946c0a5061142f638f840f21790b5616a908c9d6f006c75b5285a84600ca18dc543063549c616082c301120f6a72fc20f1cbd49762f685e919bd3736032806700d637321bdc40307f20dec1b68154888315c42204dc98e3e372292cc5f724dd437e39790df0ed549362b1872f22da17ec86f47db821607e43ed524b8bde4b2a78ec04d1e39491e02b91a49b8715c46e1523b9cae17ac91cc05d0b2948a632c94569003200419940b9876e02e2900c6df0145478e3b0875f03d93dfe7e686931efd470e06e807ca34714cc26751959036415a8bec3d520f1259e53f892f04ce259a8aecdfd03163b5a8abc11102c944b608881b6a21f096416f51018a76488287fc5eb0c7d43d623484a09bbb37740c58eb88d5f13bc35750938032424a84ac05f0066124c1c04e398126024471c5093805e1282840c031005e0dbc8ca4fcf81f6081411f4f998ee21912769c11d28c53a4602781549cc306040bf80c10032022a6a8c53908d645da5a3c30b25c1243e29785250c4d19ee033806907291946203833f060113263d986f488671f143c1856b235d0fc60cb83bb822a05fa152c131247504860b981ac820f0a945a5810716821ca40908b0707762ccc35c86b7168e2d2490286512526097c87f8b13099219541f843bb854a2d2c0838b4107762c9c82e88af105e19ec5a2890f065210cc10c85ed1d2d243e33d9067168919ee33d83bb054a2d2c0838b4115162c9c82e88af105e4342401c0e7100601f23cac5ef0b390eee0908b07054a2d2c1dd81071682242c487834b0eee1e545a3871d0cfa3aac34186f50e261c54386825f0aae156c82e88a5100e45ac58f909508264d1a3cac34b02422c1c1528b4b0cf62a2c0838b411216243c3598b4920ba2294403879516260ef41538741276a0b1c160805104be50948b583ab08222c7a3cac107168205740908b0706a60a947228b4a864b0c94296467b820e2d041528b4b077602247c292bb16890eee1528b4b07762d243598b47092a2cfc23b81071d422d02262c79520b90eee0908b0707760a945a584c5162612545a38673259913161dd84c51686041c5a082a5169619069e488a320b913162478497121e242ca1287410e3e15cc88043bb88ee0eec59f43d78ac64c3433492cc8777041c5a082a51d422d2a0b6c23108124dc2083c2a51696041c39f8b490d662d1c386867f04be1d0c5898723024243fc583410782da04841528b4b16661ae40838b4682db0a945a5890b121e13145a486b30e4e2d1c98f83bb098612fc32080891aa22d1433d83d723f615f40b643d7811219f49b48713006605b60b685b9034e17c41eb4d5181124c7c3ba855920ce3e148c2834d23f603642be816d0c2616e233dc641077612fc1528b4b098a2d243598b47263e242c487867b26d204e4019467b854a2d2c2628b490d662d1c38e931f1216243c73091fa8c830eec26182a5169613145a487270d662d1c38e931f02422c1c485890f1516190459f81311aa247ec33d8e618ca6046233dc61b263e3a6c7908e910cf60adc97a86f50eee0f6a2a7c51f0a9d35460908b071516190459f8131054a2d2c94686828c83048458382a5169615c424a86830b32097c09492c687770a945a584c516921acc5a3931f0242242c48783bb1516190459f8571092a3a1c2dd8599022a489a1ddc08909f647ec2be83ba8c8304845838131054a1bec5a544c58cb2131436f86a68703017c14742a5854a2d0480c8b451166048458383d9078a0f545458b13164e0d4c9cd81290262385c59f42a59166048458382a5167e0f641e28a8b162604c439b8380854b22cc0908b07054a2d143b890b10e1e1c8c39e8de9162604a41c0c35307b22a2c0ae8fce854b22cc0908b0721e62c4c1a983d91516050e0ae8920824304845a5876f02422d2c1e7907881fb0f3c141814307021d7407e867e82871c5433f4121a102048458991e3168e1ae45998143054a2c9c13882810dbe1c84485890f0c822a2c04483cd1aa22d1495d8b41098a4b5427d92910e261c540b693be82770d8c019813b070535462ac8f851ad213f423183630066129409e83828c8321845a283238ab24a92152c90b121e10141a593eb0792459c10386df27621bc42ab80d906461aac27982c68287050c593840521260d2c9f583c922ce0d7c1608207054a10a20a1cb130286190445e88a720b5)) (q (ReplayFast.packedGroup 6 0x24fe8ae8f32926b185c475444588021112497c6d116952496a128eac91fb05e48e748eb8bd250ea471c0eb1171144e2898ada907b14342a7883d1099153e286854e8fbf00a4183416583fa422489b87df02ca46340db4847908e1a3c3498db0908f362c3468d7e89731b7c79d444d802212e2222d08d041a0fca068c71b0ede11140689075089a42c2319c34108db097c25640d18ede0344858437d8aca211c2e442f981fe5192068c4450a6a03443b7870f0e1a47cc22687f10c6611b483c820f0c1e0be436691010a1600bc00e91ab03d20df41ec922685f31dbc222844d23e6034438687f108da183c29a88e30dd20be4363850b0062100ca3348e3881e1dbc222844d20f21bbc39e873920aa1c343f8855d0e360f643619479212e50c4a3e82c28fe30c5c96a444d8e7614d49c7861e888b03443b786f50dda461437090b120f21c3c39d91f322b6111422687631f32421430f820f0bc64c9c2e9c2b70a8d113638d87651b9217ac84244458ede45f422294110ede1c6c222876521621cec391870d0e22113437686e10dae1bd419485f1210a187c2e98e5f0d9a1ebc2a387f0888b03443b786ed0dc2461437a90b123e6456c83c873b0e461c34387844d0dae0ca42f88763088a3e64842861f041e178c79187f18fe222ec3b347f190a61fc4920876691af2e643f98c2e91a31cbc9bc48cb8da6221e3688b328fe3317c62d8c6525ae31722d8cf710869152e2b193bd0b1111363b786ed0dbe113437a936120f1113680885b1216106ce791849c81fb174c88040d1800e1dbc2a586ed0dbe113407e901901a20334039807113f606cc8918e130bca17ac2a98621110e27920d9c76f0a961bd4226876306521c6c85890790e7a06cc4b792431389152e00389e30a961dbc07e87f121621cf483c800712de1c3c38d9075089a009400a92a1094237a42a3837d04be4e7c49f47f1800e1fc407e844d00e601c470985eb0aa6467c4f289fb110f44f48198f970d26409a3f8c9e3089a00543b7871b0e8e3ca48d584090fe21e7c36a89068fe3033c066806d084a382c73890210da210da2a5c5530da227ca226c76f216217c407e9019089a001c4f4860113d9113638780fd0ede179479485df0bca51ea07ec073004a005400f8e8b0fe21ce439d824512e2413407e84a11bca3ad42a585a50899152e5268a050a96292c24086b520591fc674585f1003e01cc037800712e217dc2df857913d900d68f480348eab3de483d47538bda3bd2293c1530ea900d601a85270d66026c91487528a4f149c85789248eab10342f7934e8ea71b445104691a0b642cc82b43df87be1c549a3445d812e026c8214029802e00a422e4637881a1c845d941df83be171e3bb89488a2f4674869445d86820a3a01ac03523d2117453f4035806a032c015919f25f645da21dc75b0eba3e821fdc4f10b290f7e1fe8e5481bf0d04377403581be00d41db835d1e9e43cc8f8403581be47dc01a85c713bd00d676680c900520aa406f8ef10a2e00d4063842b083e18dc2e389990e6a10ec1e688fd0d220fec1ef469181be0f3401a8075018e02f404b809905060dfc53f86b513fe4fb4a02443b8192037c7668029055200d403a82c5050609ec21d463781be3b3454185c7879e1d4a2aac7110e2a1a9a06fc0df0a4f0d0420791c488bb1b4451440dfa3d200d406f843ba3de24ba21bc0370d7a470c44387a481bf037c1ec875281bf50d406480c7012e009c00b809908ba10dc0f4875d080604a40aa90f1083e474ca4893390a4e10ec063802702f623544b589ad01be26c221dc0c7004e05ec21d88cb11d6234447187f30c0221cc402443b8aaa24d44c1897d087618040c58ee28aab15544a980df129d155639887f3087620140c588111d19149e49e88d712da26741aa87f3223e474c398949107264ce40ae89ce88bb50d406380bd047e1dc48f990b088770d547e343fb8d1e1a4c9ee818b1db90f7e032809d012e023404d80991efa3c147278f8d1d923e2c7ad824301ba00dc08884df08ba1d52181c09b01320d9484642ef900e4bba01ad1e900690b063b786ee81bf05743008ee2806b032405e80170052037c01a83df0606022c7668a8305520fec160809701363dfc15d82ee8583032406382c1286a107a160c097002e026c0148ef105820a3c200830485833bc4160927108760ff421b43fb87be3b3454180c900520aa406382b906960d0415e8f7f083e3bc44b38f6b0d263d62181c3df14fe0fec7668a8285df0c0c177892e87f71ad404489fe87bf47cc87442e9910e1fc201ad0f301be29fc04e809b24521b2c3668a830dae1c5435a872d13fe022447e83df05d2277c01a8a7104424f7201ac09d012e026c04c90670ab228a415c82b306820af401a89671c8e14447b742e9812e005c04d802906963f84497828f05d10f7e1db8f4f0aa9037e06f8ecd07be43cc54143df87f6037c70e86910d1a1a2429390f307be3f842aac6d3125d0f7e4e180c9018e02740158017013602642128deb1c0e37648c883df1176225c2e38a5f23a629042528a29090a380a293d0f314fd0fee06f80c9018e026c04c83fb1f6a155206fcecd1c3a379c349949913261cc406480290552031c04e8097011a026c04c86d7268e00d438a85270c6e50d44ed93dd1b7637646f581f701be0c448564de78192) (ReplayFast.packedGroup 6 0x520a715d10328391d262a18e2a8a4b14943a450c18bda51fa853c72f214d42be2f792c49f83005c7e050ad8e42510284bc5e925c532e665c85fb1981112e22591ae9f8b1b1c36685411f89253e4a782c6a11b016c87143a783fa455a057c3a7015d0be60d082f8a04b016c0199129051e124c9254e3180b2119425049938e1e38c2032c99300ca40927f1d25f1fc541d62319134a09b10bc8b990e4a08702c488a4a638bf64912490c81507210d262048349046a1152418c15d12411efe2fb92448b5320c40f8413582ae16fa023c5630e521d3484f88a5114622b442990ab10f23ec484d85a914c6189c02381f9030e04d407687bf232539ee27f8e7b09f940e62b0922b1b2d24861ad8920a06b103c7945033829640b624b8598a04f0d6c85b4ee38e5e10b491f876a99e704a49d244d18bda4f1a25ec3d90ead059e29b89fe81bb1dd498940798e3e3b8a032ccf3207100de203877709a1004606e803700f21e6c3e0883b011e0194100852b1d4e169488d801102ce0a5425e502183f6249a10bc2170a0e24d406c4fc7880617a40e1936a9f6b100c9be431b86361bd23fac0930fe9064e31d81930c7d3e86080823e814316ec08a80a0872b05741ca419785ba09720bdc5f114e902c62b88e4b0b2a0174250802f08d2118c2da85bb0426065c0bd80b121f53e6686583909c4b10441b28e249f2f0d6c44b46f78c8e1bdc8f386c89f1b386c45d88c1100e207441787f3085e485c1f14f659eca439219ec33d0eee114a7bfc0db0d993df60fc82269ef31c541b4836726f53dc63b780de9edf15242fe927697272e6c242cb91090a2e4a7b5d41b0e993d6e1e594509eb314c4285407d80fa148492a4f4b83de01540f64dff80b6015c0f84439887237fa79dc065061a446a08dc11b256137262038dc89e671d6c1a586f49e5f1b543688b6096cb338c36a8b649e0b1b3477ac53d244123ae30788ea860f0b6420083069dc71dd47a54eb58a8e017c2a94dd9829e3762752c27d255939560a789de9c9f4804914907724613926a2a931f0f7647ec9b44e47a5de43049554e2782de0d9494b498b8dbe262a024c6e30091384e20583630709383e0a783849c170b2c1f04e07881e07b232dc65b098e1a9a6f5c40b04f602e26ecc28713bd365e3878717075933ce4c984e31c390b96047830b05ca451a623cded21ea1b1a4e1c311138529c68ae8f388e471c84a29464b86ca224222cc70d1b2d057e38787110e7e192c0af84590c82224436a8cde8c7b1b5c53d445982be1c3c388873f0c96224422c864116bd11666ec864a82bf1c3c39f815f0bde116431e815f0e464cc42f7870f21c1192e0af873f0e461c44387864b14e2311a678ccd70da2343262ec5ef1c1d29c62f78a7121ca2294403916b08b311645db4a718bde097c3818bb70b2e04a48ec4703881a1c0a325c15f0e721c3c3258d3b14e22ffe62786d118752b8e387864294971424363464b82be18f439f870f1bce192c32185ef15d2434c45d88070b2e04a40a987f31539192e0af870f0bde2b8c31e415f8c7a1cfc388870f149617a4448815f15c6310a0afca4b0e1e192c388873f0c7a057c4488c5d0e1a2ffa62ec5e9189e2b8e8728841114a17c440e89bf0bbd292e325815f1496190468c4a4ba1ca228c82f864b0c7a292c300910294972294403854704be0a0c9778bbe9123100c62e464b82be1cfc686854704be18f414192cd176d057e39190fd0c7a1cfc391881d0da6292c571835b1122158c8728e451082418c44b88a302c2057c300864b10220e4418a8aeba0ae459416687d7036d224631e8ae306b61cfc3698a4b103a1c3c6788d070bd22bac0c291650362177c44885f11c352246448811120692bae39f863d06b62bac722884120c6056c0ac852f0c124592678c85319e52b8e39f863d0da6292c4298ae319e233cc6834cf78da2335a679c435090a335a678c85315c6439467893c516bd33c642992d71bb230ea571c73f0e221c3c57192d7168a1cfc388870f081e317461d4ae396b2311c2078c5c9497218c4038cf3169e103c6f58cf719e215a45718c43081e1c3438882d914952b8e391871106b6379c7b4892715c619a48b59389175937ae679881d100e1c4438785e918ba310c6f38ae31bd62eb43f984ab025206c42ef85e30a7650826f5c7112711379e1ad8de582ba39126ecc98b1b771b5c8314bff8cfa11dc750463d8e821ce43878bff0bde36ec609863d1f3d36ee3a08d8b8da22fd25ffc7410e7e301c3868bff21ca22944298bf50ac6162423b84850cfa304a62ecdcf27ee397c9b24a71892a3e7a52fc2150c3d293600c813f26d510f616c86cc873f0e7c21e842694971b341fc8501266529062018a1c940b09fc94949ff864e461a1d1c0eb0745114e204845293db1d6c72449e5841a52121dac4050769277e1af8ea480fb137403e43a3861e454212bc25707460aa24edc3130599213e00e808a8f4b1e94427800e8d471a8c4e7c54122ed060e10881828f97213c3e545038a3e116c28149c5807601f6074807c85331a4c14c49c3812642b24d8c86f0db926b671384aa933b0fa420790a29333103c05281f29327264c70a84dd2055264e26a84d91c5118963128f2e93071da4392941e92fb25b44b8ca930daa2b6a4b6c6d312d71b4454549538682515a4a7c52d0591))) (q (q (ReplayFast.packedGroup 6 0x140be807300e201bc03685bd26c608ec2f882190252051c4a282450b76264c4bb90bb101a21e427e85450c55002600287731d9628f2002c773000a01ec4b1802122ae23e2002c021136a0014004891b11c24174457882f1146417c3c988c300e201bc03188ed2206418c11386070c0a3b043ec8315072d00260028155003d001603d8021000a002410c9363034b01bc0388fc91326232485692bb11c1002631180cd017e002411f8f388013001403d89b5034a0ee43c9894a800b26d40048005034a0d843c241a580e601bc2de823b0be204a43f640058012069431189b50042033405f807300e201bc03688c3047e233c75d8f351e56377c395905b213e22bc2958201105e00142184009834a26d403d80210432088c10e93631192233c82d88a51146214c82f8811001204a4a2888d30bea2102004c021119e05f426980cf019a01cc036858b0e02109c86992ab0bfa42746f9831500123f320d2c07b0042033c066806f00da41742b188a510a6162c09481db043206944649451083e3f4a0edd05d114a214c84d8477115a21e40be807300da13e4316407b804205f43b989b500de01b40ed812900f606ac1b8824511f20734476807300de261c2df88c5119e15842bc872b06a64b3482d88e704be2294888889708ee19ac340407b826604a403d439790b23b1a113c07300de01b46e385a51bed01ee31184d300e601bc11d88f900f623841cb92910be2374447b807300e225847f2407b80de01b482e8ed71bfa22bc417842f03f2039403d822683b71bec0ed415580de01b40aa41db936a1dcc0be802109a601bc03688f9035a06ac10c81db1bfa39a48da87a882ab08cc0d6402180de01b40108015030a24fc4a0858502a925060c2817d0ee6033405f806f00da433451e8a71047e25045368994928301c4037899312823d12536c0cf019a29b2866c06f00da43345384a6d8712293e2138fd282ab0554a1c493f80de01b449f8a70930f01cc038806f13263afa49fc721030a1dcc06680bf047e10342f690cd127e29b4527493f8ee624fc8668a3d130e04a410c89b521ae215c7d850cd843241344da4a6da2aa0e5a4c3c06f00da50e249fc06f00da054ca1c417d927e1dcc95c89b50432001c0be913312dd05f67e4800700e601c4217882b114e05f43a6872713f524fe037806d035a29c446c47738ee6033c06680bf00de01b42138757219a007c7458a6d130e08fc49f4a6d94da455e037806d289929b63ab90cd039927762f5863a936b47dc00f89b513ba29b48ab49b5803e4bec4da8e8a94db151439290a10be229b28fbd1f7256d4cc62f58e96a3ef15648abc06d22ad466e11a919aa21f1c5c94d8f4d85ba0fe21fbc05d26fd0f2e16c8e2107ee1c541b2821522c217e21b0c7290e5625ea09dc14d079608ec8fb813a847701b403781aa827705347a687170b2e1d6c1e58de9080a0d8409d823aa0671b1c3668321221d08ee1a593710476509a7c1c6d118712c8e61e86d516452c8661d86d5164104ee819813b091e3e0a1b0c3611e994c4e1ad835516e93cde24a90b10eb63cda980c6d71c8d493e3b78f1aa3830d54403916b2602225a7ddc02f0042402472e80b89cb71d643764bbf881e0c025c9c099238103be5c98baf08fe2ea2071cbb5249e2efa070c0e11cce03bc72d40e181c2038c7dd53118eee1bba71fcd210bee349a2eac08f012a38fa238c5d50a7611c2984cd271a2a3ddc68152e388020fca962d0590b354a169c39284a58313042aa4f83a0b23e0a958c7192537160494d52ad846617b4703529b8afe00ca94bc645041218ea27bc55909ed4a5621e853d0bf111b6194846c859b092418882cca4ef198416b86c8a4bf10049e452558b02049a8bdc09122f50a661208298a49f18045db5061a0b641849554fff827207a27c3c5790b713a767ff8e9d1f0d1b3e06585070bc2178c7dc87130d9d40261db9008a48b1c5c2ba8577276e1c0a497c92f19da1b545b6492f8da624ba920c6d30da2041a91dc25f22d52c6e16b8661163548c636b8fcea457198412e52178e5a17dc3b551ef98ae1b446204f999f3210ba8e4d1c923a9441609891049b8715c42ca844123de370a8f9cbe10da22f5a8f8c08902413ab60b983c31d5947be2319448a39f30743688c22a3872ab43688ab4a3275094019866121f546363688b90a30f03ac3fa49178d72245c98845f586b6416c8998e45114a22bc0c381fb02164cf440e882f0f8a415c8b2842d0fba024c185921701d600e42fa8226a2fb14f42855179a53642ec10c88050c7e417c9f35177a582172a47ec61311f9108e3b1875d0a66108a8b9c2cb252945760bb8126a2b752249bd515780e613f495b513da0ee11c42dd492581925094492512f84de09f401949258e8644bc49251358ae23d123c5c2190f15441688291d4a247440c88fd1790955446e95e84aaa22b11dc8af4f8d86b63e3486947e7848a493a1ccc39908410afe15f91028f8f1cb494e43a7a2ca0f841d387c70fcd43d62b486010b4d052e09e814b0065059e0818166a1c708848264fcf8e5e4c22230c20908c13f0629393528a07143428149c589ce2712268c77909a137263bb8dc88cb71cfc32d419983323f3a015c02b1f811e9e2f387a69c73023c71c420b8ae248ea0e5c20b03954386206942e9ec714ec7b150cb8806) (ReplayFast.packedGroup 6 0x418482d9133114a228c457904503f62074408882f0a5e415c1c8842d01d6270a45ac03b116926467708e0903163cfa28dc9910b2d14563698b36803f102c2cd801f0aee15d4143827500651446102818083e307c428a85110a1a398a28acfd90a3639920f8ce671fd614547ed406380c607c24f9c5ef1e06165c2ce85770aea12844f9805900c527fea2c845293fb054ca2849fb844248b481349f387ee12824f7c153201127a6106935893c717bc8608643029208cc3ca86450c7e01640928024898b13149194005800a4b124e6c005172526d6002929a933f00149424995800a464a4c9c005211926460029244930f0014897414b800a052a367c0050d9d2496002892492ff00147e2497b800a456a10bc005042d059e00281668637001418d4977800a40924b7c0052239258e0028f7e92c300147bc494b800a384a08dc0050235251600292108cbb001432e433d800a0cf2024c00500912506002913e927f00147584939800a27fa498c00528c51eee00287ba92570014990491b800a4252488c0052495242e002935e920f001474c48f9800a458a47bc0051c9123ce0028ebc91db001486548e7800a3e42470c0052551237600290e091b700147b348d9800a51c2209c0050825234e0028bbc86c700141b148cf800a5092464c005276d23160029350918700149ab4859800a42ba3f6c00523f51f9e00290da8f6300143d847a9800a452a3c9c00521210d1e00283468ef700143bd4785800a39723b9c0051f711c0e002908284f3001413c40d9800a0362019c00500651a0600290588ccb4d14665462b8da22b1a2fac0db0bf1174e2f989d28b0b43cc5f344f98daa2cea218c72121ed107e33286710f710fae3688c5a87d31b4461343d1885a10bc47183e0879743cc5f643b18442151403643979eaa1b1a1c2c40107950d8653a82150bce15cc2f185070e3e4a1c16d83ed0d8a0d84905842686c30fa46fc8a5e85370b64994843c848b001420181c3230214249ab423b88060ec49fb41cd8bd200141ff81c3039a373c0a7910e844f32dc9eb8cca83b7001494d8ecf006507364ef835f07fe070c6ff8e2126d506962018ec2833f1c6406dc00501b505360ab8f86828f00149f240cf800a09c49db865f256101c6201840f163901b686c862c80c7521c0f94007800a053ca164005800a3d4c002834b000e01b4031814c80db0014038806d07920b1a003c0cf257201c403682c3000a001c1de896f0792051c8c540cf80e201b416340cd8262476200fc01f070902fe2fb909e80f717946fc40738bce3b52037d0170e1e37a2010c4032511007e38b859a802b02a40f4400986a61cc495588bb117a4f6c4038815211e0e4a002c015000a01bc00a80070012018c95c89fb00e201cc00f4009802a001c039807100124ae44fd801f9b761aaa004c01f002a01cc03684fd0a8a00844da800911ee2a0411083eb21c901be003919f13f6018c03d4015819e033400a876f21621cf4213873b00120014003807300e201bc03d806311b225bc4f4815d1d923b743498ee4802b005400389fd00c602fa0bec35325ed02fe0668009017e08fc00f89b500e601c447c8221034901ee87483cf0489005639390fd002a0024003880710a605f403d88d913e619f434181cd20e61c4c12f918b1e8a0de4098913a82fb005423b8727001201cc036817d11b223cc27e8063092a151400f88dd2136428474988e082fb00244da80cd017e01cc0be81db00c6007c11f8221033e49420edc0072276278c0e68079081e1b549fc41cd8012001c06680bf00e601c491b823f034b3cb40cfcf470d263d5a0bec4770b0a05f403192a082fb002406680bf00de01b411f8de30b1d0556a399056802b1b4496d88a510fa1924359815508ee005433c4155800e278c03dc07300da13ea00ac6d304be0054485402583da46ac0f44009800a0f0c0028007001200941ec89fc804b001400480250012001c4b7807100da01ec4e6414784be4b3203dc0050012001c4b785d3000e27cc03d86d3120e0d0439589b50e96229440e914104be001c256899f20ae1e44471936c80f7001c039807100da1acc4fd86ab0dae391c12f826705860d044834025879a462a010c07300e20782004c005079a002415b9067029900263a980090c861c5c381814c8013002400ac3411d5d002600a854700110056010807b002a08cc00283cd029900562c2807300de01b40128015034e13ec0948477094a051c51286d512550536122807300de073474285bc828f24e42c7407b87b20012010c02100c701cc03693ec80430084037806d034e04a4031814912ed018e03180051f62215c456905d07b22652031c02100de01b44bd8e230be2069c7458129132a018c4bb86fb028e24c2031c14d0fcd008600f807300de0864010897b1c464a442f88e8b132a427c3938dd113210086002819f0432007c2cf8021132a0f440e6402180e601b482e88a5115a214c43c939712fe3c0c4f78976801324443698a38800b05f4039806309ee0084004817d000a236c46e40638042001400488dd00c60a6c0a987e680c7033400480bf047e007c010800511ba1dcc47c88e1039a41741b888a5034a207446785ef02a610340f6945103624594469400980120014765806314564174457882f136a01bc03692b30359018e0aa8ecb003e)) (q (ReplayFast.packedGroup 6 0x2ad2533d0e5115e20bc452881d1eca41342168551044622e21bec7430e4e32dc01a8ac1184631fc0668b8d0e420edc1ae8deb201201fc094814f027e09c43c2811b14ce32342fb837d0a02197c8194a6786ba1c843a180ce8ad7182435b80df196e0484618856b07722e6a2b5d11b270a21040d8856b198504861e18089258e0482304c0df054e182462a8d252576210468985f10bee36f468f460981be0a9c65b8c991a4a438c57d860907722f2a4bfc6d519d5182688d9385257621040d88d1f1a2615ae2f88608825f15c42f78e4b17ce050406d40df8d660a9c06f86d119cd037e06f86b3054e04bc87186d115b904be1538cb70d6604ba20fcdbd20be38d2097c6d118e9037e15380df025e01741e186b3083e343c2b58cfd28ee18649e18d1a8ad71acc687905d114a214c96b8ce6883f037c097805d083d12966a8897e883f1acc15392bb07571b4466d405d8786022496380350e86430c9708e27184e42e443b84bf00ba1292097ccb701be0f0c04492c702420a9c35989290756107c87288a5115e2074417812f18a2299c687904d10823d942a8842d20c607ec302826706264522097c6b3025e4aec625441f8e4a32dc06f83c301124b1c09086b3054e0ee45e38bbb22da17ec45d88bd10a6217459c8bb10292190c0d7940b20710eae3928cb701be0f0c04492c702421acc1538c89184a02241e183b9171e107c640871f02924cd432181ab035e125c38787170aee02bca0583aa824302241e180350e8605cc090940b1b2e16ec26188e081bf0a9c35986b9196e319c66380df21c62b4206fc2a70d721acc4fc8cc7196e319c49480df0eb64aec65f8dc3196a15ac826884120c603ac18786d3043a17f48a340df8d721acc15390630da61b5c06f8b3c90b71a3442d43fd87fa10449dd4cb98da62a5265bceab196e0d2c3bb86f5006a0ef41a5877702ce102422a4cb7877a32c62049166995f4cac68c49358af224d2228c22b08a1096e12d86ca995b4efc5e24c639a223a4427f4c6181824e42617c419082e309a616c71f0ae61c62613c5570ab603625f5c41b083a03625f4c61f041e178a5f3d2390b2d2ef61a689cc972f1c942fb90a097271d6c3774b8186521bba453c55d0de91d2610584a12269184e30986170e911e0e8718aec8e832bd40668c4e854f0a9c3a084b88ad710b4414882b10a6229c3388f6a8547085406c412f8ce63d92095d04d04364174457882f1146417c45288070e5247648b59103085a0a8c097812b04c618143b483a30ad61e0a334d2b324790a8e8b586691d89095e3388ea0815f00d4151829f04ae00cc24780af09f5011e2fd8046967319c484d47e98bde1c5c46784970fd1107e1aa8563083d2c769579113179604a480447878c021ca482f90ab24de1a3487a4689858e0ca4216923f2205193e8de916a8b57070492a41638ac61c9c344864f0c9a16ac2d38787040242240b14acda576321a565c5fb04792b26200948a957736f4661465d83624eb22bdc57b0cb90f5e1e983d694571b5c40c47db861e45223c0c1870fb51c8e1af8dd91c4206fc2fa46658dae097c723458d8aca16343f945c782b219922dbc6df1d55131e3ba90fe82b305648ee81590f0228ac58e816d20c61b5c1ad8e4502ae41142f890e51146417c2db84c70bd2235c83f85bd20ee1b1a263d04521ca228c395835b1c8a17c482f87770b8e2aec2638ac9286632bc56586d3019a2ce43918b96959332c45668cc1030e444a55dd0630dae41142f890e5115a21e4451905f0e561ddc2e384c7157633046588acd255e10c45cc4abba8661b4c3168b390a8a46c22e3c72b0b8e2aec8b68ac9172a03346564abb959a379c65d45b7998a16dca198abb19852c760ac8781145605b461790e51146417c42092bb286617c46168abb185528ae3c08a2b02b12aee2f484c79e7a15e4263942894572fac42092bb0be217dc5f38be90bd23cf42bc942902da131a3c0c15909a350d43bb85ed04721344322855d069628ac3b98eaa8b6f2b3c6f38cbc83270d2c5154159963a05642db81930f02318c8729045114617dc52f8c6091af32e42fb860119751e061ad85ef20b641343c08e45114a08640c390e3100e207446b83e3081a054c9d24799a65e2b3a0c9cb1d0b6e0d6c0ac85ef0e561dd44f18b931576379c62f857122d2395c89a8b8102521e640c94b938bde1dd4822878b20991e661bb85f10f3220120accb1d0e5616dc5c9815918c641143a692bb0be217dc4528c5f18c220742f489bf1e7905660ac8bbd196118262f48f3c82b30d6c395905b208a41848268e450f02229429781fb030e438c6f38159103a444c30483e2977b438c3c04b938b6e108458e8b9307d62ef40c2878186b6416c8229061209a391445288af0a5e2074417905707c610b41858780977b18dc9bb4b938bda1dd43958cb318ca18dc5cd80cd159e08cc31f85f1057e448c9cf9243025206c417892ad167516de1f48c30898f51742de85b7098e287a58ecbed0da22f92540c5ed0ec929b60ae835b14da42da52fd05f1116297c8694a6d9026386c40e8a5f8be245940d88a74947b45cc2a8478181d61e0251cc2191c0d146e29381530bde146a515c7790472114a1ebc77923d50e9e1ad87250e9a476c72288a5114604c440e881107ae0e9c8384a2588d616f24e1c35b0e4a) (q (ReplayFast.packedGroup 6 0x52c6f440e18082129c070419981120f0c16440e18082063c23d82a7006a23dc0178019035616b40708ed3022a05d415f84f91e3a06640f442bf8ab64694a0240e18b5a0a9c01a8041263e063c47b802f0032258426286530a8e0afca218d510c12151ca21931f022e16d493584fd05be0aec15c8f1d1dae3ea47f28f111cd23ef47fa80e100ce14840fe82e48b6b155c83590230be2187c11e80d30dae16d215fc03511da107420d8c27057e021c15c80490de118262d5850b01ae1b842dac2df14f513e673d84fd018a503c4e784f88b5b01040c7803511ee15ae38e865323fd13e637680a913d906ae020818f006a23dc04483c302d604e40d544c58d06471c15d867d0d06471c386935c894b31ac36a8b2888f700d4218c3bd075f0d2c8858c2f19610afe01a8e7b09fa0314252420b8fda1eec33e418f808204ae3a38f9e819f1d0c81e405d9bfa3a6c0c68f38806f524c4ab8167006d010602e8775006a0104105805d00821c7c1cd82a7196e0174020871f025627bc06785eb031e1adc5cd8b3b043e3864618421fa1ca22bc41788a5103a3d949a6842c843713e4653418f92fe2daa095c05d00821c7c3ba8cb7054e00d44f780cd031e04ac105c559032b277418d933082571acc49486b913f2319c65f8ad1173a04aca3c8c32831f017402080cd13de1ae4359871f0eea0a9c01a87430ae2082c72b913511fa04a40a08195261e15644ee9331091e17c43088219046e1fa4469899312de0a7c37882c30dae1dcc03a83b302ae49bc65c88bd0f9e063a0cace57025244d42b887430e922e7423184690b6a4cb42f882bf186503362f5871f0eea052411989e30f2a1914201879f285607ca020c041019a01743a9930f02c601742f68775086225c40ca930b03531b545874195a6162ea20b1cb510daa33420a3cb31025f1b5463940df825219a2066c05d00824c3c920404180ba1dd406680410e4a037c35b8cb3197a17b421885630d6e27c44fa82a7196e033c1c48b9b20ba228c45790ab0f0e20bc661930b0df604a4099812d0cd2058c7628c3081bf010415380cd19923404689905d114a214c9ba8cea8083033402e80350e8604bc35b8cb301be1c841db835d201210347dd8129028e3d040208cc281bf1adc02e8b9b26161bec06f8ace825f1d0c15380cd00ba00d46808725025e1c841db835d077210347dd807f15f6232458e8d1f00834874020412f97964c2c37d8afb01bf04a41e18173046606a2067cc990d6e3192066c6b9054e1acc057c6d11951017665b803501be182435b805d019a324c66289ef178a02bc57a80cf1a1a417445288a3115e20743c3882f1a3215cc3258c4f1eca41342168551043e22e2067c5ef0ae20652057ccb701be0334649805d0c121adc662871f054e0f0c861808902924cd432194770356125c2bb8d19015e4cac34440cd80ba182406f8035019e0ebc066812f043503361d7805d01be00d4066812f825e4cb220fc34109590ebe067805d01be0ebc20f8783098a27bc23d44c58bf6417453388ad21da2ad220fc3af00ba182435b80df006a167c2b885ef083e0656725819517ce0504247899488f7438c54f441fa1c61e621d7c0cf00ba182439380df196e308c1d78c87083e27bc5c6441f8bf62b04393835521ca2b2c45288a30d1a274c40390ab211e16b21d7c5ef1c9604a40a991d91719033e02e90c30786037ca3b8619257e3fe202ec6090d6e037c65b803500ba033c6628cfb1a1a0ebc82e88a320be1e1c68c841f06ca290c010864b083610742c09103184e17c40e68c62883f17a4393874110822f142f883b706ba402403f9023029e09c40ed43af81be01740678d0d0c121adc6628cb719261c9c01a83c301124b1c1d7905d0c82228c4578d1920be20bc010841d0ed210b46139282875f037c0678cfb00ba34342b186090e4e313c1dc8bc520ba0d5483188a30d0e1e32090c6d519c9033e06f860900ba033c090821b8e4e1e0c23d88bd22d9048665b8ac118fe321c2628b8d201204a47bb40cf819e037c02e86090242086c1bed2bb19e9086e1e186090e4e1adc06f83b906fa1c9c37d874d025222bc4178669257e2102090c3c30e4e1adc65b8c6518fe086c64340cf81be182402e80cf02420ebc1dc8bae875f0f0c30487270d6e037c1dc837d97362ee410dc0890bf6158c86f8f771f3604a40ab925a82ef1b5466c412194ce311462485fb0ac6216c56540cf80ba037c066ccb71599017630486b701be00d406680cf198a017457a812104362f12090d30b19f5033e0678121019a182439380df196e00d40bb821b153e088484f85f10bee36f45e0421b86ca1c841db825328a20a0413887850cbe267a0bbc3650e9a22bc417817721a22b920bbd30b0df604a4521802315e1033e09080cd06ca1d0c30487270d6e037c65b803518ca31fc10d8b8d0e420edc12983ff050209c49c2899f191a033c1b28743006a00bc0e48177126224941fc83af083a309c36092e684372b04957874d191a107c4514121819a182435b80df00ba21042f885f7157503362cf86090e4e1adc06f8cb706fa313c5308a651926331467d812115ea0334826884120c62f1410d821f0db61b6441a900902523d021bec60901be15ac01a837d1672438c54f83b706ba402403f814f04e21e1408d865f21592ce65338c452616) (ReplayFast.packedGroup 6 0x1c8436f92010cb251ac1588b931bf248a416e82ad0de214c44ef898b03be0d7c0e68e55029e3d8c2bd846b1a16228403f901c80db0884036429d809e0ffc39086df24021964a3582b1172637e491482dd055a277c3788545056a0d7c0ef81cd1caa053c835857b243611ac392815f2242235c850414f86be0ffc778804f03be0dfc0a7813f000e036c14e41cd86be0ffc0e187cf039909c64ef828104e20d7c1ff8ef103be232447681bf27e63cc405489e4866f0d7c0ef827b05b212b419b89f4853b065c16e829d0b150846a2e8f3104220fd22c5c3f3084e0fcc10683f88aff102c18444758a861882239d0870145119e3f591a30dd90d8e1b189ee8853287c61d80310851021615c8084809f10340274423a2fe0ae4453436386c6380c26f900086c7139426b8e04855f108c267404f8e422ecc02742538da22bf203fd3f3276602a4953404f8e423224778835f04a651441b18281027e197c0278b6b0d8e0b6c90d807f055e10164598744855f32241af8ef106c63d44a2884050cbe013c36382831ec6289203fc46b03be4ba403f938f149d0a0e0e185e90afe14242f1408781ae4b0a027c8b319120d7c7a782531de2013ca2886df0dc6021c02481bb07f21b0c37081ff040e0d8c09f812905020a0c4fe8721015207bc3ad82af08c6119c3c18c4a855f1b8c32f82af0dd2253c27984750ac2162a157c7990de9021e043834d129d013e4598c8906be077c4fe82531de20a0ca288f51080a1b8436b849d1fa64fcc49c804f0abe138c538906315a50aae347868d1f1501fe23284730d564b04353807f055e0aac3524ca7a34a22840f94c8983be4e62490c7310ed2248445e4c678d6e1ae48308c168b17058c2c58857115a439449748cba242086a032c0650435058e0b186d10da62cfa10dc8cb043531462848474989f313c6288d0298c71b7c19144298cbe10a2628c47f090633b2627c48109063352042c085284d312e06d86df283130ee2659223143e035c12d4c33a452196490086df1ebd25b6110896c89b73f547e684db1fa110a6a1886c6880b517470883f487934ffc57e43838696419a0efc4050792077c1da838328a21c543bb87f722ce08ac3f88428985f021c1634c25a896177a352c2c70d4a13ea0f2c50703c90e1e36a8cee809f45fc045804f070d077e0ef93ea977733ec23f8ce4976312042418cce8af73b342bd41678eee059a3d5d44909961eac2dc49cf9d66273c7174b9d973a37522bdc6591b9615ec01947ab81aa1eaa563cef71dd2374a271cac7176213842718e2e976338a4272904892931ddc4a485ed0eee4fac1a58235284d2e7677c84e31dd500de01b8f60971f2e3c34786931fd12e3e7c0868d1f112dae36486cb013a036a5b3cf571c5e062c77e4ac7a06240ac2738e14806f3f8401b4a8995121b5456348cf919e2d9c27384e11be92d9e70084e31fbd2d4668a86011a412cf67f18b3d24ea37ea59ed25709aa37d2467cff71bf613947ed47df8bd21e823ddc7bb119e43ea2d7cc370be630ea27bc5eb1e8a1dd42ac81eb09ee4a5c2d7479582921e5204bc09b012e1f7a4a5c7531f3d1f7e3ef83048cab11741a3928d01b105860b0839281c31954070427584ea252a4f1c75d0806278a3cac2330bda103c0f980a70c8648243ca4b398da231aa58ec2cb20ad2b460a881410f75163e8ea858f08fe3382344d03b0d11017602e8e6127d106e60c0901307760304102801480bb4fa40c083bb040a017208fc17f0302047c0dc4abb87b63fea533c7bb0cfd1c8e778872282b31d1c0ac41cda3da0732526c407233524ae39790f4834b17a40d2429b88020a6a230c0c51255040e08184608bab02442ea4433822610ca41ecf050d91147e28f883c91e7523c47944dd8e76410a0b2c0e71e7504460888164842f15e410b407d89ba01f2521c40d149924ae065892a92174d5448549f98e3e17ac3cfc7750f3d27d620089f491274084075830f0a5e090444949f5888a4c5a4f7d00f1c1a136480349dd8ef607b24e9c483090230d24e7c1891df9267e3408de8932b05242f78e0692ff1d74180493183863cc217fc2ff1fdd0f5e0bf83bb0aee37a20d6c1ad1262060a19fc407067e0f5a4b0c7290e5630224a2c49522bd24c60d781150359200e1868802924b08348b046a98d561aa435793f491fb23f4469491184de1a049ea8141130e23f6247891091bb4afc65741ff9be207fc0dd82db01b1216e8b592ef17a91fa620780a71d491f3e72f8f308f330ae427f428d851a0a0c46e41958ab21dd40ca47878be225123c2c60f12dd0d8e1b1828104e21e121b1c40d00fe0e1c0a783628f0b1034003836307051e0e10a82110b79059e5c991a90dea059c22a4741a71e23e2344c8dd0cfe1c5414646878caa234a325c40f21cd18466e28ae91c59182636b8b80824304845b345b58e4a1da22d6d023029516ae40288112139148682d88af105e41842979133085a13f60fd914889f31cac1a991de898b42eca238187226511ee10f8b1687533a1c32a931f11a50b9620787a08593309c37a42bf881e4b420d5c05700b607ca0c7c8a10de905ae0b581390b5505d62f68779214902e614180b882974c7c142803281c31a040a54041808203840c79067069a1564191803511ee1dd42a386e100920adc1558175075224e410a92068297)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x105e2fd85631f9e4f7c45d88bf10a621e49308fb085db05244f1823305d9104645288a310c6417c2d443c18f8220ec2d2852b089a3a9a1d7d21b0a150cd626784cd018a213a021c04307820ef41d740438862010a073c75b237500b60168019051d010e20493bb0832105c20483bd0eee0d2c3fb834901b2010c6fe9225287e48d420840439f7a1ddc6cc842b01ce104417090bd066a127404092df0ffe3f747348fed116e010a208c7770822096a58dc04110312be612483110fe915fe24a857f0cf92b4e2fb90c923a915f61b4857c95a3309c22a43af875e3e7a360c6c10d8650da538cb8d04422a7a535c5f71985115602486ec889f23048b6429f881e4df212dc29f081211542278235082e096a531c3650682497c28e8e2105b2029420e8337130f197c0df80db130e029c1834895861a225212dc0d900924b7c12d459988a223f2137c36704dd0fde2f7815107ee1662228c15120590a7e204841908a109661b3829f04a2096491543c982a20f22527c48317410cce03981510282036c1994a4b86ca1472515c5e7145509be1378b1a945715cc612417b82f61daa512c05b051d046e0b9874325c204e40a28033023612fc2dd419786ca065a340c2d703b515f62be915c879f4cd4a3b8643092e1c4c1e7868080c7029c0314083890612046354061814e09f4041849702a201824fec019038204e49b549f5900e207448549f3837e0fe20edc5e92046076a4f7c9b713bf36eca4949b7a48226da4eec1152725242e3f98cf3095523b648588ec848b17bc0e1824502a20fdc03949cf85b20d0a4dbca2b1d5526ce807869b1f25261616c858a92170b7448545a9a4b216a48fe49758dbe524a4b6c50123f9182645188af20be20bc3b48609085921de613887692c742cc96d4953a1f212b24a7c5c120ed235e40988070ce64bba3c0c0eb0f01233614991b29193034c18f833691630d2c1e991f4914f013c3fe483f890649ca3fec6d30da22c1a3f5c3c323e11a26144868888b3116479b46a9a7f61aa23e7c04f24e110ce03384328bc317b44ee43ef881e27ca1b0c3ef06c1147e22d851e83b717840ed47bb8e5e298a367c0c50d9d1e9e21e92950a151e6692c92f3172d1a963bb8a408c6f2c3c310c6d5175113de98e84f68c1b2ec45dd45e1813202742f045e38bc61b4c9e745af8c1a141c3d345a98dae20fa0cbc29f032d163e32986cd1dea29ea2bfc71315a21662067c5710926033c24dc49b09261eea031c5ef00320544031449989321244476457b8bd24052293c2dd11a5146e18888b08a271b44260c6d31625112e58b86d517ed102e2f285de817b02f45ad43ff8402112a1e7c2d710790bfe6ff936a84eb17a40e08a42803f149c0a9801f092e123c13a80328423015c17f41778e560d6c4ba40bd8da605da05cd3fd1cf501fe05e808a809f1034108807f009e37ac05c83ce844f313c11343cfa1e624ba199c33300650f367ac86ec8793125c03943b78d921b2c32f850a86ff16bc61c407f80fe01041088ffa866f01243644333936a314217dd2b505f6177a14ec0330a12258a146cb6b0136036c52580328503474c260427b8b924144138c56519e908461db807e83bf1b4458f414f86b6391203fcfad0c6e053c4a982cb05c2013c1e781df00fe0f34108827118a630545358c9715f229bc398905706b6465440f8823103a20544608829292e0e4c86992ab085e0c540ad852f229109c60ef807f029e254c165821104e20b84420906321ca14bc45288af103a20bc217842d01d60c3c19987fd04f61a441f2898522f509ee5e989b3136e1482138cc210d222f7a108c04f079e01fc108814f12a60b2c1a0827b0afe0b4c20591c503be0f3413880a523de0f24110842f1052209c416881d20be21e482b916d1e2e304410b8c0a84e3326c3688c768423053c4a982cb04f6102c02781df00fe0f3410882e11082418c87285fd114a22bc40e882f085e10b41108223061e0ccc3fe91c321ce0f94466917a84234394452881d23e6415c8e7414f809e0f3c0a7892e83ff1b7c32c936e829f013c0ef83cd029e13ec0e687250e9a22bc417896d085d053e392874d115e20bc0a3842f029e04820e6c6d10da62d120a7c22112e101fe19b835f1de20a3428d804f079e24bc6dd807f0e420ffc5d9804f079a077c9d8814f06fe0a0415b80a917261bbc2d489ec829f077c0e6872107fe2ecc03f93b10e4a1d34457882f1146417c45288531de2277c72a8129027e053c05480db16d61b1c16d850501b207fc0dd87e703de2e4c194857b085a440c64985f7191901fe02781df07fe01fc0e6835f079a09c436b86e30b161b0c14e812913be0aec108849d0436058c9209174842312741ff835f0422086c6339047139e144c818429d8e4a1d3445288530af6086c2c7816284e31c841ff8bb3009e0a741bf8281056e09c45c986f10cbe329c29886c6853b1c841ff8bb303be073403f804f079a0d7c1088ef1079e277c72a813f029e036c363829d0e8a486a2f1cf2f19c115ee0b186d10da647545a144fb8da21b4c593446f943e1e9ca24846f2021130606d8c2c853b3d8c50f85bc80ff013c90086df24520b6c03f84fb13be053c2608465053913ee1af83ff1de20adc1568b930de21aac61384c11eb2397c96e88c8853b1aac15a84fa80ff0a7402783cf07fe) (ReplayFast.packedGroup 6 0x1dbc35f867f2332017c04e813901524ddc3ad914313fa052a054c67f0dea1d6c1448a4304f1017e09c802502061bc435f867f0cfa017c94f853d0dea1d6c8cc80fd013a1c7446c81150bbe3184a0681ef094e02a209cc02502061bc494f86bf01fa18c404e9023029619fa081c547020603f4318929f013a16b208bcb250daa3102084c5fb1dc5040e329867f253e0274084875d0ec6040c08b410982121b9c3ef4109a53e042208bc5df022b16040a541098ca6154c364805f11861eba081c5d90a8e009437686bf0d86027433e84650206185c10992290636084438e814b056e07a45cf84050231040e29d809d12dd03f6012809d0eea1bd437691850a7a1afc33e867f2442017c07e85e50bb22ef443840fd8f0a102c13989b480b71ebc37740258aa6151c012827300be14c40ed9220804b00940688f9e804b00942a38653013a156c6138049066e480c00340258a62154c91085d90a8e017c07e865308e21c7433182090426183c30b938f09ea016c08186df0dca1e848d58109004a1d1c269901f1cde10dc704402580be1d14128893f02320092084c109055a3f4a084c3890f91040e06985530a8e017c23286530d92393446191430969016e2a386530e3a1ba437586c905fa001a028c50d0a9e116c245401183e607bc08b8e90800b198c3a38005006a010435c86592452004425c82551c9e30b402885c708060fb412240518ae61662008c663000a1b7c3a3804113de480491485ef0e1e31740a98151028205241ed8011051a4c9c12782550d560fec16240118dbe31740a89201245241dc02886aa800b0a9c002804f0cb227bc90086df0e8e2aec861908715c61a9a002c04f0cb24d1c4f786df240248a463181ff00220b7416c89ef0e8e19642f7805b0d4e1554387815f08a2190c448852703720f6c30c848f1db63f9c7fe8005176a1694094920d010b1b445f8405b88d641dc1e485268023013c36f9201245219642f787470022016c25c86ab0d521c3c27886f10c861ebc1ed82c480b7125c028c25510b100460278747266a2aea003c0070862014402f80651f0a001c218805b00ae00440d2824f00ca0b6c081801d00a2017c042876f25f6063c90091c68207026c3bb810303d23fc40dd833d184e1b8437641038eee08ac11a8ad0810b001c218805b00ae004416d840300a2017c032809b010a1d6c4f681391bfd021600882db000e10c402d805700ca026c081801105b6019404d8109022a0212084c22f047d02160278219000e10c402d80570022069400e818f240206d416d805100be019412f809b0a5a1c9408482c706520d3411f940f010a27343a6895d114a0d4438a88070d8e1ba40f8918306ea2e0a11fc8e1045208de2ab8454836b001c4974115800e004408a836505b6100c218805100be019404d940f010a0fd409cc203184e13fa042c0070862015c02d8065013602144f287930eb60b2208ac01105b6001c218805b00ae019404d81028213013c1ed822910ed040e4f681e90376309c164834d08a90046003843100a21ebc18e82c7089a1d6c003843100b61d746ff876f03621ebc12782df06421bc42a280d30eea030c3bb805713da08fc10c82cb0786004409083e5232e18b2008c92f239e2c8c920936d0a25001e38e80070eea51e4226400780ca1c7433184d3049e026c2a9865309221fb40848007248e156c2ab84ef09ea040c1ee840305b612640df8c270a461f9c5f5878303ea279410a81ef0232408c3ad818f00221ba46f64011a3ca1d142968747022a1af481f8e831c5e412c7ce8efd16ce004208ac88511061f4c0da8f011e323c9475c8ddd0781040e003924700ca026c12785530fda017c2bf844d28861d6c3ae877720d6076c13a89fd02063472003c0650aa6093c04d800709321ebc36086f0800f019404d824f0aa61fb4248825f063e3fc4851899d02721b5c36f86e1046e1d6c2f486f51bde0ca415c82110f2607a47ff8007022a4b3c15b8f3317d622cc1b1842d104e417c4c1436386c629548318c9086c72a6455192cd158908de2a987ed00be194c38e8765250e0bfc2598119046e030410393ca846f4584024839f074a30ba09cc6ed0de21d6c3bb821105fe07bc09c82071f4102161278ff1133a0bfa032c0650bda1dd422684030f4210c400e805b00ae06ac0d28237045a1dd404d8df9031e012431a4065849e019416f80c301ae157c9354065810a3e7c027824f08620e045129037003a0144032875b06c504860e6812086c7026c1b180c501aa11548db88ca86c706940c792010996232a032c24f009e10c4028801d0702100c0d58363079a1b7c9118064879b093c2188051009e1bc415b8381119e086a1b1c04f0702228429988ca831f1b0c1e6408586c61c6c3b7844d0aa651e40c782b9010a13220c7c04f0ede0d8c226871b05b62904739865326323c8c900852d0aa63ad462386e1093e118c84c80d128f23ed404d818f249234420c7c76f099e41e415b92fb0dea063c0bf938f11f21842267c75107b22384163821118d1063e3b7924911664bec0dc8a89056e063c6e243638ede1c6c226840315020d8a226c24f05be1ebc96a4363889a43cc218805700b6014402f801d0ede0b6c0d2938f1eb2480414b907907aa109c1b1821a889b1dbc37a82b7116510c6127804f051d106671087150879)) (q (ReplayFast.packedGroup 6 0xb1c267804121e62f22267c2c7099e32b427f8bc9096a140e13f924e89ff12d435982d90a05133e5c5848b099e13fa281c2bf178913fe5ba92ab117a205445d881d20ae1cd425a82e12682525c9ee80eb1199133e245931317162dd439a82c7096a25544ac86d90db61a3c11f82e1292e3e6440a81fb1056452421642c7971612d417089550e5a0b1c5e49171114a228c457881d20be204441784cf16ea4aac86986d70db217c427f848b085e10b482b949703f603ac57c44ff896a0b6456485f9010e1c4c6e783b6899f0b1c5e49171115e20bc451905f0e5a2e2c25a82e112aa256458d91030efa10b436c86db09f90b1e87984cf0ede1d445cc8bb7095e2dd434282c724922a72267d249099e116465644cf85724bec5db84b50862158c207937d01c64f048798b74899b10044c244cb8da22f12264cda11f3d12d65d386d51619096e3bb825a877b15c42cc42d188020ce4168425b877a0d2c12d44999332293409481b11359122e5ff854704fe2c82239c3bd006d0cd60209170858f06140ae82c71fce0cd49f891a3119d11c68b68ad488b71b445564455809e0ae217bd08126450ae654d82b9153e151c36a82f68637151497642f784fe2a12151d4610cfd06ce18d80dc81fb1cb49a0403f8bda1dd42a3871d0eca00fca3c8a76807f00fc3ba86ef23d21bd42ae80490ca61fc433e906701fa06cc74782a3041a36fa01fc65323d20bdc01f83230cfa156401286e11dea1e4c2f28871069a1dca01fc2f70ca647a43ba85470cfa03f40d985eb00f200fc53d86e10dd21e4c32242f78ca6151c36682f7000e151a02dc05b14f50eee5c78e9c823f0eec9c5811e88a318546de4011a44a0042226c22314d218b221bc5c50a06189a208c653087a09dc145945f0a1200ca147c56508210076018801d051d10c621b8cfb0862129c5a741a599fe069463e804124260cf40fd8b1b22e222bc417842d146210c42978a350fb506960d283fd188506962188b4f034a25d467e41a599fe1c9c020874b114a113440e880708622d3c1aa916b04be0692226c04f175910de3688cce88631b54667440d881a383a205cbe90c310ed61a985ab21750e1e56d8adf0d662b7218fc1c305b20c7a1c0c04f175d0cf602089268643103c1848301014e1a0218fc38520510b96190838116de0b940038547063d0b961c08b6f05ca3d0c18f42e586e20ed462c833d03860e1c5b7838505c910161b28eac87f70ca41658bbe876b0c841fd916b100e0ed21fdc40507f50ed641483b4880b097c202832905960b8c5df8b6e880b0cf464e842d0c9e20a440e855105d62dbc1c0ccef0da20e021dac3b507f7501c12f8cef0da2151c69543b5867a3274216832906e20b2c1738b6f081e0c0491d8cef067a32745e78805100e222c4148551085a0b9c3688b6f0703129c69542e5979e0b94694833d193a17a41c08d17076a101453a8c5907f63412202c2d920510fee4d48115025228e21dac1b10386316488f916c870317a419e8c9d12523cf46de81b118b228cc8ac84ab06aa088c10e8221103e208c40e8aff102a23044149127085a306c715909d0bfa48ba172c7750bda0b941c043638e3e0e6a19ec33d18b20ed41b18a8307db255ca498537079b273c20943b59d560ed41b183450eee0cf462c82d90dc623ca1dac95706c50b4616883048393072414e433d86420e04541833d1a0a0e962bf8f9e867b0e0438e833d1a460e7e3bb8a16867b0cf460d8381073e34a4a1988bb103a218c82b928b05961404197439f87020e7c4a58afe873f0e041b18131222a16321c0d3051a5505d638e817486c70e1c5b743618b6250ca19ec33d04620efc20487f6867b0c843bb833d07fa31643f9880d10ae47746828aff08124dcc9298d23096e1c742eb8d2a867b04a41da92a523ba3412190c04f179d0c7e3698d2a85fb261428e83270e450b7e2fd88a91f9d0b3e06a839b0abd0a8e29a82a282ff134c19a93f1099a468c017817f158d0b1e0c284d3058e0cd49f884cd234600bc0bf8b9c858f0614776851107e239847a48ea9031a387a15cc6d115350a3683280310d450a262e0861884f30ef478a4275800e19fa139d34d0f21095685f87f2849f057485b8e1b102a17c441592b30c7d09162b48601059d08fe39883912826434a11ac3532735084611090dc838f15c439d93a327aa124c3d580a082bf201c42981c6822b46748b64103822a040c62f815f197a3e7c0c7815f197a040c62f81f38e3a10243bb84b703e3151c2a980070b1d071e1bb87012629040e0af8cbd13d607c461581030dae3e7c6f686530ede4bb42a980d10dde14c4835896f1e46071c53a410382be32f47cf81031c8e1612081c1f11856040c468825f26820ca425682f1166d07c608188d106aa07c494e876904be22ec460881d105e0f8421682cb06520b8c5df8b3683e3057c65e86d70ca629ec16592ff280d07be417864a836b1acc90992a30da62064493879101d607ec5a341a59c1619420c7c3d5006d057e3688ca08273107c3328f70822b013c5ca41038dbe19649009229210e040c975920520d63c8c0128a0506c230ca081c1030cb232f415385c70bf21452081c65908e64a3a03fc01700fd017e880906b0c750096012929f00be142c2a985470a7a163c37880a985ee001a02fc0250206442c378929f0dea) (ReplayFast.packedGroup 6 0x95c6668cdb17e2013c4c58ba3067230da12bc6d3020e1acc22082571316334a220d05d1146417c4528853100e133c3388673213645ac21ec04f1741038e368804f06261d3c457882f0da6228c82f843d01c61104229c4b522da2e8a220c9ef063e1d3c457882f06fe45045f8864117e50dfe12f895281c71c9440c89270efa10b436b85f1043203ac194927703b60dfc071940311724a8a21ecb4522da2d021d3c1b10a021062189c6d113de1b4c1d38c71164e2f5c16b8c6b21ca228c82f83f7183a434ca1985ff0626013c5c14313a1ca228c40888a5103a0ce42a88f6523c220648388249062619b4333810f15d50fde18f802318dd0e9e1d386d303fe0fda21dc81d292e415c22688cd08590fde1af83bda1ca228c82f83bd17f21acc1eb921717e50f5e87288af105e2064420842f085a0f2e36b85f104320ca41e4d27703b50ef683086d724ee4394451905f21a617fc2f888ad10f2243ca1988af105e44cc226842d04320ca418781db141a282c8a341db881e17a419081ab03b50d7e0838b1322e22294420881d0be217dc5a185e90af2373c79e89bf163d0bf61af82fc874f07fc1c2c6d3141e284c67386b325b6249c40c88af0a5e1b6c417842d09fa484a1b7c6b9107d0d261e4828303860e9c17bc8c507f10b5620185730506070c44883f711890aa61c28072845723140cf417f88121ddc1a487f704560d2ca1a80492621054e1eb817f1dd9033e28a84b48133385c2b88d3b081e0b5c861809907ee054c0a080cf013a3e7c05883db081e025c9cc80db087a0b52067d3a3218617bc725809d0ae21cec050846302823d4c867840f01320fdc16b871f08a61dc421d82d513260bdc94980ce81330d0470b8141077a074c0a890c305ae02742078441060a0c2450e87750ede3e7c1ed82a9127e0264019846b05b214242e3911901824e3ca328b3c8553385c0a981d3081e05440a08099088200cc18283bd013a3fcc50e876f05ae430c7cf83db05b2036c16992010d8e0dbc2e382a90dca4fbc06091190796136a1dec5ef0e3e37243bb8345250e0ef221ec4650879114e20782d70f421372061c0c301820b22220d18906110ef6a4389fe85af4e8c24a804f081e025c38f85ef077a0b5c93b86e306ce12cc9e9821687431b446904367806219841b34369813614aa1b3c2d70a550b5601988c505a902c63bb90bc813b15c4027845306ce0da470b85270162027446d803308d6110491340b188a61c541b383691c2e149c3a185710d9a026c019852d0936164c231848f016216ec1d08fd28a5b430c027845306d2385c2938571244d149e70b80550a4d14ae364917d0d99149e2078ea488a7385c3a181410682103c2b8871f238a05440cf41e38456114a073c1e301cd0fd620983f48a3b0ae412a805a89c718bc9f884e28a2b1fcc2454511809e12d2286c03d100513363b792d888b745ac245405b851e116c02d8ab48923419c2ac875727b20af405c80dc80b743cc02782b91542151c12f828f0ede4c0402d43db809e0f6a147c28f1562124426688a320be470c01f84cfa2da122a248c28f15622ae42488ab50d661ae455b80d118c64aec24544919572151c12f8490851f2ae422d8ab50a8e097c147849180822a8402792cd05710a3e147845b1f3e2ad2147c4cd1146417c22d8ab515721c7439288d5007e122c3298da10aa60a8c5578491051e2acc46c91e7099e37b43bb8421004913368b88ab888df51a44b540d18c5603420e3d213085a238c95140cf88b24e8c06781c6870b100c2f785731b9e070c1c29380888b088408a4423a39242ea1f6c72b1d19018e2078062832f19840cb43d586d241b2064c0c91191007e2f7801e866f4d1c19b43cb8e3e11ba0fec1fd22590efe1df8e24874f026c29340cf892a033a19cc6b3074d0b463ba8422859f103c32a41618e6e058212dc1430e024f020e4c72f0ac645b47b488bb0cd63b7a068c11d1f3e019698f8eb50a8e129c068855300ca076c2c7416782523f1a09cc71f28f1047610d811d18ca059c61889f7068a497c09c870b0e2a10f42fc86e312ae03e4167894082730fb428e411d84b6059c61889f7085604e4665898b05b20f2c66292bb02060f542668e21088a030c06b86e306720b4419b9277095a015c389870d0cbe17d40e4811d28d90f560b38c3104b62fb438a835f0bf22e6c36b86331c8d0f2e215839b04e70b6438593b5099904e612d8bed02ce30c402781391735096e87981671862143466541678a22096c1e5825b0e3627dc1398c6508120d2c1ea81670fdd09ce398835513e214543b490d30a5e09cc40288071022222c41483930722415c1f1842d085e07f4124830d05ce461a139c25b0a2a09cc56790d321764e9c0948cb30bde392c081860114da330a28ac38907ba22ec4608807103a20bc42d9057085a097c0aa851484e7434c2f88f6d198a45b497d810284b7332c39283dd0b8e01043a588a5103a500c12f89f704e6319412d865105961542139cccb0e4a0f742e380410e9622bc41788a5103a500c12f92a3085a09cc28ac2cb06522efc59d4511809e2e6a286c0410802206419e86d70a1a33145d987070bf114362f892bb14d636f408144ff903a28f2267c05b0a8d12d62658bc9058e12d425389ef1789132e163818f09690b1e5d384b5058e2f1c50284ca858f))) (q (q (ReplayFast.packedGroup 6 0x467c49491a51c6e390c3478e40819302440498f08816f02dc04780951cfa048c064829f016e05dc06b80d50a7210940d981cb022105de09180c9053e02dc0bb873b0e7a1ce42108d510366072c0c941b3816e02440478e3c82ef048c064829f016e1c6c83b850b075e00bc0bb81cb28b204460888193811e39c47358e330b4a29242fb8a4482ef032405b8091011e38f41cc8e3a82470a7c05b90850246035410782130baa44f430c4123853e032405b81230a761872091d0850e36175409181250e32187404780950a8614fc32c8e811cee24a43468e7e82eb0f1473240c9816e032404682d9252a261c71c40c9811a497c16c8e3903760d1a05bc0b7081e024404a876f217a4df40ba84150192284c50688990bee219c45f90d312e60d9471040c98da229947108365019105d6207937d0ede42f40ba8177141a1b442538a5a82ef024404a889910ce22fc43488230bee024c1f290d321e625a20bac091012a024c52b848b086220841f2414f809e24ea05bc76f016d04ee411844e8223072c83b871b0e7609842df83af01aa176a083c6d1138d0326048898d1476214452d40b783b21c6c83440b5a8d2013c05a85ed011a1dc474b8559036502d605a88ff0daa250a05ad411097a100c06480b52032100c3b880b7020e4f6420189a1135602440478929055e12bc73c81d71e31041e6f0812900dd02d60988de1120600fc05a40c9918e1b4c01f88f4816f237c51689a72006207c40a902721e225e205ac1310da637844dd40ab9ea602dc055908b0e0e013c4b280b50bda08e42048779011a0d1476c83cd1382378424c8129019227a406c40b7925a02ac0ba8176816b064c055c0950122053c0838f5314ba04ec51f845710ce22fc12488fb022227040558a51077e50cc4cb40ab820e053c7a9811113820a6c04a809114ba04ec51f845710c621d4432885d10aa159412488fb085602ac00680b7016a44c439790b5213617349cb892b266e04a426a8f5b12ca08943ee914f0f8a12ec44786952755044604a8091029e3d4c52e813b147e115c43488232006044214dc14f020e3d4c2fb8a5c8277053c0838f53049223ec09d896514ba024404a829a8493041c0a78f5314ba024404a804f12ca092451f829b913221a441190030d4a2702124c131109505de3698a7c829f3d4c0a740f9812a023c7838e5081ef070c2f48409011a024404a808f01261ddc94390970e1635746af8d470a760fd436180f701f218e20a7c57b14fa1b445134111809e2592083cf5314dd020e1108f16800b1b4436989ef0106007c0028b3316262d14083872b0e962294451881d102204440a785f11dde17dc5a1414f8da6001458981070e561d2c43988a282231cac4848107164e2c7c348949722ca44cc0a78249059a0c440fb921504461fe43fa81110a924282002c083003e27bc3318747081e3f040318d3b21263adc0bb80050b8d05de0718e31127e0c1a071c2d90536106449286ca800b020c4f7840f1f82018c2f78be7003e020c4f786630132103c7e080631a7611dc0028eb72126236c06d86c70d9a1b5c1658acb186e1a445f840638e2615dc2b9857506ce1e9c0318032800b020c35c866301324d243a588a510fa335c002864902ee19e43198bfe800b020c0028ce68107007c04180e308624ebc3688bf51426329482d86b9114a228c457887d10a6204441785890dfa1c041c2927920c244cc2168679213a1a1444940e38da2020c00f86d30cc6038c0ac8b3313160ef2071c0e30906245c37e86b90e9e229443e8679010622bc41788ad10f2113445188110aca1c041b786d306720d7c1a486b910323dbc93c91330bfe10b484e86d70be20864194922f24ee076c506435f87ae2fca1a4c483122e1bf435c874f114a21f433c825f115e20bc45688791146204438086f9087619ec20f89a307220a54290927886730d7c5a0425796f62c1c18f8ba481c7020c00f86d30da2327c5f786b920b62294457882f01c6097c8a0843c81c7207459f840f17de439c20f8c348107007c4f786d3167227bc3688b2713922f5c62d840f0e561ae448b808306de1d3437e856518da2294637887d103a17a449a81e5063e19e41a38c1d04be2c74180401f93de007c1898bdb1146417c07186d122da31c20fec4b1074e414a071c9ef0626007c042c6d118d9007e189801f010a007c4f780e303fa095c2018fc10a26362c1e786d117e62a9411085d2803f0ce40e6838706260d2480981fd037e0ce44f780e304ae100c7e08747079e0b6400f83db096a1b4466f8ad90ad2057498692cd0c8e19bc41e8ed0870f0ce41898cf686931b4419c89ef01c607f42018fc106261b4c5a28cd7079e388456c83511bc90ce636889ef01c607f42018fc106261b4c95d8b41079e218456a425788063f041a441fd8da2038c2f7831313de1b4c3a382570d660e1c0bb8bd1134a2c7c1e7840f07b6047c9f48aac82ef4b6c451881120be229435986490e4e1b4c0bb916d17e905de40e905722ca525c7cb8177059a15a43eb81fc84af038c18986d304ae0ce41c3ccd714122d041e7921515a90ce612b87290e96228c82f80e306261b4c0028b49187e2fe46738a21079e27ec238425781c60c4c36986630e8e00d408383cf04ae001461f8bf919ce27ec1c34257800a336a071c3130da6038c35986d1020e) (ReplayFast.packedGroup 6 0x3cc38f85ed00e237e206fc0f30e3e17b46fc86d301bd03ce027918d00821b4c19a9403114a49fc09889e7166a298c61440d984be036403c86d30082037c038d17100e2229206fc04f081e2c12038c80722d601c206cc25f030a198c020804f01b245c445286d3160a10fc59a40d985c20e6c1a0849d1b5a36446ce82d1055a350c2868d88819312d4a03848a816b337466a8f7719d102ae2b185fb1ed1028624280958902293a049c13b0aa10246596938d16bd023e3688c6e811b013c9e6407d8da62f02039c13102bd015615884b8809b2b7c129865315be1b548a18a968063100c0e182830ca60a8c13a82f6802b485c17240038006229403e400380fa013c00a804d006223fc0018747011a1b4c1d2895e802b0154026803110c600542158003009e27e41638099063e25340fe895080ab0154026c04d103a400c1b889a30daa240c36884a7011d01360188863100e024404a80930156013412f837906ea04a4380807301421b542e78a0c8143024404a80a0809b02ac049803110c6201c2a385ef21de02d4064804c816b100c046807303860a0c0a88141118a3d3401940ab812600c405a85470156032636986d1121902d623b825f016a02ac00180b78e8e132205ac003100e0dd437f92ef10fa1b4c33c8041120102ae49186d5143102862e7891881270054215831f002a22bc417837f100e00c400184150132100443183750e0201343688a07141a07f403c8a12809b024404a85cf14b500c60188a010062024c0264055809e0152049c0950122218c22b881d002a10ac506831f1346400c027894280ab207404880930155013602685471402207404a809110c6115c12f804f100e0a144a18a0d200601540b38378809b2864369890c806322bc41786d1014200c402685470daa248a026c0950122218c22b881d100e005412f86d51232013c47f900306f2037c4814031812a024443180a108ae2074026825f0061013600a842b0a8e296c18f804f011d00c640e8807009a013c01892ef2006263420a89688063218c40e808d0126257c499803120ae104449b404d809a013c40e80910126257c20a80ab87ca24da026c00301420254048886308ae2074403801508560dc4801930b06ea0d440268a5b063e023a026c0030e8e02341458277082a0a3c026816b04163e7a050c81d14761b54489804f128e400c20a89a680fb43940014015802a02d4055807d1176000c4f78a5b014245c42db89290d6e047475583830dae496453240b581560054001910d1d56129c2a380b50082154c2db906b0c3650ac494832501f102d60509171000502ae0508003066a028400a800313de15ec82d898c8143005445280570142013c40e80ab13de000a055c0f7011d0286452807d90c601f2047d02f12bd0136431881d01220254018808f20060132047c863103a269c801803080fb000c4f787770122025452d8457148e28ea02bc4a703e5015648186d51345013622b89ae8063024404a894708ae254200ac015007e041c4ec4015800600c479089d9000a1b4c482804f1e422764001808d14c60a9c00a403193aa000c04880930062276400286d3120a013c49d926513360c7c4e885f7067900c60a78091012649944cd84150191005649489630029006e369811c802b24ec801899a8007000c00a892d0006289c36884a714f9005600186d5144d000e05580b51166000c02781770222006c38d808d00aa00544c484cb009a1cec1ec88ef006210c42f785712746392c5f380a10282118c11540318122025422b926d274d005605b811102ee013c00188b300aa00c400a405594ae26044a8835307b223a40a18235148a04a40988e17145d013604880951312174452440318122025444c916f2865005648086d512e5003609882348007005438d801b06ca1cf4001921b00ae05dc01886c5263243ac2c14003812a023c0ba801b0006100c082400381220254091805500360d9439e81770e36024404780031c7607a41e3940f075d000e00a871b00360d9439e921b00ae05dc01886c52632160c16e808d0066013483b8f59078a167c00680030122375c785807d1e1d005602a801b00620b6c1b2873d02ee02dc201871b011a024404a808f003200bc0df857d11da107400a83c71e1a38ec36191a525d9005630c81bf011a024404a8015075e036474485d51e3e03cc07a8ae91bb6063477f4015837e0064062940f0029015e97c801a80ab01541e28091012a023c78681d31cc9015600d803105ba0d9439e871b011a023c90d86c5023200cc02a83c51cd100c600d80b702ee013c1e2836508060fe40df873d0e36025404780931f4a394c90d8f6303b2074c0e78fab00ae3d740cb80591eb21a0c0188a65123a099c265419781261c6c1b2873d012a3e9490d808d032e00ca02bc0931d2a1c6c1b2873d012a3e9490d808f1ca6023402b91a5006600c412684cb14ae180452491091c9623bc0c9c131086105de7da801a822302dc064c9050daa271a00dc11100360f140488095011e39940648f0c82470f147864111803610840488095011e3c4c0648e6c820b076479440318c4a3e9a00dc0310036023c0498e59019307640eb8f288063006c06480b70d861dbc377853128ce041401887b1037a3d62064c6c325d9006e06486c3019202dc18e8091011e4bb416094670036)) (q (ReplayFast.packedGroup 6 0x1c2c06a81790766353c3c9818b1acd02a62cf870b0e1235fc42384df0dd2360c07484391b0214f44b786132829003e1a5801d02061c6c016802905ca0134038825f058a027c1a6833b0d26003c0bc839d1b3e2234965400f8e3600b4172868f0d26040c00e834b069a00a4026807104be0b1404f83890682167c382870b076604740548d451a5a1ba43b985411a7a35044b78beb0f2608342148d311a5e134c00787cb02d104766d88773088d02a6081870b0e0a0d2c00e871b005a00a4172804d00e2097c162809f07660d340548d5b0dd21dcc2a08d531aae1e4c27389c50f4a352a054c1030e161c141a5801d0e3600b401482e5009a01c412f82c5013e0ecc19d8759031602a43768d71040e2232054c1030e161c141a5801d0e3600b401482e5009a01c412f82c5013e0ecc1a687090ee616e2038c7050e1604746cc809f056e34cc6b986930d1e35d46be854112de05e46a683b30316081c6b2402d82061c6c00e834b0e0e01c408e802d00821ba41ed86c901520b12016c71f069a1c6c1a0875f0e3a1d843908e5b023a00d402083db00920b14016912913d2364a08ecd7b056e3672038c103003a0d2c12f82c500e2027a00ec34b031e1ba49a5801d06761c1c3828709184e05c42dc85bb0c2e12fc1cb401d823a063c37481030682007415b8db700361c7438f81bf093a06ca0dfc71d0eb21c6c2728d331a6a351433a868f182e3264172872b0c1243920d9c01b0e0e34e426f8da7143e1b1a00ec01b0e3a1c7c39082c51b3a34dc00e84e509be0a5c2518fd6831f04741a681b30052063c96541b39b76396a0c7c1711cb61c1438485b92082368a0acc4e71b5100a61a0871d0e361c8401a802912ce35ea08ec1030e1644e2081c2b11b31037e143840c81a317dc0d940af902620a445d909d216e058421690d325560c540758605032d006e057919f003502be068811d015e006c00c811d02b2037c0c783ea81bf037c00d8019023a05647b890f30dae1b444f0810317c9037e00d801901be04720d9c5651ed1056600d80190435040e1a9872d0c92464472388bb117a230413482630ce6201c44b881510f620bc34e90bb021e511c217845f030e168c0fc800281b7168401c40d18032006a053c0a5014e292c1b28beb1c424a540df80da813b484c10c890a80373e7c08e822b003627bc2e3815904e6086a038c0411b6d006e1158f9f0036047403889ef110e00ac531407184563e7c0688071066a228c82f88a5100e013c10d840f013a025c08183ef00c604a40a88d3b019e4c949188c4681a308ac7cf8071066a228c82f804f023a086c3688ca51722327c98580d103660fa44f7898b063e32a490b8ca2836708ac39289e1009e2e44153816d195206cc62d4071866a2294027811d00e217b406882330436103c11d811d07d22074403890b231908ee207809714c508ae6558f9f0da204720acc11d02b251e4002422586d63d32109c7e501e50716027863682ab1a440aa851b292d06e62f69068824f0ca412f8320818f4414218406597aa2dfc6268c45156a1cac957402f8eaa485a00cc02f0ede00fc00c92fb03fa3184a378702803301940178215018e4c7c3b7803f0ea223dc30c8025003226d4a0b402f805e1dbc0934181a81e4682093cf1b056e41e2017c76f21621c3433e850323d23c6c1429249263e013c093802f0ede47a478d8285263e1a1c0dc81270ede42c438687f10dea467c33e861b20f21bbc8f48f1b05763d4c97d924921e6140c01f945b1c5a509c0c08f2327e608ec57441b9824e1dbc858870d0fe21bbc8f490791e360aec97d924921e61bd401f80d1037206069c78741030237120dcc1270ede42c4386867d0a0647a478d828524924c7c027802f92ee00bc469849e824f1dbc858870d0fe247a478d828520f23d4c92490f30a06116416488f704260714093800706f5049e3b790b10a061c443878f1b050a4bec92490f30372049a109c503041f1084012944284171b5c3e341fd818e032c30f41e98402041a0ebc45b0969073e1d581cf1a25074e329945f05b20cbc4bd8f2282474aac869852f06a620bc4078797085a10bc977909d01d607ec09141cf839e129c5ae41cf8daa336a0e5c2ab136506ee25281bb167209fc63f41bb839610c40dd85fb18f217dc63d85f113960c842f4893503ca0d1a0ddc1cf0682320c0dd8c810e5a072c218823d21421b5c2a286f0839f06ec640872d039610c40e981cf099a3dc42a286d711521d9a0e7c04f21e62f640e7825f170a2ca4133854718fd074e0e584310bf64bec63c41cf839610c497d8c790ede2e14177907c839700fc59c8c7e837706ec01f8c7f25e206ec3ba834123c906ee8cf8c83037631fc50284a483770a9c00241b5986a3a8461b4003800646e20d9c003036906760018520832f000c3ec417780064c6a0b2c00302c905d600183a282d7000c41a4167800610ca0afc0032255053e00185248277000c1954123800648ba01cc00300710466001819c8223000c90f410780061eb2009c00300250416001877e81f3000c3db40bb800602ea07bc00322a103d600187b481e7000c3c440d98006451a038c07101b21dd40209171114a201c40e80df04ce221c1a0841f0736103c22e8bbf0e0e0b2c1698ed907d21fcc1f381290362178206fc04f231901c602080df0da6) (q (ReplayFast.packedGroup 6 0x42ec09692ef008a097c472873106a6145c7cc8faf085e17fc125882b102a511c0018567275619b43268af125262bca04fc02921a2209c82f92ab0dae0c6c036408f94a610c4577817d274e04c44028807076a417c41492ab21a610b4217831503f614bc045c0eb02d501f600c8d18805b43cc014c1590222023c0c0802d05c207c46468c0f00fa05e48b880a31a3e1adc00d804f1782022c014809f1a31028e0888181011e00b417081f100fa303c626835b24520b2c95e83e080fb003c0c08111005a0b840f894791a324aec684807d1a3e1b7c05186590e7e41dc353407d801e00b417081f1030251e468c807d011704440ac808f005a0b840f88181191a303c95d8d0901160a540b48cf921862184578416986a64aec27c86fb1c8a44cc8308841025a088c29781e8805b06040888159011e05dc01681690316323452c8c0f189a022c4c58d1f031b0a540ce88408317129c0bb4169805a05dc0c08159011e05a4027841516f905a62078bc105fa3132016c1770302062c01684a702d1062e0c08159094e32320bbc18103e22d82016c1110e4a00b4a0192a30f2200ee12f83fa805b023c0c0802d094e303a016c159011e00ec0bb81110d6e006c1aa8181094e2964016417783022d8c2538d1e80770d540c08111011e1a1491482cb07c2501c411881d04be23044148547220616d4216842f181e14bc0fd817700750606007808f0222198c002839b0bc5023e04781f10bc505e6452880702b232340278c4d178205be8b5835501f5023e027808f094e05bc11d8f8282df103c04b8a631899023e253808f009e05ba047c40f02b204440b8808f191905c619a88a5103a201c0208725013a1d6c304416f894e4f345e04169809e2f0203ec04f00f9059632982750a550566088804f00ae05a45e081650162056437d8cf882d327bc0884159809e05645e0416580ae178a0acc16d01622bc40988cf8823b0bac82b411199c60e842538b6482072014403905f1052434c3c5842e8203120c00d40fb915e20bc452881d07a103e600c8c0e81d303ac06c407d80fa2c2a072c07310e9031600c8d088183013c5c640a9904a21bc07c811100d20e3a04fc32920cd022e8388797239501fe0278b76807741c449088130dae13fa016c02d005303f4216868f005100b63928747065200b4185803b12423e6411f852f00e303ac01ec1fb01b100ee148868f0f9e097c94e402d8e8e1544a03881f04be20549b387ce805320ac40a9070803b0acc1dd400f801e027a008c0110321003e6dd8d99003a003c15a8028801f003c00e84f300e100a66c28db70e0e1c1438d8daf0d5a00ea008c0730f99003e0088d99003a00f40078761005a0f4c1e18301034200a46d18ff323c500f615d801c805b006c6dd871d0e361c7c01e8b6d16aa120c0168daa807b00a400e8d99002206843af876103da0f4c1e18d77001e363c6d182e31fe63632008c0110053366400e875f0ec203ec0d1808b00fe1e3c1018048802300743af87610e3e1c84008401d80e2003c3ac86ef003a156c0148db7006a1dcc6d1401d9a7e1c7438f801d093a36aa00ec01d003500a601e801b1a7e00a4016803d807a368a04fc00f274100f66db803d00e2155c2ad84d31a7e003c3ac80350dde227449c8d551b6a35ac6d7818b231e0f043cd403d9a7e01c4277809f1b4636ac6db800f0eb21bbc19385570ab600d449c8c2703ea08346c7875f0e12177c83b803d0e0a16e400787590dde0cc43cd87c11aaa36d46b58db31ac2062c294889b02ca0e241468d84813f01c42ad800f0eb21bbc6db8035113a368a038c00f2845015610a842680771a4c17240299b5600762728db6801f00a400d871d0e3e00ec6db800f093a007402a81591a71015627284e11a79003e6d78029001e421c90091a2807700a400d805509be136401d8dac80ab01546a182bd1b390156014801b09ae36ac01dc029005b1c7438f849c80534d2c6cc82bd1a7e00b46b58029005a366401d800f0ebe1d840c5818d00aa07b47698d4880ab00a40168d990076062c0078d550ebe1d8438f87211da6277201dcdb70e360134020834b013d00b601d8055001e1d7c382870b0e12081c104820504060eb46cd85df045a00b202ac707062e04043ac8ad0807700a438387590e360ac422483db00aa0c5c01d405582021c143858fa124d2060410383b2807700ec3bd402980521d6401dc0d5018a08da014c90712de0d2c007875f0e0a1c2c38d870901a600a41e18e2702de36741d68041042a0bec6858d9a80530304069834b01120614007875f0e1200a415882b71b461e4c2918215041a177c0168215041a134c6b68d571a8236e46c38d791ac603948a2803b04821e6c3ce87a3224a1f443f0886d07160e3402a8005084209b41ee915323b5015633986bc805b1c7438d802c805300a41038d928053003c0148d92805b342c00288dc805302240d6400f801e1c1402a800f0e3a1c1438f8d9d03fe12e400d82b31a6e139424e8d94801f003c00ec2bd1b31003e08187050e161c6c00e834b005a00a4172804d00e2097c162809f001e350c05480d502f235641d9818b0f2635ba054c33b0e1225bc230811d1d7e0e746d2400f86960074081871b005a00a4172804d00e2097c162809f0676003c69a803b015203a44b7811d911a150472d40e98e0a) (ReplayFast.packedGroup 6 0x234066849d00fe120c059407f80ba0234091800f0e8e006c02e86b9019a45c44518811114a201c046849d005a0f6c03f80050c46049404a8fcb28f21082092c72525de42ec13494470f221e043be40cd80ba006c066807e82471b445f740cd819a0446007839b0009033628981850d721cac3a588a31022417c45780f70ff9023602e8005019a052404640cd801e01fc02e800500361ae41cd86d109821ff48b888a31022229440386d3288e42ec5458187242502ce1ed8fdc811b17b432182ed04664cd44f18fa30f2a1c4c7188059285607b4366899f01660b74092407f801e00b402e8005073613ea02ec02d00fe013c0468be1171a1cac1a9805d190e476c0948e1680bb00b40468be10e56006c0668c930e9a228c85588a510c601fc02e8ac10292044401482a914be308a088c5f30ad2414c39985012402326202ec59f0e8e06141ed805c8217003c1cd408d811a00b4027807f019a042c1a990e52266483472288a3115e061c088411fa1ca228c4578111a0be204407b410b858e4aec8998bb9218629c2066c00f005a1d1c03f80cd28f203061ed9398811b112c007807f01324394451905f011a30248b6839b1825023603f802d011a0c7c007809910820e6c46e408d8036023435b804f21ca270c45188af16fe417c091408d80fe0264392840f0bde00b4027874b114a228c457905f105e1df410c808d085a0ca406090d3103217c430086d7079200a2060cbb913ea3122046c74b1146417c18f8029018202345dc40c1a28211b43c8408d8c02434a03fc02d003601fc0278185018206ec4eb8be1171a0d4c872920d114a228c0968133100e20744298811011a308c838884120c6391418a824b0402042a046d0e51146417c452808d028d042e08584350c0211e4001410b825e2baa060c1850182256c5bb905b2266210483188a5114622bc2f881fb0a5e207482f882f085a03ac187819722da17dc5dc80291b7a17a479e89bf16fd03060c280c121ca228c457905f1022112c07bd20d259a01141a9872b0cf620bc899906110823914091842d213a14bc18781fb0d2e0a4c07580f702ce4c3207cd0e5114a228c4578807103a2044417885b259201141b980f908f62f5207cc42f085a03ac39583ed20e219ec0fc830d02aa31140b49061108214bc0cb40c185c2103c06090e5114a228c4578807103a417c408882f10b610b412f832906020b2c2a88bd51372048c0c6907081830b8487288a5114622bc82f8811105e02346008a3706a6511c091842d255644cc869909d04020a5436c80e8811b214c18f802905b2159444f8bf70dee4c3203fc02d00ca1154016806500fe00b403281c5005a0194060800f005a006c03290e5115e20bc451905f114a214c21692ab2266434c19486d7043208842f8927703b600a41c0843507361832032d0e511462044452880700ca0b84046930b180213140dd408da1ca22bc41788a31022417c55488f11582434c838842d061a0672032d0e5114a201c457882f00ca2aa454993031581019687288af105e228c40888a5100e4c2c0dd8c01288e10bc0c390ba805b2524016808d02da47744f7806512e1031600787ee80cb1c944f790e51146417c0518029255e3004906812900ca50cc2184065801e27bc600840921ca229440e87790bda08e40f681b122ca483c03240a3801e0e7a046c00f005a01f44f787250eee05b450b80290e9a228c82f90ab0072304c57a92af214e10c404c8d0c80fb003c845402d929227bc00d85b71796441c4528853005900e600784090eee0d143cc84b7005100b600784090eee291c25b8baf0052227c5d44029805249240168039011a2f740278b8906a62afc0518c8500fa06ec1528813216d01f60168039011a2f7455f8c8502ba01f400d804f17120d4c01480c527b2054c2578c8e818b00b401c808d17ba050c645408d9ea600a203ec02925f600a4248804f00523d4c0168619007232146458b8917ba17ec03e8abf106205748548c1f0376100c2f7811f1df500e604680390052013c00c8bc081230b64971858b010e023e19383b6811b023401cc03900fb4924014403981221b4c047807d0c4600a407c8353007208d40a185ef0252392c06240f9805a044203ec10b005a044407c85ef0216023c014835300fa1dc4081824f217604a472b80c480fb01f401440f9821600b40148177003203e40ac8cf882ef00b401c8c0c82b300a43b885ed011e040c9d3411181f200a2085c6d30123028c048409f86a62022048c02921e6027c0858a531a0e0244207808f181a0d4c01c815d216e17bc70d88130f2e205408f8607100e230441590bb255610b42178129029e08642ce8dc50f663bda085c09f012200b408585ef081e3ca4014410b811e00e45fe82111809024604f842b00522d7c04880a3234e145c8798b1481474bec014409f8052027c051901916ad028e04f802d162a0d4c01487710bda093c047409f801e00a43b881b8811f023c54886d515ad023e014808f0bde40d2047c02928d200e40168aa680730d4c047809f15c2028c40988291176511c84e842d085e434c8b6830d0bfa00e4508810b23f1028e403881d25de42ec051825f025a0444216832905e22a44207830121ce0b6402d4111844608741a9882b104e20b440a905f10f2511c84e92ab22da243c18a81068147))))) (q (q (q (ReplayFast.packedGroup 6 0x2fe18780d88067052400280410066198c0e684fb242a25f2019c0330bda17a405f8028806700cc2018154806700ac2018663000a1b4c19a88ad115e21e441780bf0052070c4fe8283044a00cc0a28f4b0cd208640038b2f1d3e021205fc005066a008c0e640bb8a8e47a4051820e816710ac93e82c6814700c40f8408f8fd6001e0278231014600b411983130432001c207904d028d001e0598231014600b411983130432001c38a870d0cc2197c392808f017641346498b8d17c2427c1a98e450be2053205dc0a3046608c42108229272a066c7e9408f8462028c01593b911ce02ec47082db011e0fca003c0bf04621d1c051802d045e08a40ff9347066e238482a87b105a6001c3e740bf814600b411480cb01ae130c0168c27217102ee051802d0196035c2618229184e4b4a059c231014608cc10c802d062615e4014904d0e4a02fc64940a381760cd44528853218608cc21880b30146114408680290986037c00d410d82e60cf42f885bc81bf4e7406f40b3846208bc05980a3877208cc25a848b218610c40518335114a214c40e8807008208c406f86d1021a10d492e809d18e10436403867703ad02ce01580b281bf08cc05d82190462011205dc335115a21e410c804124ce17c40b987431e2e3e1c01440a3846208cc10c8763081e074405d86d30146413459740a38082028a05dc041008a028e93385f11e7a17dc0144045a09a324a021c47f00350056021801501bd010e00a8c9b125e0634086804d1a4e011462b835514fe028c01491d11a06026468a883100863062022c045002a326c05d807d125d02ee4978d27009e2f34086804d005202ec00a8c9b0132340c0bc854512ad043600a816d193502ee497804f179a345400a8c9b07fa30641a9804500fa00a416c872f1a4e014436b86cb0a0217e4323824480a315a47e79131117606c4431896d083100560c6801500a205240bd4051802a100c02280291a2a2d44397876b118220bc217842d043203ac0a18d2700a243440264015808a315c1aa80151a2a2d443978ee30ed60ca445d8807103a45ac1f0825f05960b8c5df8b6c802b011405d8d2718ae0d540148127002a2db415382e5242e22ec403881d031e45aa05dc5ed125e103c0aa407b8b6642da022c92f008a028c64d810b0029011668a8165008a046c62b40458e5e028c64d804f179a0f741aa80450ed622ec460881d105e0f8c2178219032101160278bcd06aa1704303807b100e20741bb837507c20f8c0868045048606dc3ea87e304d60b84497407b8c0e18140518c9b0c461cbc0278bcd14f220a445d842f085a1da4075830f032e02ec89b819f135a04c403d8d02833f181c0278bcd06aa1cbc2e081b71b8215b412a83770596201437b878c82cb34540518c9b009e2f3469381ad22da17ec60c88bb06a6145c403881d043242ec094923d18ae06441f1412f8eee067a08dc5e502b224ba06fc4d1193500560bd8c57024e349c53f80991a0633b406f821904422bf41dc8bcd081e1d0c00a842d0652046c2f48579126a05940f2819d04be04bc0d59159280e06c416583d5053906764bf82d3059d046e01483672802046c00d40159052209c40e89f520be15442f482cb005248a400a40df99da0264681817b18ae049c693842f105220b4431887901be00a471f85650b92143c83d40df903a0264207874314fe17a42bc893503ca0d1c06f8afd07722f341aa8809292a154206fcd031a4e29fc9c180730be22f34811835d01be05a20bdc1271a4e29fc0d1892f014f0d940d08e21014e00a40d8925f02f643e2093cd271832049c62b81a30366145c1108afc824f013c6938bcd024e17dca199243273e22ec460825f05e220740f78b6c824f2f342cf80291f1a17a42bc85f10bbe06c40ce9159024e24ba0d9cc192186340c0c2859f1a4e0f740d190d30a2e22ec45e8219100e218c40a804f179a511c85d906f0252435491e8028835b349c68a916d118220bc0d690d115f906b66938d1522da230441788bb103a201c1dc8bcd085a10bc10c8223035a315c255855122d60644171802916da103c02841ad9a4e34548b688c1105e0ee45e6842f0446086420181ad0052014668a85691a4e45b445d88630bf64eb482881b100a217bc86340519a4e34548b688bf10f222ec42985fb1a064c2442f81330b12014431341ad9a2a06b420e8d2722da230441781c30cd228ac0949308835b0d94010895d0cba00a20bdc829104e218c82f917680f717bc2b98f0310d62f9c0948bcd00f620143f98c570806070c8c0822510b101ee4358bcd111601ec68a93e10c16315c0d884aa80f7417c781872f00f607540bd41a38c4617c42fd8e3f1b7a34520d0c1c30bd20b6418f948d06861b3c209419f881e05920cec81b0955064662b88070fe645ac2f481290362381c5b6881d06aa063e17583e0831b013c5e6418b8da22ee2042c18b010a321a0c5c4a716561b5463641818e8e0e920bcc13115a5003e007906882ef003c12c407b801e01ea0b4c00f033d059600784b682b3003c3cf4155801e37e20a9c00f0965020600780808293003ca3c4143801e2eca097c00f04a104ae0078764824b26b424541238e6e0e5200fcd0b003e2372066c129019d02ce5f58404811b124c8f485ef1236050417f81c102c901fe095802d809e017400d802d0e8e) (ReplayFast.packedGroup 6 0x3eca012c023000e007c2078fc10341007e00f8023000a051c003801f000a009409090e3257625f486180bc804b017c003401fa3ae007a011d1dd000d007e0c08007800e129c00f4007800e008c002802d158223c40128005000e00c40118064805b00c498580370046007c01880050376103c2f68045188a011c19a930f0059011e45288af13ea20bc95940458bda056400f40378046001c018930b012a10c2011c9df003d001e00f84a7000e008c19a88a510a6201c1e1801f0062017401b85890e0201141ba4037804601740448007008e04a41e18037035d01161a0825f23e900de011805d011e00dc19a88ad10f208641188063066a22b443c80050a3218b40224063800a018c672405d800e008c00d805d04be011c19a88a30786007c22e807901761c9404e40bb893a3f7204ec00508fe30f40188133025a007c170800508f211fc2c38a151d8a091c109407994c6007a02ec335114a214c403801f006200141ba916b0e02162423f8c3d1436298a01bc10b003d008e00f802d261e0614003816d0046097c01680890062001437d90e506e6228c457905f102200dc07b8c93005a007c018800522da03dc643834103fe45345df403784be007c0028be101f6107c5ea4023803e103c0188005259a43944c788a51eca201c5ea837503420d440484007803e129c0118005146e01740038c7f004b0104392801f05c22c6c19e877d0f2214bc0fd809c800f007c203833f086200940039370804b00141be4023803e008c1e980368047007c987801f094e001463f81850862008c002801f094e023c1be4023800a007c2538031023e300200fc023004a007a011c01f03e602ea00fc16300f200c4002801f00ca01e4011802c803f134400f4079803e09e406b8079000a2c8c01880ed866a2294403916b115e20bc02081c680f3052400f40238ea6007e0238031026225f4002802321ca228c408802d006204c40948089021a044400f8007034e055c03c923d01f20fb45f04079804600b487288ad10f22294431885309a600a421a8f17172e4a2c076851e803f008c094802d022200c4098810d000a1c9403c8403003e0864114909f0be223746e78717126101e6018800501f22b3200fc0050e8e43944568879114a218c429802d02520f7491e8029003e01e421a827b086e18a442491528223022497a410d800a4394451881120be22bc0188c1301ee05b46494023806204c4094802312fa05b406b4023866a22bc41780b3024202fc33480230051035e0028146817f001459140b381ae229202bc005190e087c62440478df600c201cc2dd0cad00c601885ed0eea003c0028031007e013c587803f009e001431040318062015c02784b5000a43945d488a320be00e40d44031809e0014023803116fe4394451905f014a00140278b8d063e02cc01440a5809e001431b4031894e02ec012c3351146417c3928547263e129c0f891e900620092023c04f096a001405f8b8d127a06ec02384a7014a2e1c2b580ba817f1c9402784b5000a4aec3a68841270a413483188a5115e17c42ff85fd0052088c40e882f23da17a4811842d061e02944ad8bb901b23cf41739474814b1d1c47b8f9e812b00140dd90e315c9020e1a3819c80f300a446e85cb218a09c2031ce9f19b10096a218025214618f43b440338ae615d4389836900c500163688005010600cc2078099016231b403c92bb18e1001604a8083006602648b888a3115e417c4178005220617c405280bf009e114a05fc42f0432131a052d17106aa03eca0140058066042c002848b010600cc04c92bb186d027607580be800b10ac04a808300660264002833d13f20274014927b2751027618180ca800b00cc2008079000902560418663006a010401681950009020e0198111009e020c085803281070cd4452808304be046c40380330da202545c18c7122d6029204ac11b0106025419a88a504be201c019809d03ae0cd4457882f270a21042168b1b085e0f2c014409d80660cd436882e107ba027425a802304ad02760208335114a1b44457882f100e4c2c1ba926324fe0d641ab848708fa04a43348029278a20cc30185f7141e2b6466b800302e63bf204ac7470106097c01981a50da20cd445288070082280c5d0916b186a49ec0d0802881070cd445288530e8e020c00d809500524e7404e93850349027608d8335114a214c041801b012a00a49ce81bb009e00cc207881d100e01042f681490da22e8404e8c34812b020c331849d008240c408d810d037600cc2078083003617a40278335114a20744038041012a027420f89d2821b198c0208083093a45d400d40a587ee3072041c033081e046c027810d261e0d04180808303760b643688ba102e230d2041c03306821d1c08d804f066a22b443c88a510a6201c36880a5005247540418127026245ac256828e814b00cc08d840f06820c24180845d014a0b6419a88a510a6010416982171ef619dc2c481b521361c0407d8c6c810712d415c80831705049e452885327a1046e2398032821b0d040cc4033936e00ca06fc5dd0051030653a802880671b4c01981df09f6030419a8ef3114e035e403816e818300cc3318747005a00143a980c080bf17b43ba812b0ab213dc99881eb252e07747818de91c96017c38984750d8d032e1b282a905aa05040a887430501)) (q (ReplayFast.packedGroup 6 0x1b5400284a7006100ae028802b01460182015c3df0055007e00f919f003900be04c8060805b024c06f401f803e00d41d487e900c1007e01a801d005a0a8400f870d0d42234c23286c6803f007401a83a9003e00bc25086df0cb500be00e802d054200d435788d30dbe11a4353402d806a0ea483a81e10039007e24a8061092e13d400e80350682007c16182a111f9007e24b803512210076047801f003a02dc24a808900710076047802f011e1254030801d011e00b40588040805b023c24a8088803b023c00e80b7092e125400280610da200d40168058816f023c017cf9f018d007600e804f016d00761c4808f00ca007c30d85450ae2001c2bb8591051217dc0179217003a086411088bd009a20540d3815703060e3c349900c816f023c32193d5009a04a411a8020811f03147a9876f1dce1d4405b801f011d03262fd825a811f00643b78545009e4924065808f096a1eec5dc408f811e021468691170469023e1a980c9192629840478807148203349ea40cba17a25f2064c5fb06a6057470d40b7a1e63d4c00f9249016e1dbc3a88019018a2f846048445155103163b790bd248102de00c8d8b182502d60948053800e024c2cb401f8ab2014c25e861b00a61d5c03782f92032405c39e83f11b9a04a43b88f53009e17ac3118035007e424c75b903512ee50ac05a82b9016e031400f846f039e032408192e4818b0ae41a98aed158242ec403808e816f2aa400f8aaa816b00fc31180c5019602dc05a8b79182e2c640a4826708423dca05ac01f016a2ddc5f08b171cf238747ba88b52369032e0e7801f181103160628085039e007c8bc8bb881932b0c5f180c582ba02de77680b71ba5014e01f80c6803b00d43d9805309ea007425e80c7263e038200ec4f501fe014c3d9861b006a032403280c7018a157c09e85770a6e165c00e8b92819349243d940c780ca007c00240c58926052c53340c389a6153205fc4d3091100ce2698032803713ac00d40bd89da006a05dc4d9003502de26f801a816b12bc00d40298bbe00a2059c507005102be0de8028814f185401440a58c2e00a204ec1c3005102562f480288127179c01440918af200a2023c0190991000e03380028043008400286d1008d008632980470daa450c010408f905202bc21740818da2010203ec4e30035007615e801c80ef1b440224063824a12d2028c2d900ee05242008341057e107c13e91c5000a026403181a10da201145b5802900721b5c0284077809e0b640a4807723d2074a03bc049245201942008005012e192436880410072017439681a1005203442fb8351014e0242031c36d13e501260588049080e0d142538777085605b4026812b00c6127403b808103ce07649128ea280ef0d147e1817f003610ac17092351cea0aec1568e151f2a01dc44a4049809e012416c897500ca023c03e80b1025e00a439689570a8a22c4049804c811f25d4032872d12ae1514024838304be0b64165812f00521efc0644049811e101c0628fe1068a1ddc18283010092034c06a80e70102079c0f1852307a60aec6e2804c81271efc25a80c7091501260478fe100920cdc8d886cb0cbe04bc2ab850a811f3f841a28777018502360e080288077011c01c8041004a011402c85fb273e042401d809281131b4400240158e5a485c8e088ba800b001400a407f800a02d2026c005009901e6002811680cb00141724063800a089a030c005125d017e0028a2880bb001466a4059800a2fea02bc0051695011e0028baa808b001466e4041800a31da01cc00519d100de0028a228067001435d4031800a2da2012c0051881008e0028b2480430014588401f8d6a006a003c57300510016003801f00fe0cd40108005013200cc0184005800e17bc0128155004a00840198007003e01fc153801b081e1d7419a88a3215622ac42280410072011400284af178600a42b991d311d616bc011896f08ee00dc2a284e880474c740034005803e01fc011804f000a32640768bca808b008c02780051772015c5ad4039800e007c03f82a7003600143ae8335114642ac4558845008226f46248c55178600a42b988eb0b5e25bc01b8545209e11dc69d4037803e01fc19a88a320be1bcc36b86e30f0e1db2019c0b7000d00960108007003e01fc19a8747004a103c2648030804b001c00f807f00420cd4451905f0bde001401280310fd200cc1378d3b2126236c62386d70dc2102ca0488dd0ed900c60028023014a02fc0598146804b008c0038fc103010086003801f00fe0cd4011802b004200942bb85750ae200c401b814b0a8d00de00288dd10650096011802b004200a4003801f00fe298c2018335115a21e42f780250e864cb40bb86530cbe1d2446981510b36048402c935b1e2d0096011802b004200a4003801f00fe298c19a88ad10f2006c00280311a7600dc46e81212686009201bc007003e01fc011802b14c6100c027854700720232018c139000d0086003801f00fe0d9420180230ae6032c01091810386182c4758f030b5e106c3d49087044a050490c8332804b01fc19a8005278a336200fc01f261e008c003801f081e3f043a383cf00620f6c0118025273100c6003801f0046103c7e08061005b09bc47e40258046001c00f840f1f822514002806105ae009416c8a6306ce038c4b088dd11a6141487283b70dae) (q (ReplayFast.packedGroup 6 0x1a434b804d006e01b408e805a80db1cb436d86d9000201a434b804d06a61b5c08e806d007e2e0403d406d80623122026c35306ea027ca1e939f237e20140fd832d11161e3408985a1020e08840b585c30aca4594622802f1891002e1a9881f104620741a7887f118220a485d810f21a610bc06d842c80031b5c000801501360132000c3530db61cb403680670002002c056867b287a2054135882b0fc62004216406d8dae02cc036808506a61b6436d872d00e24274a23869702ae02dc2f8808f1052225c2b085b8811f10bc047842c81670d4c36c86db0e5a1b5c05940b78a2e023c92140b3802a00dc04d8a93123e01c485b406d802a026c5ad400f86a601fc36c86db0e5a1b5c369800f0d1e0e44038809b1229003e03f872d0da619241a986d7001e10b44148807112e0ddc2b080b3025204c404d93d51699003e36c807f0e5a1b4c36d806b00d201c4a23808f0a2e08041a9842f1052201c1bb8649112e027c0a783890dae02cc036800e811f07e407440718f2e2054460882b0ed610bc038842c80d719241a9872d011e0e4411f81fb102e2054440882b0d3e10b403580e88167005401f807f006e013c04d82b915da2a3c13386ef065246fa010c6850ab2468c01680910e1a00fc36b87f10d9241540e585ed0041008e7c7901f1ee63efc011900a816302c42f785970e1e0242058c5ef03ba00e201dc2f9007502be1f8803a814f0ad401d40a5857a00ea050c2b10075010615d803a806700ec01986d10da62c4c01d80330cc60284368803b008a026c36b804100662fe4552872d27ba08840858bf4801f14bc2d0810f04d2099c131800f0b8615bc07987fb13b6407c79384431f6d003e09483ff0262014c0074099852a0c3c490403d8c920264131826901d6029413383530e6200f4034806b0cf6205c44086730d3d00f6075803d013102960fd83530e6214bc2fe92ab117622f44038897102a42eca23818702ce1f747be40998c920d4c398939f21a608fc70d8f690a2e098c133826911760a540fc80eb100e42ec84781671001025601f854a800b02540024087974603245b84055804a122c25a858d086100860448099010e00843f3863e8043008402a40a380420c62043c021010d001681a800480df01bc00240a1804247ca04ec7510009026e7b88004813300849f94097a5320012049d1ad000902468748004811b42c400240898ee20012042c73b0009020e39c80048103008464a407f8042021203cc021037501de0108c7480cb008463940618042108202fc021157901760108ac080b300845c6405780423262028c021160501360108b30809300845434047800a1d4405c4045a33e0012011c30d0d26008c14c404187b20012007c0050da61b443b78b3f012a003a01fc76f000900ee459800480733ca40024037a492001201ac491000900ce1e2800480634bec002402da1e60012015c5f10bee00a604a8098804f02840774025832612d2011c2e9006500867a98004802304c40084019a00a402c05d8e08802f13340024015803200160028047002900160118021000a005401786d100c2005c0228363079e00e4222804c8043018401280210046001400a802f0da2011401c93ad022a11140d88219013900860308015000e00940178d3b21263adc04987e911b6008462386e1081500963ba8015217a0182011c0050102477400a4021800e00b200ac04f002a018401286d50042194c01582750cfe008c9148a7b04be082c0324025802a01843298057009e008401581f30cfe01e4020825f0161005602880150049005e02f91e9011100560248015002e00a40188040802f103c04d8017004e47145b5809502a500a601a8015006e151c00286d100ba016404a810b001e00e4014804500fe17ec9268faf030e07240268355007d00de01a840f002a025408580370076017402c8039008a3ddc8b6924d1f5e061c45d8219009a27d401fc3b9004100de01b803b8da2028a01bc0910216097c170803700b200e401d80650e5a00fc010835522b22024a03864f253a07dc111830b0db2036201fc74301220d741438169027e02348ae403b8cb248a485682cb280e008201ac04f006900a60488029014e02940414029812a037c01480b3015e020a01ac389081e012402880150042129c00280970da20254085803b001e167c0488f8d0be2037c01480b3036202bc8ac834704be067200ac04900a20054012c02500631b442538004802b00c42b2801500a20e24210873106b600d486987690c021b5c01f82cb20ae207c40a887f0722191c14886970d8e01944a78a050d6201dc002403f8e621da436b90d30c0217c41ad86c90d961bdc53d87130e1a253ca27800510261b441c98135008900d6398835b117622f440e8f97102a415c3238391059648a43668065129e1a2c34c900e8063017436880b7000a008401f8a050a8e10c4032825f288a485a00ac015006a1b44002803f006100d60858038802b00540108035016f1b443448004806b17dc02080590772013411090d9270500562fb8355002a001436881c9008a00d4032920103fe14040809280802b1594502801500c902c6a0382e70c9d028e13f8004813b26540264099813a00a2047c3530e623e62017c08f25f600ba047c08f25f63e7a047cda125f60b5c03040358e5a192406840318da2) (ReplayFast.packedGroup 5 0x742ca401f8002018400f82211e7d007e0008019003600bc03086230512014c0108037025217bc0038be703fa00fc049804f0a3a023402382cb0e221c3402080a704ba23f200dc00100c2008480d4019807e00bc0468083005201f405286f4800302c400a8045004600bc015801b00c2073c8d1800100de007c00c4001809e01fc2458c07096a4c4c6868731000203f49ee929d013200f2011c02f0036008c00a8d0d0da6005c5ac402b805e006c6d080290162008c678401b803600a60308021807e17bc046870f0b2a007e00f901e803300ec00c401b8162008c288802300c20dc4010801b0c02407200dc0230182014c0d881290035008e01f9480804300bc14485f106e21cbc3b588bb100e02d4067401d9322010405280a709e2008a00dd01b00c5004611080108027010c8e6400f84420394314400380021b5c019802d013600542254001806200041c486850dae00fc37686ef08ce02840e580a300424e3a000c001009e0e2436b8037057200c400a8323096a03240c580868003000c1a9872d001e204c45d8393006201fc00085a10ed500060018001001e22ec3968353006201fc3249307100a42ec1ba81290cee434c30087b900a601e2007c00100061cb41a98649112e201c85d8129003600bc03f856900a5000e00980690006000432483530db21b6c3968071288e055c05b808f0be220a444b85610b42003c04285b88027000c00083530db21b6c009909d11ae01aa009c0010c920d4c00983890e5a0e444098817112e22042b0869f0952007403f85a30ad2158c03c8efd015e014a00ec0970be208fa00dc0790ac6002a009c001000619241a9872d0d0a1b5c00980790bde02443878595003a35a401c4013806201fc2b188971026048c04d80370091000e3698001802a000c00086d500c9002e018807e8007005400083530db21b6c396800b00b601a434b82930d1e1a6c026944700960d3c421887f25de42ec132806d2486000c0c38012800716841008113235e000c3e185670f7a04da009c42d105a490c10085f125de0994089856121764e9c0c4802b005215bc0af810500261b5417a80f1109a20e424680c3003501b6000805b00960d3c99d404b8e5a1b6c36c800100d21a5c149804d288e1a6c3478353105622f4217842d21a607ec196813b02ea422441b86d505e20bcc1ba880b100a21143c685a10226041c99e888921a204640b580bd0aca15bc05f804b02bd016e1a9909d009b204c40a880710564c0a005c3530dae002c84e8815105610b401f8b8080170d4c36c86db0e5a1a5c026881f103a0d3c40a8829288e10bc847800a809b1cb436d86d90002)))) (q (q (ReplayFast.packedGroup 4 0x45a9401980023402003d2fd000d005e00b804500061b4403b40178006011402b40038002005c324801f006e002c00c8021004e000c723802304ce15a40028a8c804f00842b186490047000c9d593e2804300fc04e80370da22b5200bc001003e00fc00a803700160274011801702fa008200bc01700fd008e000873506a62b9402e88f115da000c99f92ab124202642b188bb117a230414993ab100e205442e882f0c9a1a6485d8161085e169c099812d01d618140af40198002007c00580190043005c03c40198032002a00fc001005a0054019800b180200dc5548019800601cc45d9190802f000c004400b802e0054018800a802f05240008015002e006424e802d00c2401200bc01500620074005c00b006e0ae425a801f17721b4c58483b1002d007e0008037057212d401680c916ee2dcc20b86d30dae026c580401d8112027401a400b8016014400a86d300b1002e08584b5003a026c36b82df001500762a28016803742ec402880720be204441492ab21a6511c216842f000614bc187820101d602a436e40198002009a003d0bb100e20a4402881120be511c1da90d32556056c2978315085a022c2174001800200fc5204001805a02c401780190002188c00d828900a602bc6d08061006e007c003805d0da2017a003c5ef000e) (ReplayFast.packedGroup 3 0x7e01b8af6803700040228559005e0372009c03306a61cc43688ad50bf60254055866f273d002600d8032800f00540278016800b013c0014001809e005402280030002001401b8022800b00040018019002e002c016802100121b5c04d86d3003d000601680370016005c001800114e62bec60b8131001a108c00340018066002c00b800300024e7c8df8e47013e50f40fd852f061e03ac03389b101e900060058353006e000c13380011692004c54a400184be107c080803700060014085836115ee000402a402580020092017c03f008d00ae00084308053000403c40278002334a011c00115cd00860008c02803f)) (q (ReplayFast.packedGroup 2 0x6a010c045000a005401b8afa8033006400dc04f0015006600a83710006006c022801880370dc400186d1008a009a007c075008a006c00280210062073c011800f009e002600a80811a4a002c0128008801f00542fd804f0016003c00b4023805211140154021802a0014018801f006e2bec011801308a9) (q (ReplayFast.packedGroup 1 0xe001804f000d000e027800b0062000c00c80370025001e00a800f002e002c0088018800700b40038015009e000c0228c16800f00640108007001a) (ReplayFast.packedGroup 0 0x114002804f000200740018009003d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30570 : (runProg 6 (evenMask 217) (s30570,get4 s30570 0) p30570).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h44 h46 h54 h63 h64 h78 h84 h102 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s30570 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,(R Z7769 u31 31),(R u1 Z3 1)⟩,⟨(R u7 Z723 7),(R Z4515 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1535 126),Z5467,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u63 Z2413 63),(R (R Z6846 u28 28) u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩⟩,⟨⟨(R Z166 u20 20),Z3789,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z904 84),Z4702,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1724,Z5612,Z1724,Z1724⟩,⟨(R Z2611 u118 118),Z7026,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z368 71),Z4195,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1124 u118 118),Z5193,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1871,Z5774,Z1871,Z1871⟩,⟨(R u57 Z2947 57),(R (R Z7303 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z544,Z4339,Z544,Z544⟩,⟨Z1336,Z5340,Z1336,Z1336⟩,⟨(R u121 Z2128 121),Z6426,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3320,(R Z7590 u28 28),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3595,(R (R Z7794 u31 31) u116 116),(R u65 Z25 65)⟩,⟨Z777,(R Z4536 u102 102),Z777,Z777⟩,⟨(R Z1601 u127 127),Z5514,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2453 u127 127),Z6869,(R Z2453 u127 127),(R Z2453 u127 127)⟩⟩,⟨⟨(R Z269 u14 14),Z3854,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u84 Z947 84),Z4799,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1761 u102 102),(R Z5654 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2657,(R (R (R Z7141 u31 31) u44 44) u108 108),Z2657,Z2657⟩⟩,⟨⟨(R u65 Z428 65),Z4230,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1171 71),Z5228,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1984 7),Z5826,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7386 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z586,Z4375,Z586,Z586⟩,⟨Z1379,(R Z5363 u102 102),Z1379,Z1379⟩,⟨Z2202,(R Z6578 u31 31),Z2202,Z2202⟩,⟨Z3355,(R (R Z7639 u44 44) u108 108),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3651,(R (R Z7829 u44 44) u108 108),(R u1 Z41 1)⟩,⟨(R u1 Z814 1),Z4584,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1641,(R Z5540 u102 102),Z1641,Z1641⟩,⟨Z2504,(R Z6930 u116 116),Z2504,Z2504⟩⟩,⟨⟨(R u71 Z320 71),Z3886,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z4832,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1794,Z5680,Z1794,Z1794⟩,⟨(R u117 Z2758 117),(R (R Z7198 u44 44) u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4270 u102 102),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5259 u102 102),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u71 Z2022 71),Z6018,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3059 121),Z7462,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4415,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1427,Z5391,Z1427,Z1427⟩,⟨Z2295,(R Z6738 u28 28),Z2295,Z2295⟩,⟨Z3422,(R Z7702 u31 31),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z87,Z3733,Z87,Z87⟩,⟨Z869,Z4649,Z869,Z869⟩,⟨Z1680,Z5590,Z1680,Z1680⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6992 u28 28) u31 31),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4014,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1076,Z4860,Z1076,Z1076⟩,⟨Z1830,(R Z5726 u102 102),Z1830,Z1830⟩,⟨(R u120 (R u117 Z2854 117) 120),(R (R (R Z7261 u31 31) u44 44) u108 108),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨Z512,Z4294,Z512,Z512⟩,⟨(R u121 Z1270 121),Z5286,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2083,(R (R Z6278 u44 44) u108 108),Z2083,Z2083⟩,⟨(R u126 Z3206 126),Z7506,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u78 Z692 78),(R Z4469 u102 102),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),Z5437,(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R Z2345 u125 125),Z6787,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3489,(R Z7748 u28 28),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3566,(R Z7776 u31 31),(R u1 Z7 1)⟩,⟨(R u71 Z740 71),(R Z4520 u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5475,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2423,(R (R (R Z6852 u31 31) u44 44) u108 108),Z2423,Z2423⟩⟩,⟨⟨(R u84 Z187 84),Z3800,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z908,Z4772,Z908,Z908⟩,⟨Z1733,Z5620,Z1733,Z1733⟩,⟨Z2616,Z7062,Z2616,Z2616⟩⟩,⟨⟨Z387,(R Z4209 u102 102),Z387,Z387⟩,⟨(R Z1128 u118 118),Z5199,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u117 Z1914 117),Z5790,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2952 121),(R (R Z7339 u44 44) u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z548,Z4343,Z548,Z548⟩,⟨Z1341,Z5344,Z1341,Z1341⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6442 u116 116),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3325,(R Z7596 u28 28),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3615,(R Z7801 u116 116),(R u65 Z29 65)⟩,⟨(R u78 Z785 78),(R Z4548 u102 102),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R Z1605 u127 127),Z5522,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R Z6874 u44 44) u108 108),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R Z296 u102 102),Z3861,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z969,Z4807,Z969,Z969⟩,⟨Z1765,(R Z5658 u102 102),Z1765,Z1765⟩,⟨(R Z2661 u116 116),(R Z7156 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z440,Z4235,Z440,Z440⟩,⟨Z1182,Z5237,Z1182,Z1182⟩,⟨(R u7 Z1992 7),Z5845,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3021 57),Z7405,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z595 u108 108),Z4386,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1388,(R Z5367 u102 102),Z1388,Z1388⟩,⟨(R Z2212 u44 44),Z6610,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3375,(R (R (R Z7648 u28 28) u44 44) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3666,(R (R (R Z7844 u44 44) u108 108) u116 116),(R u1 Z45 1)⟩,⟨(R u1 Z823 1),Z4595,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1649,Z5553,Z1649,Z1649⟩,⟨(R u57 Z2509 57),(R Z6950 u31 31),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z325 71),Z3986,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4840,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1813,Z5693,Z1813,Z1813⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7218 u31 31),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z479 78),Z4276,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u84 Z1225 84),(R Z5263 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2035,Z6102,Z2035,Z2035⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7472 u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z644,(R Z4428 u102 102),Z644,Z644⟩,⟨(R u84 Z1431 84),Z5401,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6755 u31 31),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3428,(R (R (R Z7728 u44 44) u108 108) u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3741,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,Z4654,Z884,Z884⟩,⟨(R u65 Z1695 65),Z5596,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2564,(R (R (R Z6997 u28 28) u44 44) u108 108),Z2564,Z2564⟩⟩,⟨⟨(R u7 Z341 7),Z4019,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1082,Z4868,Z1082,Z1082⟩,⟨(R Z1839 u44 44),(R Z5736 u102 102),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u120 Z2914 120),(R (R Z7268 u44 44) u108 108),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z519,Z4315,Z519,Z519⟩,⟨(R u121 Z1277 121),Z5296,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),Z6326,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z7522 u28 28) u31 31),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u78 Z699 78),Z4478,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1475,Z5446,Z1475,Z1475⟩,⟨(R u126 (R u78 Z2384 78) 126),(R (R Z6814 u44 44) u108 108),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3500,(R Z7753 u28 28),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3572,(R Z7782 u31 31),(R u1 Z16 1)⟩,⟨(R u71 Z748 71),(R Z4526 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1580,Z5486,Z1580,Z1580⟩,⟨Z2432,Z6857,Z2432,Z2432⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3825,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z917,Z4776,Z917,Z917⟩,⟨Z1741,Z5630,Z1741,Z1741⟩,⟨Z2621,(R (R Z7091 u44 44) u108 108),Z2621,Z2621⟩⟩,⟨⟨(R u1 Z398 1),Z4214,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),Z5206,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1928,Z5800,Z1928,Z1928⟩,⟨(R u121 Z2957 121),(R (R (R Z7358 u28 28) u44 44) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4350,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5352 u102 102),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2171,(R Z6526 u116 116),Z2171,Z2171⟩,⟨Z3333,(R Z7602 u31 31),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3620,(R (R (R Z7813 u44 44) u108 108) u116 116),(R u65 Z33 65)⟩,⟨(R u78 Z796 78),Z4561,(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z5526,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2488,(R (R Z6880 u44 44) u108 108),Z2488,Z2488⟩⟩,⟨⟨(R u7 Z305 7),Z3866,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1001 84),Z4817,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1776,Z5665,Z1776,Z1776⟩,⟨Z2665,(R (R Z7167 u44 44) u108 108),Z2665,Z2665⟩⟩,⟨⟨Z456,Z4254,Z456,Z456⟩,⟨(R (R Z1204 u20 20) u56 56),Z5241,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u71 Z2007 71),Z5970,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7428,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z599,Z4392,Z599,Z599⟩,⟨Z1392,Z5377,Z1392,Z1392⟩,⟨Z2232,Z6650,Z2232,Z2232⟩,⟨Z3385,Z7673,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3707,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z845 65),Z4615,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1655,Z5567,Z1655,Z1655⟩,⟨(R u121 Z2535 121),Z6965,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3992,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1051,Z4844,Z1051,Z1051⟩,⟨Z1817,(R Z5711 u102 102),Z1817,Z1817⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z7249 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u78 Z484 78),Z4283,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1235,Z5271,Z1235,Z1235⟩,⟨(R Z2054 u56 56),Z6206,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7477 u116 116),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z681 78),Z4439,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1436,(R Z5420 u102 102),Z1436,Z1436⟩,⟨(R Z2321 u61 61),Z6759,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3441,(R (R Z7736 u28 28) u31 31),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3757,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z892 84),Z4668,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1703 65),(R Z5601 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u54 Z2572 54),(R Z7006 u31 31),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨Z360,Z4025,Z360,Z360⟩,⟨(R u54 Z1089 54),Z4877,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1848,Z5753,Z1848,Z1848⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R (R Z7279 u44 44) u108 108),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨Z526,(R Z4326 u102 102),Z526,Z526⟩,⟨Z1288,(R Z5316 u102 102),Z1288,Z1288⟩,⟨(R u121 Z2112 121),Z6346,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3302 126),(R Z7533 u31 31),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z703 78),Z4489,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1490,(R Z5455 u102 102),Z1490,Z1490⟩,⟨Z2401,(R (R Z6835 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3506,(R (R Z7757 u28 28) u116 116),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R Z7786 u31 31),(R u65 Z21 65)⟩,⟨Z758,(R Z4531 u102 102),Z758,Z758⟩,⟨Z1585,Z5497,Z1585,Z1585⟩,⟨(R Z2448 u127 127),Z6863,(R Z2448 u127 127),(R Z2448 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3837,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z940 u20 20),Z4786,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1754,Z5638,Z1754,Z1754⟩,⟨Z2629,(R Z7131 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u65 Z421 65),Z4223,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1163 71),Z5217,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u54 Z1936 54),Z5817,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7379 u44 44) u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z577,Z4364,Z577,Z577⟩,⟨Z1368,Z5356,Z1368,Z1368⟩,⟨(R Z2186 u108 108),(R (R (R Z6554 u28 28) u44 44) u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3341,(R (R Z7614 u44 44) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3641,(R (R Z7823 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u78 Z800 78),Z4566,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1637,(R Z5534 u102 102),Z1637,Z1637⟩,⟨Z2500,Z6920,Z2500,Z2500⟩⟩,⟨⟨(R u7 Z315 7),Z3881,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1008 84),Z4824,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1787,Z5672,Z1787,Z1787⟩,⟨Z2680,(R (R Z7184 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u78 Z467 78),Z4260,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u120 Z1212 120),Z5250,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2016 71),Z5998,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3046 121),(R (R (R Z7449 u28 28) u44 44) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u78 Z626 78),Z4397,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1423,Z5384,Z1423,Z1423⟩,⟨(R Z2238 u108 108),(R Z6702 u116 116),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3397,(R Z7691 u28 28),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z854 65),Z4625,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),Z5579,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6978 u44 44) u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4002,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u117 Z1058 117),(R Z4852 u102 102),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1822,(R Z5719 u102 102),Z1822,Z1822⟩,⟨(R u63 Z2842 63),(R Z7254 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z496,Z4287,Z496,Z496⟩,⟨(R u57 Z1245 57),Z5278,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u120 Z2073 120),(R Z6226 u116 116),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u126 Z3200 126),(R Z7491 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u78 Z687 78),Z4447,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u84 Z1440 84),Z5433,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2336,(R Z6770 u31 31),Z2336,Z2336⟩,⟨Z3469,(R Z7742 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3762,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z899,Z4685,Z899,Z899⟩,⟨Z1714,Z5608,Z1714,Z1714⟩,⟨(R Z2584 u58 58),(R (R Z7018 u44 44) u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z364 71),Z4042,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1104,Z4887,Z1104,Z1104⟩,⟨(R Z1866 u108 108),Z5762,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u57 Z2940 57),(R Z7285 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z538,Z4331,Z538,Z538⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5322,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2121 121),Z6390,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3306 126),Z7554,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4493,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1498 u125 125),(R Z5459 u102 102),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2406,(R Z6842 u28 28),Z2406,Z2406⟩,⟨Z3522,(R (R (R Z7763 u28 28) u44 44) u108 108),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,(R Z7770 u31 31),(R u1 Z4 1)⟩,⟨(R u71 Z733 71),(R Z4516 u102 102),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5468,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u63 Z2417 63),(R Z6848 u31 31),(R u63 Z2417 63),(R u63 Z2417 63)⟩⟩,⟨⟨(R u84 Z183 84),Z3793,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z905 84),Z4704,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1726,Z5615,Z1726,Z1726⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R (R Z7032 u44 44) u108 108) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z369 71),Z4199,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1125 u118 118),Z5195,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z1894 u53 53),Z5777,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7314,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z545,Z4340,Z545,Z545⟩,⟨Z1337,(R Z5341 u102 102),Z1337,Z1337⟩,⟨Z2131,Z6430,Z2131,Z2131⟩,⟨Z3321,(R (R (R Z7593 u28 28) u44 44) u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3596,Z7798,(R u65 Z26 65)⟩,⟨Z778,(R Z4545 u102 102),Z778,Z778⟩,⟨(R Z1602 u127 127),Z5515,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2454,(R (R Z6870 u44 44) u108 108),Z2454,Z2454⟩⟩,⟨⟨Z270,Z3858,Z270,Z270⟩,⟨(R u84 Z948 84),Z4800,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1762,(R Z5655 u102 102),Z1762,Z1762⟩,⟨Z2658,(R (R Z7148 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z430 65),Z4231,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),Z5229,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1986 7),Z5830,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3018,Z7387,Z3018,Z3018⟩⟩,⟨⟨Z589,(R Z4379 u102 102),Z589,Z589⟩,⟨Z1381,(R Z5364 u102 102),Z1381,Z1381⟩,⟨Z2204,(R (R (R Z6586 u31 31) u44 44) u108 108),Z2204,Z2204⟩,⟨Z3357,(R (R Z7643 u28 28) u31 31),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3654,(R Z7835 u116 116),(R u1 Z42 1)⟩,⟨(R u1 Z817 1),Z4590,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1642,Z5544,Z1642,Z1642⟩,⟨(R Z2505 u108 108),Z6931,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u71 Z321 71),Z3895,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z4833,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1796,Z5681,Z1796,Z1796⟩,⟨(R u117 Z2761 117),Z7209,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z476,(R Z4271 u102 102),Z476,Z476⟩,⟨Z1222,(R Z5260 u102 102),Z1222,Z1222⟩,⟨(R u71 Z2023 71),(R Z6022 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3060 121),(R (R Z7464 u44 44) u108 108),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4416,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u84 Z1428 84),Z5395,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2308,Z6742,Z2308,Z2308⟩,⟨Z3424,(R (R Z7708 u44 44) u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z88,Z3735,Z88,Z88⟩,⟨Z873,Z4650,Z873,Z873⟩,⟨(R u65 Z1689 65),Z5591,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z6993 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z338 7),Z4016,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1077,Z4861,Z1077,Z1077⟩,⟨Z1831,(R Z5730 u102 102),Z1831,Z1831⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7262 u31 31),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨Z514,Z4306,Z514,Z514⟩,⟨(R u121 Z1271 121),Z5287,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2086 57),Z6282,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3209 126),(R (R Z7508 u44 44) u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u78 Z693 78),(R Z4470 u102 102),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),Z5438,(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R Z2346 u125 125),(R (R Z6789 u44 44) u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3491,(R Z7749 u28 28),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3568,(R (R (R Z7778 u31 31) u44 44) u108 108),(R u1 Z10 1)⟩,⟨(R u71 Z742 71),(R Z4521 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1544 126),Z5479,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2428,(R Z6853 u31 31),Z2428,Z2428⟩⟩,⟨⟨Z189,Z3821,Z189,Z189⟩,⟨Z909,(R Z4773 u102 102),Z909,Z909⟩,⟨Z1735,Z5625,Z1735,Z1735⟩,⟨Z2617,(R Z7072 u28 28),Z2617,Z2617⟩⟩,⟨⟨(R u1 Z389 1),(R Z4210 u102 102),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1132 7),Z5200,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1919 u102 102),Z5794,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2953 121),(R Z7355 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z551,Z4346,Z551,Z551⟩,⟨Z1355,Z5345,Z1355,Z1355⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6446,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3326,(R Z7598 u31 31),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3616,(R (R Z7808 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u78 Z787 78),Z4554,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1606,Z5523,Z1606,Z1606⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6876 u116 116),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z302 7),Z3862,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z997 84),Z4808,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1770,(R Z5661 u102 102),Z1770,Z1770⟩,⟨(R Z2662 u116 116),(R (R Z7159 u44 44) u108 108),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z443,Z4246,Z443,Z443⟩,⟨Z1184,Z5238,Z1184,Z1184⟩,⟨(R u7 Z1995 7),Z5855,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),(R Z7413 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z596 u108 108),Z4387,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1389,(R Z5371 u102 102),Z1389,Z1389⟩,⟨(R Z2213 u44 44),(R (R Z6614 u44 44) u108 108),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3378,(R Z7649 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z61,Z3689,(R (R (R Z7849 u44 44) u108 108) u116 116),Z61⟩,⟨(R u1 Z825 1),Z4598,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1650,Z5554,Z1650,Z1650⟩,⟨(R u57 Z2516 57),Z6953,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u71 Z326 71),Z3988,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1023,Z4841,Z1023,Z1023⟩,⟨Z1814,Z5696,Z1814,Z1814⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R Z7223 u44 44) u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨Z481,Z4278,Z481,Z481⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5266 u102 102),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2041,Z6174,Z2041,Z2041⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7474,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z651,Z4432,Z651,Z651⟩,⟨Z1432,Z5403,Z1432,Z1432⟩,⟨(R (R Z2318 u46 46) u61 61),Z6756,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3430,(R (R Z7733 u28 28) u31 31),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3752,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z887 u20 20),Z4665,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1698 65),(R Z5598 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u54 Z2566 54),(R Z7002 u31 31),(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u7 Z342 7),Z4020,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u54 Z1083 54),Z4869,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z1842 u44 44),(R Z5738 u102 102),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u120 Z2924 120),(R Z7270 u116 116),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z522,Z4316,Z522,Z522⟩,⟨(R u121 Z1279 121),Z5298,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2097 57),(R (R Z6334 u44 44) u108 108),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z7524 u28 28),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u78 Z700 78),Z4480,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1476,Z5447,Z1476,Z1476⟩,⟨(R u126 Z2386 126),(R Z6820 u31 31),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3501,(R Z7754 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3574,(R (R (R Z7783 u31 31) u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u71 Z749 71),(R Z4527 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1581,Z5488,Z1581,Z1581⟩,⟨Z2434,Z6858,Z2434,Z2434⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3830,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z932,Z4778,Z932,Z932⟩,⟨Z1746,Z5632,Z1746,Z1746⟩,⟨Z2623,(R Z7098 u31 31),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z402 1),Z4215,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1145 7),(R Z5211 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u54 Z1930 54),Z5802,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u121 Z2961 121),(R Z7364 u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z573,Z4352,Z573,Z573⟩,⟨(R (R Z1364 u28 28) u31 31),Z5353,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2180,(R (R Z6534 u28 28) u31 31),Z2180,Z2180⟩,⟨Z3334,(R (R Z7603 u31 31) u116 116),Z3334,Z3334⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3627,(R Z7815 u116 116),(R u65 Z34 65)⟩,⟨(R u78 Z797 78),Z4562,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5527,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2489,(R Z6908 u31 31),Z2489,Z2489⟩⟩,⟨⟨(R u7 Z306 7),Z3868,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1002 84),Z4818,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1777,Z5666,Z1777,Z1777⟩,⟨Z2668,(R (R (R Z7168 u44 44) u108 108) u116 116),Z2668,Z2668⟩⟩,⟨⟨Z460,Z4255,Z460,Z460⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5247 u102 102),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u71 Z2010 71),Z5974,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3032 57),(R (R Z7444 u28 28) u31 31),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z611,Z4393,Z611,Z611⟩,⟨Z1393,Z5380,Z1393,Z1393⟩,⟨Z2233,(R (R Z6658 u44 44) u108 108),Z2233,Z2233⟩,⟨Z3386,(R (R Z7674 u44 44) u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3708,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z847 65),Z4621,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1656,Z5570,Z1656,Z1656⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6972 u28 28),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z330 71),Z3994,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u117 Z1053 117),Z4847,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1818,(R Z5712 u102 102),Z1818,Z1818⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7250 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u78 Z485 78),Z4284,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R u57 Z1239 57),Z5272,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2055 u56 56),Z6214,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R Z3119 u116 116),Z7478,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u78 Z683 78),Z4442,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u84 Z1437 84),Z5424,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2323,(R (R Z6760 u44 44) u108 108),Z2323,Z2323⟩,⟨Z3443,(R (R (R (R Z7737 u28 28) u31 31) u44 44) u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3758,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z894 84),Z4673,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1704 65),(R Z5602 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u54 Z2573 54),Z7010,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u71 Z361 71),Z4026,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u54 Z1092 54),Z4878,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1851,Z5754,Z1851,Z1851⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7280,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨Z529,(R Z4327 u102 102),Z529,Z529⟩,⟨Z1296,Z5317,Z1296,Z1296⟩,⟨(R u121 Z2115 121),Z6350,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3303 126),(R (R (R Z7535 u31 31) u44 44) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z704 78),Z4490,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R Z1495 u125 125),(R Z5456 u102 102),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2402,(R (R Z6839 u28 28) u31 31),Z2402,Z2402⟩,⟨Z3517,(R Z7758 u28 28),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R (R (R Z7787 u31 31) u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z764,(R Z4532 u102 102),Z764,Z764⟩,⟨Z1590,Z5501,Z1590,Z1590⟩,⟨(R Z2450 u127 127),Z6864,(R Z2450 u127 127),(R Z2450 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3839,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z943,(R Z4788 u102 102),Z943,Z943⟩,⟨Z1758,Z5641,Z1758,Z1758⟩,⟨Z2632,(R (R (R Z7133 u28 28) u44 44) u108 108),Z2632,Z2632⟩⟩,⟨⟨(R u65 Z422 65),Z4226,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1165 71),Z5220,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1937,Z5818,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7383,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z578,Z4371,Z578,Z578⟩,⟨Z1370,Z5357,Z1370,Z1370⟩,⟨Z2187,(R Z6558 u28 28),Z2187,Z2187⟩,⟨Z3351,(R (R Z7619 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R Z7825 u116 116),(R u1 Z38 1)⟩,⟨Z801,Z4567,Z801,Z801⟩,⟨Z1638,(R Z5535 u102 102),Z1638,Z1638⟩,⟨(R Z2501 u108 108),(R Z6922 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u7 Z317 7),Z3882,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1010 84),Z4826,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1788,Z5673,Z1788,Z1788⟩,⟨(R (R Z2691 u20 20) u56 56),(R Z7192 u28 28),(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨Z469,Z4263,Z469,Z469⟩,⟨(R u120 (R u84 Z1215 84) 120),Z5252,(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u71 Z2018 71),Z6006,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3047 121),(R Z7450 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u78 Z628 78),Z4399,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1424,Z5385,Z1424,Z1424⟩,⟨(R Z2239 u108 108),(R Z6722 u31 31),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3412,(R Z7692 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3716,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z856 65),Z4627,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1666 1),(R Z5587 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),(R Z6982 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z334,(R Z4006 u102 102),Z334,Z334⟩,⟨(R u117 Z1064 117),(R Z4853 u102 102),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1824,(R Z5720 u102 102),Z1824,Z1824⟩,⟨(R u63 Z2843 63),(R (R Z7255 u28 28) u116 116),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z499,Z4289,Z499,Z499⟩,⟨(R u57 Z1248 57),Z5279,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u120 Z2075 120),Z6230,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z3202 126),(R Z7492 u31 31),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u78 Z689 78),Z4452,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1443,Z5434,Z1443,Z1443⟩,⟨Z2339,Z6773,Z2339,Z2339⟩,⟨Z3470,(R Z7743 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z163,Z3763,Z163,Z163⟩,⟨(R u84 Z901 84),Z4686,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1717,Z5609,Z1717,Z1717⟩,⟨Z2596,Z7022,Z2596,Z2596⟩⟩,⟨⟨(R u71 Z365 71),Z4043,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1105,Z4889,Z1105,Z1105⟩,⟨(R (R Z1868 u108 108) u116 116),Z5768,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u57 Z2941 57),(R (R Z7287 u44 44) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z540,Z4334,Z540,Z540⟩,⟨Z1317,(R Z5329 u102 102),Z1317,Z1317⟩,⟨(R u121 Z2123 121),(R Z6394 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3317,(R (R (R Z7562 u44 44) u108 108) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z714 7),Z4494,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1499 u125 125),(R Z5462 u102 102),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u63 Z2407 63),(R Z6843 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3524,(R (R (R (R Z7764 u28 28) u44 44) u108 108) u116 116),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,(R (R (R Z7772 u31 31) u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u71 Z736 71),(R Z4518 u102 102),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1539 126),Z5473,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u63 Z2418 63),(R Z6849 u31 31),(R u63 Z2418 63),(R u63 Z2418 63)⟩⟩,⟨⟨(R u84 Z184 84),Z3794,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z906 84),Z4768,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1729,Z5617,Z1729,Z1729⟩,⟨Z2613,(R Z7043 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z370 71),Z4203,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1126 u118 118),Z5196,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u117 Z1909 117),Z5781,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2949 121),(R Z7323 u31 31),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z546,Z4341,Z546,Z546⟩,⟨Z1339,Z5342,Z1339,Z1339⟩,⟨Z2136,(R (R Z6434 u44 44) u108 108),Z2136,Z2136⟩,⟨Z3322,(R Z7594 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3613,(R (R Z7799 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R Z779 u14 14),(R Z4546 u102 102),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1603 u127 127),Z5516,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2463,Z6871,Z2463,Z2463⟩⟩,⟨⟨(R u78 Z287 78),Z3859,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u84 Z950 84),(R Z4802 u102 102),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1763 u102 102),(R Z5656 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2659,Z7152,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z431 65),Z4232,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1174 71),Z5233,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1987 7),Z5838,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7392 u44 44) u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z593,(R Z4380 u102 102),Z593,Z593⟩,⟨Z1385,(R Z5365 u102 102),Z1385,Z1385⟩,⟨Z2207,(R (R Z6594 u31 31) u116 116),Z2207,Z2207⟩,⟨Z3359,(R Z7646 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3656,Z7836,(R u1 Z43 1)⟩,⟨(R u1 Z819 1),Z4591,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1643,Z5545,Z1643,Z1643⟩,⟨(R Z2506 u108 108),Z6940,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u71 Z322 71),Z3939,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4836,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1799,Z5687,Z1799,Z1799⟩,⟨(R u117 Z2764 117),(R (R Z7211 u44 44) u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u78 Z477 78),Z4274,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u120 Z1223 120),(R Z5261 u102 102),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2030,Z6026,Z2030,Z2030⟩,⟨(R Z3069 u127 127),Z7468,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z637,Z4422,Z637,Z637⟩,⟨(R u84 Z1429 84),Z5397,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2310,(R (R Z6744 u44 44) u108 108),Z2310,Z2310⟩,⟨Z3425,(R (R Z7714 u44 44) u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3737,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z881,Z4651,Z881,Z881⟩,⟨(R u65 Z1692 65),Z5592,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u54 Z2561 54),(R Z6995 u28 28),(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u7 Z339 7),Z4017,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1079,Z4862,Z1079,Z1079⟩,⟨Z1834,(R Z5732 u102 102),Z1834,Z1834⟩,⟨(R u120 Z2912 120),(R (R Z7263 u31 31) u116 116),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨Z515,Z4307,Z515,Z515⟩,⟨(R u121 Z1274 121),Z5290,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u57 Z2089 57),Z6294,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7513 u31 31),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u78 Z695 78),Z4474,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5443 u102 102),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R u126 Z2377 126),(R (R Z6802 u44 44) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3495,(R (R (R Z7750 u28 28) u44 44) u108 108),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3569,(R Z7779 u31 31),(R u1 Z14 1)⟩,⟨(R u71 Z745 71),(R Z4523 u102 102),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z5481,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2429,(R (R Z6854 u31 31) u116 116),Z2429,Z2429⟩⟩,⟨⟨Z194,Z3823,Z194,Z194⟩,⟨Z910,Z4774,Z910,Z910⟩,⟨Z1737,Z5626,Z1737,Z1737⟩,⟨Z2619,Z7076,Z2619,Z2619⟩⟩,⟨⟨(R u1 Z392 1),(R Z4211 u102 102),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1135 7),Z5201,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1925,Z5796,Z1925,Z1925⟩,⟨(R u121 Z2955 121),(R Z7356 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z557,Z4347,Z557,Z557⟩,⟨Z1361,Z5346,Z1361,Z1361⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6478 u44 44) u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3327,(R Z7599 u31 31),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3618,(R Z7810 u116 116),(R u65 Z31 65)⟩,⟨(R u78 Z788 78),Z4555,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5524,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z6878 u44 44) u108 108),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z303 7),Z3863,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z998 84),(R Z4815 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1771,Z5663,Z1771,Z1771⟩,⟨(R Z2663 u116 116),Z7162,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z450,Z4247,Z450,Z450⟩,⟨Z1196,Z5239,Z1196,Z1196⟩,⟨(R u7 Z1996 7),Z5962,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7419 u44 44) u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z597 u108 108),Z4388,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1390,Z5375,Z1390,Z1390⟩,⟨(R Z2214 u44 44),(R Z6622 u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3382,(R Z7654 u31 31),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,(R (R (R Z7851 u44 44) u108 108) u116 116),(R u65 Z62 65)⟩,⟨(R u65 Z840 65),Z4602,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1651,Z5560,Z1651,Z1651⟩,⟨(R u57 Z2521 57),(R (R Z6955 u44 44) u108 108),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u71 Z327 71),Z3989,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1046 u53 53),Z4842,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1815,(R Z5708 u102 102),Z1815,Z1815⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7232,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨Z482,Z4279,Z482,Z482⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5268,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R Z2051 u56 56),Z6178,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7475 u44 44) u108 108),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4434,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u84 Z1434 84),Z5406,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6757,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3433,(R (R Z7734 u28 28) u31 31),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3754,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z888 u20 20),Z4666,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u65 Z1700 65),(R Z5599 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u54 Z2567 54),(R Z7003 u31 31),(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u7 Z343 7),Z4022,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u54 Z1086 54),Z4870,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R Z1843 u44 44),(R Z5741 u102 102),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R (R Z7274 u44 44) u108 108),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨Z523,Z4320,Z523,Z523⟩,⟨(R u121 Z1280 121),Z5301,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2099 57),Z6338,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z7525 u28 28),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u78 Z701 78),Z4482,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1484,Z5448,Z1484,Z1484⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6823,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3503,(R (R (R Z7755 u28 28) u44 44) u108 108),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R Z7784 u31 31),(R u65 Z19 65)⟩,⟨(R u71 Z751 71),(R Z4529 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1582,Z5492,Z1582,Z1582⟩,⟨Z2438,(R (R Z6859 u44 44) u108 108),Z2438,Z2438⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3833,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z935,Z4779,Z935,Z935⟩,⟨Z1752,Z5633,Z1752,Z1752⟩,⟨Z2625,(R Z7108 u28 28),Z2625,Z2625⟩⟩,⟨⟨(R u65 Z415 65),Z4217,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),Z5214,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1931,Z5805,Z1931,Z1931⟩,⟨(R u121 Z2962 121),(R (R Z7373 u44 44) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z574,Z4362,Z574,Z574⟩,⟨(R Z1365 u28 28),Z5354,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2183 u108 108),(R Z6538 u28 28),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3337,(R (R Z7608 u44 44) u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7818,Z35⟩,⟨(R u78 Z798 78),Z4563,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1633,(R Z5532 u102 102),Z1633,Z1633⟩,⟨Z2490,Z6911,Z2490,Z2490⟩⟩,⟨⟨(R u7 Z308 7),Z3875,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z1004 84),Z4820,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1779,Z5667,Z1779,Z1779⟩,⟨Z2669,Z7181,Z2669,Z2669⟩⟩,⟨⟨(R Z461 u14 14),Z4256,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5248,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u71 Z2012 71),Z5978,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3033 57),(R Z7446 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z620 u14 14),Z4394,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1421,Z5382,Z1421,Z1421⟩,⟨(R Z2236 u108 108),(R (R Z6690 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3388,(R Z7676 u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z849 65),Z4622,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1658,Z5572,Z1658,Z1658⟩,⟨(R u121 Z2541 121),(R Z6973 u31 31),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z331 71),Z3996,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1054,(R Z4850 u102 102),Z1054,Z1054⟩,⟨Z1819,(R Z5715 u102 102),Z1819,Z1819⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7251 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z490,Z4285,Z490,Z490⟩,⟨(R u57 Z1242 57),Z5275,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2061,(R (R Z6218 u44 44) u108 108),Z2061,Z2061⟩,⟨(R Z3120 u108 108),(R (R Z7483 u44 44) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u78 Z684 78),Z4443,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u84 Z1438 84),Z5425,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2332,(R Z6762 u116 116),Z2332,Z2332⟩,⟨Z3445,(R (R (R Z7739 u28 28) u31 31) u116 116),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z141,Z3759,Z141,Z141⟩,⟨Z895,Z4674,Z895,Z895⟩,⟨Z1706,(R Z5603 u102 102),Z1706,Z1706⟩,⟨Z2576,(R (R Z7012 u44 44) u108 108),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z362 71),Z4027,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u54 Z1095 54),Z4883,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1857,Z5755,Z1857,Z1857⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z7282,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨Z531,(R Z4328 u102 102),Z531,Z531⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5320,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2117 121),Z6374,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7548 u44 44) u108 108),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨Z705,Z4491,Z705,Z705⟩,⟨(R Z1496 u125 125),(R Z5457 u102 102),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2403,(R Z6840 u28 28),Z2403,Z2403⟩,⟨Z3519,(R (R (R Z7759 u28 28) u44 44) u108 108),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R (R (R Z7791 u31 31) u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z768,(R Z4534 u102 102),Z768,Z768⟩,⟨Z1591,(R Z5510 u102 102),Z1591,Z1591⟩,⟨(R Z2451 u127 127),(R (R Z6865 u44 44) u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3840,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z944 84),Z4792,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1759 u102 102),Z5645,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2634,(R Z7138 u31 31),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z424 65),Z4227,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1167 71),Z5223,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1977,Z5821,Z1977,Z1977⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7384 u44 44) u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z583,Z4372,Z583,Z583⟩,⟨Z1373,Z5358,Z1373,Z1373⟩,⟨(R Z2188 u108 108),(R (R Z6562 u28 28) u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3352,(R (R (R Z7628 u44 44) u108 108) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3645,(R (R Z7827 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z803,Z4582,Z803,Z803⟩,⟨Z1639,(R Z5536 u102 102),Z1639,Z1639⟩,⟨(R Z2502 u108 108),(R Z6923 u31 31),(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u71 Z318 71),Z3883,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1013 84),(R Z4827 u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1791,Z5674,Z1791,Z1791⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z7193 u31 31),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩⟩,⟨⟨Z470,Z4264,Z470,Z470⟩,⟨(R u120 Z1217 120),Z5253,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u71 Z2019 71),Z6010,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3048 121),(R Z7455 u31 31),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u78 Z629 78),Z4400,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u84 Z1425 84),Z5388,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2240 u108 108),Z6725,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3413,(R (R (R Z7693 u28 28) u44 44) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z859,Z4643,Z859,Z859⟩,⟨(R u1 Z1672 1),Z5588,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R Z6983 u31 31),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4010,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u117 Z1067 117),(R Z4854 u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1825,(R Z5723 u102 102),Z1825,Z1825⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7258 u31 31),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z503,Z4290,Z503,Z503⟩,⟨(R u121 Z1265 121),Z5280,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u120 Z2076 120),Z6246,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z3203 126),(R Z7502 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z690 78),Z4462,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1447,Z5435,Z1447,Z1447⟩,⟨(R Z2342 u125 125),(R (R Z6775 u44 44) u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3471,(R (R (R Z7744 u28 28) u44 44) u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3776,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z902 84),Z4687,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1720,Z5610,Z1720,Z1720⟩,⟨(R (R Z2607 u116 116) u118 118),(R (R Z7023 u44 44) u108 108),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z366 71),Z4044,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1107,Z4892,Z1107,Z1107⟩,⟨(R (R Z1869 u108 108) u116 116),Z5769,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u57 Z2945 57),(R (R (R Z7288 u44 44) u108 108) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z541,Z4336,Z541,Z541⟩,⟨Z1326,Z5332,Z1326,Z1326⟩,⟨(R u121 Z2125 121),Z6398,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3318,(R Z7569 u31 31),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z716 7),Z4506,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 Z1530 126),Z5465,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u63 Z2409 63),(R (R (R Z6844 u28 28) u44 44) u108 108),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3545,(R (R Z7766 u28 28) u116 116),Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,(R (R Z7774 u31 31) u116 116),(R u1 Z6 1)⟩,⟨(R u71 Z739 71),(R Z4519 u102 102),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1541 126),Z5474,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u63 Z2420 63),(R Z6850 u31 31),(R u63 Z2420 63),(R u63 Z2420 63)⟩⟩,⟨⟨(R u84 Z186 84),Z3799,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z907,Z4771,Z907,Z907⟩,⟨Z1732,Z5619,Z1732,Z1732⟩,⟨Z2614,(R (R Z7049 u44 44) u108 108),Z2614,Z2614⟩⟩,⟨⟨Z386,Z4206,Z386,Z386⟩,⟨(R Z1127 u118 118),(R Z5197 u102 102),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u117 Z1911 117),Z5789,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2951 121),Z7337,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z547,Z4342,Z547,Z547⟩,⟨Z1340,Z5343,Z1340,Z1340⟩,⟨Z2145,Z6438,Z2145,Z2145⟩,⟨Z3323,(R (R Z7595 u28 28) u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3614,Z7800,(R u65 Z28 65)⟩,⟨(R Z780 u14 14),(R Z4547 u102 102),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1604 u127 127),(R Z5521 u102 102),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6873,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z290 78),Z3860,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u84 Z952 84),Z4805,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1764 u102 102),(R Z5657 u102 102),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R Z2660 u116 116),(R (R Z7154 u44 44) u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z436,Z4234,Z436,Z436⟩,⟨(R u71 Z1175 71),(R Z5236 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1990 7),Z5841,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3020 57),(R (R (R Z7393 u44 44) u108 108) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z594 u108 108),Z4383,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1387,(R Z5366 u102 102),Z1387,Z1387⟩,⟨(R Z2210 u44 44),Z6602,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3373,(R Z7647 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3663,(R (R (R Z7838 u44 44) u108 108) u116 116),(R u1 Z44 1)⟩,⟨(R u1 Z821 1),Z4594,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1644,Z5552,Z1644,Z1644⟩,⟨Z2507,(R Z6949 u28 28),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z324 71),Z3983,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4838 u102 102),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1805,Z5688,Z1805,Z1805⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7217 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u78 Z478 78),Z4275,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u120 Z1224 120),(R Z5262 u102 102),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2032,Z6038,Z2032,Z2032⟩,⟨Z3071,(R (R Z7470 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨Z641,(R Z4427 u102 102),Z641,Z641⟩,⟨Z1430,Z5398,Z1430,Z1430⟩,⟨Z2313,(R Z6754 u28 28),Z2313,Z2313⟩,⟨Z3427,(R (R Z7719 u44 44) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3739,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,Z4653,Z882,Z882⟩,⟨(R u65 Z1694 65),Z5593,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2563,(R Z6996 u28 28),Z2563,Z2563⟩⟩,⟨⟨(R u7 Z340 7),Z4018,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u54 Z1080 54),Z4863,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1837,(R Z5733 u102 102),Z1837,Z1837⟩,⟨(R u120 Z2913 120),Z7267,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z518,Z4308,Z518,Z518⟩,⟨(R u121 Z1276 121),Z5292,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2091 57),Z6298,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7518 u44 44) u108 108),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u78 Z696 78),Z4476,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5445,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),(R Z6809 u31 31),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3498,(R (R Z7752 u28 28) u116 116),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3570,(R (R Z7780 u31 31) u116 116),(R u1 Z15 1)⟩,⟨(R u71 Z746 71),(R Z4525 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5482,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2431,Z6856,Z2431,Z2431⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3824,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z915,Z4775,Z915,Z915⟩,⟨Z1740,Z5627,Z1740,Z1740⟩,⟨Z2620,(R (R Z7078 u44 44) u108 108),Z2620,Z2620⟩⟩,⟨⟨(R u1 Z396 1),(R Z4212 u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1139 7),Z5202,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u54 Z1927 54),Z5797,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2956 121),(R Z7357 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z567 u28 28),Z4348,(R Z567 u28 28),(R Z567 u28 28)⟩,⟨(R (R Z1362 u28 28) u31 31),Z5347,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R Z6518 u44 44) u108 108),(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3328,(R (R (R Z7601 u31 31) u44 44) u108 108),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3619,(R (R Z7812 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u78 Z795 78),Z4559,(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5525,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2482,(R (R (R Z6879 u44 44) u108 108) u116 116),Z2482,Z2482⟩⟩,⟨⟨(R u7 Z304 7),Z3864,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z999 84),Z4816,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1773,Z5664,Z1773,Z1773⟩,⟨(R Z2664 u116 116),(R (R Z7163 u44 44) u108 108),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z454,Z4248,Z454,Z454⟩,⟨(R Z1203 u20 20),Z5240,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1997 7),Z5966,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7424 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z598 u108 108),Z4391,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1391,Z5376,Z1391,Z1391⟩,⟨Z2226,(R (R Z6638 u44 44) u108 108),Z2226,Z2226⟩,⟨Z3384,Z7667,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3696,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z843 65),Z4614,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1654,Z5566,Z1654,Z1654⟩,⟨(R u57 Z2522 57),(R Z6962 u31 31),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u71 Z328 71),Z3990,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1049 u53 53),Z4843,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1816,(R Z5710 u102 102),Z1816,Z1816⟩,⟨(R (R u117 Z2771 117) u125 125),(R (R Z7248 u28 28) u31 31),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u78 Z483 78),Z4280,(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u120 Z1228 120),Z5270,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2053 u56 56),Z6182,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7476,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4436,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u84 Z1435 84),Z5410,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6758,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3434,(R (R Z7735 u28 28) u31 31),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3756,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z891 84),Z4667,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1701 65),(R Z5600 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2570,(R (R (R Z7005 u31 31) u44 44) u108 108),Z2570,Z2570⟩⟩,⟨⟨(R u7 Z344 7),Z4023,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1088,Z4876,Z1088,Z1088⟩,⟨Z1845,(R Z5745 u102 102),Z1845,Z1845⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z7275,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z525,Z4322,Z525,Z525⟩,⟨Z1282,Z5305,Z1282,Z1282⟩,⟨(R u57 Z2100 57),(R Z6342 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7526 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u78 Z702 78),Z4486,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1487,(R Z5454 u102 102),Z1487,Z1487⟩,⟨(R u126 (R u78 Z2393 78) 126),(R (R Z6825 u44 44) u108 108),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3505,(R Z7756 u28 28),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3577,(R (R Z7785 u31 31) u116 116),(R u65 Z20 65)⟩,⟨Z754,(R Z4530 u102 102),Z754,Z754⟩,⟨Z1584,Z5494,Z1584,Z1584⟩,⟨Z2440,(R Z6861 u116 116),Z2440,Z2440⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3835,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z938 u20 20),Z4782,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1753,Z5636,Z1753,Z1753⟩,⟨Z2626,Z7112,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z418 65),Z4218,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1158 71),Z5216,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u54 Z1934 54),Z5809,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z2963 121),Z7377,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z575,Z4363,Z575,Z575⟩,⟨(R (R Z1366 u28 28) u31 31),Z5355,(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨(R Z2185 u108 108),(R Z6546 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3339,Z7609,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,(R (R Z7819 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u78 Z799 78),Z4565,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1634,(R Z5533 u102 102),Z1634,Z1634⟩,⟨Z2495,Z6919,Z2495,Z2495⟩⟩,⟨⟨(R u7 Z310 7),Z3880,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1007 84),Z4821,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1782,Z5670,Z1782,Z1782⟩,⟨Z2674,Z7182,Z2674,Z2674⟩⟩,⟨⟨(R Z462 u14 14),Z4259,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u84 Z1209 84),Z5249,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2013 71),(R Z5990 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3034 57),(R Z7447 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4395,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u84 Z1422 84),Z5383,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2237 u108 108),(R (R (R Z6694 u44 44) u108 108) u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3390,(R (R (R Z7683 u44 44) u108 108) u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z851 65),Z4623,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,Z5575,Z1659,Z1659⟩,⟨(R u121 Z2542 121),Z6976,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4000,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u117 Z1056 117),(R Z4851 u102 102),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1821,(R Z5718 u102 102),Z1821,Z1821⟩,⟨Z2825,(R (R (R Z7253 u28 28) u44 44) u108 108),Z2825,Z2825⟩⟩,⟨⟨Z493,Z4286,Z493,Z493⟩,⟨(R u57 Z1244 57),Z5277,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u120 Z2062 120),Z6222,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R (R Z7484 u44 44) u108 108) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u78 Z686 78),Z4445,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1439,(R Z5432 u102 102),Z1439,Z1439⟩,⟨Z2334,(R Z6769 u28 28),Z2334,Z2334⟩,⟨Z3446,(R Z7741 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z156,Z3760,Z156,Z156⟩,⟨Z897,Z4675,Z897,Z897⟩,⟨Z1712,(R Z5606 u102 102),Z1712,Z1712⟩,⟨(R u54 Z2579 54),Z7016,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u71 Z363 71),Z4030,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1103,Z4884,Z1103,Z1103⟩,⟨(R (R Z1865 u108 108) u116 116),Z5761,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u57 Z2939 57),(R (R Z7283 u44 44) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z535,Z4330,Z535,Z535⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5321,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2119 121),(R (R Z6386 u44 44) u108 108),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R (R Z7553 u44 44) u108 108),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4492,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1497 u125 125),(R Z5458 u102 102),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u63 Z2404 63),(R Z6841 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3521,(R (R Z7761 u28 28) u116 116),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,(R (R (R (R Z7792 u31 31) u44 44) u108 108) u116 116),(R u65 Z24 65)⟩,⟨Z775,(R Z4535 u102 102),Z775,Z775⟩,⟨Z1600,Z5513,Z1600,Z1600⟩,⟨(R Z2452 u127 127),(R Z6867 u116 116),(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R Z268 u14 14),Z3841,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z945 84),Z4793,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1760 u102 102),(R Z5653 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2637,(R Z7139 u31 31),Z2637,Z2637⟩⟩,⟨⟨(R u65 Z427 65),Z4229,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1169 71),(R Z5224 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1981 7),Z5823,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7385,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z584,Z4374,Z584,Z584⟩,⟨Z1374,Z5361,Z1374,Z1374⟩,⟨Z2189,(R Z6574 u31 31),Z2189,Z2189⟩,⟨Z3353,(R Z7634 u31 31),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,(R (R (R Z7828 u44 44) u108 108) u116 116),(R u1 Z40 1)⟩,⟨Z809,Z4583,Z809,Z809⟩,⟨Z1640,(R Z5537 u102 102),Z1640,Z1640⟩,⟨(R Z2503 u108 108),Z6926,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u71 Z319 71),Z3885,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1017 84),Z4830,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1793,Z5675,Z1793,Z1793⟩,⟨(R u117 Z2757 117),Z7196,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4266,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u84 Z1219 84),(R Z5258 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2021 71),(R (R Z6014 u44 44) u108 108),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3058 121),(R (R (R Z7457 u31 31) u44 44) u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u78 Z631 78),Z4414,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1426,Z5390,Z1426,Z1426⟩,⟨Z2241,(R (R Z6727 u44 44) u108 108),Z2241,Z2241⟩,⟨Z3415,(R (R (R Z7701 u31 31) u44 44) u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3722,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z864,Z4644,Z864,Z864⟩,⟨(R u1 Z1674 1),Z5589,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6988 u44 44) u108 108),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4011,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1070,(R Z4857 u102 102),Z1070,Z1070⟩,⟨Z1828,(R Z5725 u102 102),Z1828,Z1828⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7259 u31 31),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨Z509,Z4291,Z509,Z509⟩,⟨(R u121 Z1268 121),Z5285,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2078 u102 102),Z6270,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 Z3205 126),(R Z7503 u31 31),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u78 Z691 78),Z4464,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1464,Z5436,Z1464,Z1464⟩,⟨(R Z2344 u125 125),(R Z6783 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3472,(R (R Z7746 u28 28) u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3787,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z903 84),Z4688,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1723,Z5611,Z1723,Z1723⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7025 u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z367 71),Z4191,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1114,Z4896,Z1114,Z1114⟩,⟨(R (R Z1870 u108 108) u116 116),Z5772,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R u57 Z2946 57),Z7301,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z543,Z4338,Z543,Z543⟩,⟨Z1328,Z5334,Z1328,Z1328⟩,⟨(R u121 Z2126 121),Z6422,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,(R (R Z7588 u28 28) u31 31),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z720 7),Z4508,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1533 126),Z5466,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u63 Z2411 63),(R Z6845 u28 28),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3546,(R (R Z7768 u28 28) u116 116),Z3546,Z3546⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30570 ok30570)
