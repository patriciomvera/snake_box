import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s34227 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375425) (lf 8191237165519779430438) (lf 90117)) (node (lf 12819095707) (lf 810731499703140376) (lf 12819095707) (lf 12819095707)) (node (lf 1564735) (lf 12214681654) (lf 1564735) (lf 1564735)) (node (lf 6913024067) (lf 6272568601973985820684) (lf 6913024067) (lf 6913024067))) (node (node (lf 7379382255801213173892) (lf 3424633) (lf 1044949476047454278) (lf 7379382255801213173892)) (node (lf 12148056227) (lf 8486313007608072929308) (lf 12148056227) (lf 12148056227)) (node (lf 1876165) (lf 8855464086054305038408) (lf 1876165) (lf 1876165)) (node (lf 16712081641) (lf 6125039689778361270292) (lf 16712081641) (lf 16712081641))) (node (node (lf 7674638256168252833928) (lf 94567060160556) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 103915460059301) (lf 8412535047308448284716) (lf 103915460059301) (lf 103915460059301)) (node (lf 14027366541) (lf 8781280757807751200776) (lf 14027366541) (lf 14027366541)) (node (lf 679987) (lf 7674566193072293806102) (lf 679987) (lf 679987))) (node (node (lf 88520954929301) (lf 1116998269764829248) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959873587) (lf 8412616116499787612212) (lf 3959873587) (lf 3959873587)) (node (lf 12618104419007622332438) (lf 7305658325498614562824) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3211535) (lf 7010501426313609642016) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597573) (lf 3457353) (lf 7305766430581369323562) (lf 1597573)) (node (lf 53330676293657) (lf 1035911484024504344) (lf 53330676293657) (lf 53330676293657)) (node (lf 175926223028272) (lf 14362001466) (lf 175926223028272) (lf 175926223028272)) (node (lf 130307766132933) (lf 7305631306099873546252) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11611021453) (lf 125353386082315) (lf 11611021453) (lf 11611021453)) (node (lf 10846928735012479320070) (lf 963856087936090140) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127007083520195) (lf 125358687682646) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129856929895) (lf 7305658332095684329492) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 801725406134829203) (lf 864790088797028363) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3288719403) (lf 105564659515436) (lf 3288719403) (lf 3288719403)) (node (lf 6375989319) (lf 5903633718300100444168) (lf 6375989319) (lf 6375989319)) (node (lf 16577781975) (lf 8191102048734865047574) (lf 16577781975) (lf 16577781975))) (node (node (lf 10404098780955983101962) (lf 14362402902) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 846776247694688404) (lf 9150611980239078457396) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 15101255833) (lf 7674638242969750470664) (lf 15101255833) (lf 15101255833)) (node (lf 3424537) (lf 7305703374689027883040) (lf 3424537) (lf 3424537)))) (node (node (node (lf 2483134469) (lf 3162463) (lf 8781532981377116962864) (lf 2483134469)) (node (lf 8265006124671624773776) (lf 8412724187497681911832) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 141300197630113) (lf 16107044922) (lf 141300197630113) (lf 141300197630113)) (node (lf 128108608643271) (lf 8191147079233580695564) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1433745) (lf 1026904287253135384) (lf 1433745) (lf 1433745)) (node (lf 1450149) (lf 8412679153700431380508) (lf 1450149) (lf 1450149)) (node (lf 1477224663142137864) (lf 131956428636256) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1080995317645164718) (lf 1044939577087213588) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10537312389) (lf 1008906378532012039) (lf 10537312389) (lf 10537312389)) (node (lf 16040452267) (lf 1026915280154820652) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192777) (lf 7305604282303086018568) (lf 62128917192777) (lf 62128917192777)) (node (lf 17249018097) (lf 8191237156723686408214) (lf 17249018097) (lf 17249018097))) (node (node (lf 2214830093) (lf 15301640203) (lf 2214830093) (lf 2214830093)) (node (lf 105015642841255) (lf 8265006136212335362102) (lf 105015642841255) (lf 105015642841255)) (node (lf 23354671132) (lf 7453376393276635529224) (lf 23354671132) (lf 23354671132)) (node (lf 3227943) (lf 8191246169420499304480) (lf 3227943) (lf 3227943)))) (node (node (node (lf 188423) (lf 3359083) (lf 1044957172092092478) (lf 188423)) (node (lf 15235080355) (lf 6641602571436743295004) (lf 15235080355) (lf 15235080355)) (node (lf 1017924579749298371) (lf 8486529200181396406336) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 8781695141208057757862) (lf 5903633724897170210836) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 5435957261) (lf 900805696441352220) (lf 5435957261) (lf 5435957261)) (node (lf 783720904639398026) (lf 126454307012636) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14027399305) (lf 136355548954736) (lf 14027399305) (lf 14027399305)) (node (lf 132507057856721) (lf 1044949472692011028) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 118209782145171) (lf 131948912001035) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030849709) (lf 8855256909476329340980) (lf 132503030849709) (lf 132503030849709)) (node (lf 8855446076609906933904) (lf 1044923083607244808) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3449251) (lf 7674566195271317061658) (lf 3449251) (lf 3449251))) (node (node (lf 1302559) (lf 6715317487938654404632) (lf 1302559) (lf 1302559)) (node (lf 1581209) (lf 117659958689846) (lf 1581209) (lf 1581209)) (node (lf 1585320401457250336) (lf 5903624713299868942348) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309873) (lf 7305793448880598712356) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548871) (lf 3522881) (lf 7674737338654227218470) (lf 548871)) (node (lf 14966841503) (lf 98966247473176) (lf 14966841503) (lf 14966841503)) (node (lf 35738356211759) (lf 900825483422728250) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789603) (lf 7453160222693544607756) (lf 15369789603) (lf 15369789603))) (node (node (lf 352267) (lf 3539321) (lf 1044949476315889738) (lf 352267)) (node (lf 11611185285) (lf 819740897981153308) (lf 11611185285) (lf 11611185285)) (node (lf 47833655337027) (lf 126457259802696) (lf 47833655337027) (lf 47833655337027)) (node (lf 61030076604459) (lf 7305631310497920057364) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 3422724115) (lf 1008900883591462956) (lf 3422724115) (lf 3422724115)) (node (lf 103915728511141) (lf 100067101294636) (lf 103915728511141) (lf 103915728511141)) (node (lf 114362766885004) (lf 6051198663690790535176) (lf 114362766885004) (lf 114362766885004)) (node (lf 1859763) (lf 6125057705276382412822) (lf 1859763) (lf 1859763))) (node (node (lf 10268893321) (lf 12885426187) (lf 10268893321) (lf 10268893321)) (node (lf 12282388643) (lf 8265105214304626065460) (lf 12282388643) (lf 12282388643)) (node (lf 14967038103) (lf 1044926382142177288) (lf 14967038103) (lf 14967038103)) (node (lf 3326223) (lf 1044925284241145888) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335435) (lf 3244363) (lf 1044942877098541098) (lf 1335435)) (node (lf 87046201075363972919787536) (lf 8265006119719660945432) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 106115691421857) (lf 15033172026) (lf 106115691421857) (lf 106115691421857)) (node (lf 1062977070778040484) (lf 1044923083875680268) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 6346382602072256233604) (lf 136348502523915) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 88859811120685952352403462) (lf 1080949679992553500) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486430125394151096454) (lf 126458199326806) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856897071) (lf 8781397857995132813332) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 29139004465171) (lf 1008905281637974068) (lf 29139004465171) (lf 29139004465171)) (node (lf 3154468903) (lf 8265105209906579554348) (lf 3154468903) (lf 3154468903)) (node (lf 14027448519) (lf 6493929528659879837704) (lf 14027448519) (lf 14027448519)) (node (lf 2039929) (lf 7305676347593705472022) (lf 2039929) (lf 2039929))) (node (node (lf 10671595675) (lf 1117015861950873696) (lf 10671595675) (lf 10671595675)) (node (lf 65424633159703) (lf 12080463924) (lf 65424633159703) (lf 65424633159703)) (node (lf 2040033) (lf 7231979435594699227144) (lf 2040033) (lf 2040033)) (node (lf 3195163) (lf 7305766425083811184672) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630814725) (lf 3440993) (lf 1044943977012838448) (lf 4630814725)) (node (lf 2617548835) (lf 9150593950447406153752) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 109964048269376) (lf 5033730115) (lf 5033730115)) (node (lf 131407277777063) (lf 1044939576550342668) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1695883) (lf 1080947482781679640) (lf 1695883) (lf 1695883)) (node (lf 15637717129) (lf 117658213859356) (lf 15637717129) (lf 15637717129)) (node (lf 14027399367) (lf 126459138850916) (lf 14027399367) (lf 14027399367)) (node (lf 202317723713616) (lf 8191237155624174780436) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 30238247673875) (lf 1080963975187660854) (lf 30238247673875) (lf 30238247673875)) (node (lf 1450033) (lf 1035922479409578028) (lf 1450033) (lf 1450033)) (node (lf 12396716465226540187664) (lf 1044919785072312328) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1157561459784024256) (lf 7674737329858134196246) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 86322065875085) (lf 136348502524010) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953510069) (lf 8855301946572114755638) (lf 12953510069) (lf 12953510069)) (node (lf 1576312652513853470) (lf 8781541966586139164680) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 3162411) (lf 1044949473497317408) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1237127) (lf 3285391) (lf 1044943978355015748) (lf 1237127)) (node (lf 1351717) (lf 7895981168451274506268) (lf 1351717) (lf 1351717)) (node (lf 1459205866317692932) (lf 125357211287616) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 132506789404901) (lf 6493929535256949604372) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3288604689) (lf 1026906483658555403) (lf 3288604689) (lf 3288604689)) (node (lf 95668988559498) (lf 9150666010240467468316) (lf 95668988559498) (lf 95668988559498)) (node (lf 1486230763019452426) (lf 5903588682303826657288) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 132506789224625) (lf 5903651740395191353366) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7896026202252887867526) (lf 475147) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11879686289) (lf 1008905279020417076) (lf 11879686289) (lf 11879686289)) (node (lf 1613973) (lf 6493992579054663139336) (lf 1613973) (lf 1613973)) (node (lf 3383707) (lf 7305658335394219212826) (lf 3383707) (lf 3383707))) (node (node (lf 6375612447) (lf 8486204919017992585240) (lf 6375612447) (lf 6375612447)) (node (lf 34638576050203) (lf 8855446061760190873654) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025113761) (lf 6493920523659648335884) (lf 123710025113761) (lf 123710025113761)) (node (lf 3473717) (lf 8781541981979301953572) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286739) (lf 3293509) (lf 7674755353052736733222) (lf 286739)) (node (lf 53328528793625) (lf 8412535036313332006936) (lf 53328528793625) (lf 53328528793625)) (node (lf 864796144030826654) (lf 12885426234) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1876069) (lf 8781325796003048243212) (lf 1876069) (lf 1876069))) (node (node (lf 1400971) (lf 3383707) (lf 1400971) (lf 1400971)) (node (lf 15369281669) (lf 8264961085922410414108) (lf 15369281669) (lf 15369281669)) (node (lf 56630687899719) (lf 8412724221582542372950) (lf 56630687899719) (lf 56630687899719)) (node (lf 1630361895557480490) (lf 8781370836397368541204) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5570224147) (lf 1035922481355735084) (lf 5570224147) (lf 5570224147)) (node (lf 130303739076749) (lf 1080958476085575724) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 7231790284410349322248) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 7305649325995941199894) (lf 8121147479) (lf 8121147479))) (node (node (lf 10268876937) (lf 1035937874518523976) (lf 10268876937) (lf 10268876937)) (node (lf 169328347856932) (lf 9150548929844295155764) (lf 169328347856932) (lf 169328347856932)) (node (lf 122609976533143) (lf 7305676339897124077576) (lf 122609976533143) (lf 122609976533143)) (node (lf 3277077) (lf 7674593220167616217120) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597603) (lf 3178833) (lf 7305766433879904206896) (lf 1597603)) (node (lf 123705863938201) (lf 8855301930079440338968) (lf 123705863938201) (lf 123705863938201)) (node (lf 106115691323553) (lf 1117018059967332410) (lf 106115691323553) (lf 106115691323553)) (node (lf 1892455) (lf 7231871351402665394188) (lf 1892455) (lf 1892455))) (node (node (lf 647179) (lf 810731504870522904) (lf 647179) (lf 647179)) (node (lf 15503646887) (lf 8265006121918684200988) (lf 15503646887) (lf 15503646887)) (node (lf 1646665) (lf 8486529217773582450784) (lf 1646665) (lf 1646665)) (node (lf 13503521126143666798638) (lf 7231916391796985692180) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10182836931262867980292) (lf 1080962875676033076) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7449468967) (lf 9150548925446248644652) (lf 7449468967) (lf 7449468967)) (node (lf 14966972619) (lf 7453160220494521352200) (lf 14966972619) (lf 14966972619)) (node (lf 3080313) (lf 7674638250666331865110) (lf 3080313) (lf 3080313))) (node (node (lf 1286173) (lf 15033524320) (lf 1286173) (lf 1286173)) (node (lf 12819292339) (lf 900819985864540214) (lf 12819292339) (lf 12819292339)) (node (lf 2039961) (lf 1044939576281907208) (lf 2039961) (lf 2039961)) (node (lf 3211553) (lf 7305793446681575456800) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221568645) (lf 3391845) (lf 1044949474571059248) (lf 13221568645)) (node (lf 3422871587) (lf 8855464059666025971736) (lf 3422871587) (lf 3422871587)) (node (lf 5570617411) (lf 963875880487796800) (lf 5570617411) (lf 5570617411)) (node (lf 131407143526567) (lf 7674737324360576057356) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1433759) (lf 774704906874748956) (lf 1433759) (lf 1433759)) (node (lf 1044931881714614408) (lf 9150593952646429409308) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13490512009) (lf 9150666049822886068324) (lf 13490512009) (lf 13490512009)) (node (lf 132507192107241) (lf 7674737328758622568468) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 47832447000599) (lf 12214255627) (lf 47832447000599) (lf 47832447000599)) (node (lf 62126769446957) (lf 9150666019036560490540) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101206735) (lf 6272613635771236352008) (lf 15101206735) (lf 15101206735)) (node (lf 3219847) (lf 1044949472826228758) (lf 3219847) (lf 3219847))) (node (node (lf 103914654638229) (lf 1117024657037197323) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581239) (lf 900819988146356278) (lf 1581239) (lf 1581239)) (node (lf 15101321423) (lf 8191291192222633558024) (lf 15101321423) (lf 15101321423)) (node (lf 3391789) (lf 7305658340891777351716) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40133852209157) (lf 3408241) (lf 1044949475913236548) (lf 40133852209157)) (node (lf 29140078338053) (lf 8855211860285916020764) (lf 29140078338053) (lf 29140078338053)) (node (lf 1614019) (lf 1116998268758081600) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 7674521155976508391444) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10805715085) (lf 1080949681804935196) (lf 10805715085) (lf 10805715085)) (node (lf 24741897609229) (lf 8412526040109193527340) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663171) (lf 6493884492663606050824) (lf 1663171) (lf 1663171)) (node (lf 8892402629997261095088) (lf 8781343815899115896854) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 18143619768341) (lf 1008911878707740736) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030833297) (lf 1116991671687921716) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641470487) (lf 7674584199774221926408) (lf 52232641470487) (lf 52232641470487)) (node (lf 3260681) (lf 1044931880908357658) (lf 3260681) (lf 3260681))) (node (node (lf 4228112407) (lf 6641602569237720039448) (lf 4228112407) (lf 4228112407)) (node (lf 1414162721943142426) (lf 8855464076158700388406) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 141302345375905) (lf 7453151215494289850380) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522871) (lf 7231916401692590342182) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 1044949473899970598) (lf 1106053)) (node (lf 53328528777233) (lf 100065759117336) (lf 53328528777233) (lf 53328528777233)) (node (lf 864796144030826654) (lf 1008923970718318650) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1603336999258325028) (lf 6051252709085342334988) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 9887580933094851559428) (lf 105562176487435) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1368103) (lf 8855256896282189807644) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 8486529212276024311894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1941733) (lf 7674584206371291693076) (lf 1941733) (lf 1941733))) (node (node (lf 12013707411) (lf 1116987273641295883) (lf 12013707411) (lf 12013707411)) (node (lf 8707709976289488486540) (lf 8412580083304722071596) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449747535) (lf 8191020976244990836744) (lf 7449747535) (lf 7449747535)) (node (lf 7986667575) (lf 8781388851895389683734) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319065) (lf 1026938371845161046) (lf 1319065) (lf 1319065)) (node (lf 12148170917) (lf 8855446060660679245876) (lf 12148170917) (lf 12148170917)) (node (lf 2040023) (lf 8781415865796572561416) (lf 2040023) (lf 2040023)) (node (lf 3277079) (lf 8191120068630932701216) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409359877) (lf 3342675) (lf 7453367408067613327408) (lf 1409359877)) (node (lf 123708011454609) (lf 109961363914776) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115557105825) (lf 131948912394298) (lf 106115557105825) (lf 106115557105825)) (node (lf 13208400242012121219142) (lf 1044926382410612748) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 81605370723245044590002182) (lf 900803497418096664) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450151) (lf 8855301932278463594524) (lf 1450151) (lf 1450151)) (node (lf 44535120437257) (lf 126458870415456) (lf 44535120437257) (lf 44535120437257)) (node (lf 131957436235982) (lf 1044931880505704468) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 99516339658901) (lf 12080701492) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819243183) (lf 1008900881645305900) (lf 12819243183) (lf 12819243183)) (node (lf 16040845519) (lf 8781325793804024987656) (lf 16040845519) (lf 16040845519)) (node (lf 2105581) (lf 1044939577221431318) (lf 2105581) (lf 2105581))) (node (node (lf 15944730714125) (lf 1080989264223535204) (lf 15944730714125) (lf 15944730714125)) (node (lf 16577454263) (lf 1080963973643714614) (lf 16577454263) (lf 16577454263)) (node (lf 1818826) (lf 7674728314962298044424) (lf 1818826) (lf 1818826)) (node (lf 3227941) (lf 1044942876427452448) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 3359079) (lf 7674737351848366751806) (lf 13221798021)) (node (lf 12013838499) (lf 10201415704) (lf 12013838499) (lf 12013838499)) (node (lf 15235326147) (lf 8486511185782886891584) (lf 15235326147) (lf 15235326147)) (node (lf 131407143297191) (lf 8191291194421656813580) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187857) (lf 819740897712504843) (lf 1187857) (lf 1187857)) (node (lf 58827831894059) (lf 8855464061865049227292) (lf 58827831894059) (lf 58827831894059)) (node (lf 15638012101) (lf 136354877866086) (lf 15638012101) (lf 15638012101)) (node (lf 132507192074449) (lf 7674755343157132083220) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 84023517438318590189256710) (lf 125351036928011) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11216124826914795126800) (lf 7896026217641687826484) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027399313) (lf 7305631303900850290696) (lf 14027399313) (lf 14027399313)) (node (lf 3293443) (lf 6125039693076896153626) (lf 3293443) (lf 3293443))) (node (node (lf 846764701413228692) (lf 16643981323) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 16711606425) (lf 8486466144289054965814) (lf 16711606425) (lf 16711606425)) (node (lf 1843297) (lf 8781650052977196253192) (lf 1843297) (lf 1843297)) (node (lf 3178801) (lf 7674638258362913259556) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740205138888510980100) (lf 3391859) (lf 7674755370644922777670) (lf 9740205138888510980100)) (node (lf 10773132750418740527108) (lf 7084360458003596869660) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15369576645) (lf 8486466154184659615816) (lf 15369576645) (lf 15369576645)) (node (lf 136905372803301) (lf 6493947549655459119124) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 14026940553) (lf 10469212171) (lf 14026940553) (lf 14026940553)) (node (lf 1351104630041640972) (lf 819749694074175532) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 15906463941) (lf 7453115184498247565320) (lf 15906463941) (lf 15906463941)) (node (lf 974947) (lf 6493974572352735019030) (lf 974947) (lf 974947))) (node (node (lf 1261025489527685140) (lf 1035933476472012864) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1466419) (lf 8412580087702768582708) (lf 1466419) (lf 1466419)) (node (lf 65427317907479) (lf 6272640657369000624136) (lf 65427317907479) (lf 65427317907479)) (node (lf 3195149) (lf 7674737332057157451802) (lf 3195149) (lf 3195149))) (node (node (lf 10805829783) (lf 8412490000317058220056) (lf 10805829783) (lf 10805829783)) (node (lf 12685058221) (lf 8855473083357955145782) (lf 12685058221) (lf 12685058221)) (node (lf 7181475939) (lf 8781316788803793485836) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 8781505954281794551846) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155653) (lf 3408193) (lf 1044942876830105638) (lf 155653)) (node (lf 14966579355) (lf 8264952076524132401176) (lf 14966579355) (lf 14966579355)) (node (lf 35738356244535) (lf 9150666024534118629430) (lf 35738356244535) (lf 35738356244535)) (node (lf 7181459523) (lf 6493929530858903093260) (lf 7181459523) (lf 7181459523))) (node (node (lf 1138699) (lf 3449251) (lf 1044957172628963398) (lf 1138699)) (node (lf 15369281699) (lf 8855247889082935050268) (lf 15369281699) (lf 15369281699)) (node (lf 1613957) (lf 9150611991234194735176) (lf 1613957) (lf 1613957)) (node (lf 16175145161) (lf 6272613642368306118676) (lf 16175145161) (lf 16175145161))) (node (node (lf 1204243) (lf 864785690750451723) (lf 1204243) (lf 1204243)) (node (lf 130303739125925) (lf 8486322023603420708908) (lf 130303739125925) (lf 130303739125925)) (node (lf 15906513037) (lf 5534689829625983565832) (lf 15906513037) (lf 15906513037)) (node (lf 1666396739890462770) (lf 8191075027137100775446) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10268893333) (lf 1116998268757737483) (lf 10268893333) (lf 10268893333)) (node (lf 12282405043) (lf 8486403092794760036404) (lf 12282405043) (lf 12282405043)) (node (lf 12618104422856248573974) (lf 7453232278088559411208) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3244303) (lf 7231862355198526914592) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204359) (lf 3490121) (lf 8191210146121038413866) (lf 1204359)) (node (lf 87045020344130017658339344) (lf 83569997725720) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 175926223028256) (lf 1026943867054456890) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108474179749) (lf 7453205258689818394636) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10537246853) (lf 126452897726475) (lf 10537246853) (lf 10537246853)) (node (lf 10847144907794593103878) (lf 1026906483658801180) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023060679) (lf 1035945569153761366) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129856929871) (lf 7453232284685629177876) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1220629) (lf 900818890580885556) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 8412616112101741101100) (lf 3288719399) (lf 3288719399)) (node (lf 7449731143) (lf 6051207670890045292552) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 1044926383081701398) (lf 16577781943) (lf 16577781943))) (node (node (lf 10404224882845128286218) (lf 1026943869403299936) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 1499191) (lf 125356405981236) (lf 1499191) (lf 1499191)) (node (lf 16711868617) (lf 8191147077034557440008) (lf 16711868617) (lf 16711868617)) (node (lf 3490073) (lf 7674638256163890004000) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630618117) (lf 3277151) (lf 7453376415266868084784) (lf 4630618117)) (node (lf 8265006124671624741008) (lf 8486511163792654336024) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 9445602264933595480224) (lf 16643981370) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 128108608643239) (lf 1044931879968833548) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1695889) (lf 1035911486239457304) (lf 1695889) (lf 1695889)) (node (lf 15637815461) (lf 8486466129995403804700) (lf 15637815461) (lf 15637815461)) (node (lf 114912455614661) (lf 136354475212896) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407076245678) (lf 7305793440084505690132) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 12147990677) (lf 1008906381149601846) (lf 12147990677) (lf 12147990677)) (node (lf 12819226791) (lf 8855464070661142249516) (lf 12819226791) (lf 12819226791)) (node (lf 53331750363153) (lf 7453178234893030866952) (lf 53331750363153) (lf 53331750363153)) (node (lf 17248952545) (lf 1044942875756363798) (lf 17248952545) (lf 17248952545))) (node (node (lf 88521223397525) (lf 1117019160485757030) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015642742935) (lf 8412580088802280210486) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 7674737322161552801800) (lf 1826911) (lf 1826911)) (node (lf 3260711) (lf 1044943975939096608) (lf 3260711) (lf 3260711)))) (node (node (node (lf 319495) (lf 3391851) (lf 1071984267414585406) (lf 319495)) (node (lf 12013887651) (lf 6715389547731715719196) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 1026926275271098432) (lf 1613893) (lf 1613893)) (node (lf 9076843046387410583718) (lf 6051207677487115059220) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 2214731785) (lf 963856091224653852) (lf 2214731785) (lf 2214731785)) (node (lf 783720904639398026) (lf 1080949679992946716) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15638012041) (lf 5460866824533992112136) (lf 15638012041) (lf 15638012041)) (node (lf 132507057660081) (lf 8781587009179482718228) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118209782210711) (lf 131950724382778) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953460911) (lf 9150404814656219037748) (lf 12953460911) (lf 12953460911)) (node (lf 5839151171) (lf 8781370829800298774536) (lf 5839151171) (lf 5839151171)) (node (lf 3482023) (lf 8781370839695903424538) (lf 3482023) (lf 3482023))) (node (node (lf 2214846491) (lf 702645108646051864) (lf 2214846491) (lf 2214846491)) (node (lf 2040001) (lf 8412724203990356328502) (lf 2040001) (lf 2040001)) (node (lf 15101321425) (lf 6051198665889813790732) (lf 15101321425) (lf 15101321425)) (node (lf 3375413) (lf 7674728330355460833316) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 8191246172719034187814) (lf 155659)) (node (lf 1318945) (lf 819738698957897752) (lf 1318945) (lf 1318945)) (node (lf 35738356211743) (lf 1026926274868150330) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504007363) (lf 7674521151578461880332) (lf 15504007363) (lf 15504007363))) (node (node (lf 614411) (lf 3187075) (lf 1044957173300052048) (lf 614411)) (node (lf 15369347237) (lf 7084369465202851627036) (lf 15369347237) (lf 15369347237)) (node (lf 56629748359235) (lf 13422641224) (lf 56629748359235) (lf 56629748359235)) (node (lf 1630363545429098570) (lf 7453205263087864905748) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5570207763) (lf 1026915282100977708) (lf 5570207763) (lf 5570207763)) (node (lf 103915728511117) (lf 1026915279751823404) (lf 103915728511117) (lf 103915728511117)) (node (lf 129756332376204) (lf 6124985639985762959368) (lf 129756332376204) (lf 129756332376204)) (node (lf 16510632114) (lf 6272631657866327261206) (lf 16510632114) (lf 16510632114))) (node (node (lf 1253527) (lf 963880280480464968) (lf 1253527) (lf 1253527)) (node (lf 12282388627) (lf 8412679166894570913844) (lf 12282388627) (lf 12282388627)) (node (lf 16577650887) (lf 8781397851398063046664) (lf 16577650887) (lf 16577650887)) (node (lf 3178773) (lf 6494001599448057430048) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 3260747) (lf 1044943976610185258) (lf 1597579)) (node (lf 106113677910173) (lf 8412580072309605793816) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575601) (lf 1035953265466703930) (lf 12953575601) (lf 12953575601)) (node (lf 1044961022799544484) (lf 7674584201973245181964) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 253969) (lf 1105931) (lf 253969) (lf 253969)) (node (lf 15503515811) (lf 1116978477548388380) (lf 15503515811) (lf 15503515811)) (node (lf 8486466154191170060422) (lf 14362165334) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61030076833871) (lf 6494019607249497178132) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 29139004497941) (lf 1026919677798285323) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228243499) (lf 8412679162496524402732) (lf 4228243499) (lf 4228243499)) (node (lf 14966989007) (lf 7010438362724686807048) (lf 14966989007) (lf 14966989007)) (node (lf 25233924214) (lf 8781415873493153955862) (lf 25233924214) (lf 25233924214))) (node (node (lf 10537361555) (lf 15033171975) (lf 10537361555) (lf 10537361555)) (node (lf 11437512784544503578662) (lf 131953475846196) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843353) (lf 7305766411889671651336) (lf 1843353) (lf 1843353)) (node (lf 3244315) (lf 7674701306558673305632) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 8781541988576371720240) (lf 9463472261)) (node (lf 2885984291) (lf 123155503644696) (lf 2885984291) (lf 2885984291)) (node (lf 5570601027) (lf 8265105220901695832128) (lf 5570601027) (lf 5570601027)) (node (lf 135805324288199) (lf 8781505939988143390732) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1302663) (lf 1116976279532273688) (lf 1302663) (lf 1302663)) (node (lf 1450121) (lf 8412724189696705167388) (lf 1450121) (lf 1450121)) (node (lf 128107132035271) (lf 1080989262411546724) (lf 128107132035271) (lf 128107132035271)) (node (lf 202317723713584) (lf 1044942875622146068) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 47830433718291) (lf 1080963975456096310) (lf 47830433718291) (lf 47830433718291)) (node (lf 35737416622125) (lf 126455380754476) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396716473473078771728) (lf 8781343808202534502408) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 3162371) (lf 8191246163922941165590) (lf 3162371) (lf 3162371))) (node (node (lf 103914386186389) (lf 136347495776267) (lf 103914386186389) (lf 103914386186389)) (node (lf 1499317) (lf 105565330604086) (lf 1499317) (lf 1499317)) (node (lf 1576312652513787934) (lf 7674755336560062316552) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3195179) (lf 1044957170078826528) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1368199) (lf 3309935) (lf 8781541999571487998020) (lf 1368199)) (node (lf 29140078338083) (lf 8264916049926136627228) (lf 29140078338083) (lf 29140078338083)) (node (lf 13490495683) (lf 1035933474525855808) (lf 13490495683) (lf 13490495683)) (node (lf 136904835916005) (lf 7231799298206673846292) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5436088337) (lf 1035913685262712860) (lf 5436088337) (lf 5436088337)) (node (lf 1417261) (lf 131951865233436) (lf 1417261) (lf 1417261)) (node (lf 1486246156383641610) (lf 6051162634893771505672) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 141303419117745) (lf 7231817313704694988822) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7896026205551489900678) (lf 900825487650652224) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 16174686381) (lf 1026919677798334516) (lf 16174686381) (lf 16174686381)) (node (lf 1605780) (lf 7231862342004387381256) (lf 1605780) (lf 1605780)) (node (lf 3178761) (lf 7305676349792728727578) (lf 3178761) (lf 3178761))) (node (node (lf 2080595991) (lf 702645111867277336) (lf 2080595991) (lf 2080595991)) (node (lf 1414164371814629418) (lf 123157516910646) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 17248821457) (lf 7010429357724455305228) (lf 17248821457) (lf 17248821457)) (node (lf 3506485) (lf 8191291207615796346916) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548883) (lf 3162439) (lf 1044946175365038118) (lf 548883)) (node (lf 18143888220177) (lf 8486322012608304431128) (lf 18143888220177) (lf 18143888220177)) (node (lf 105565935550638) (lf 1008916274136809530) (lf 105565935550638) (lf 105565935550638)) (node (lf 55531981545509) (lf 7010456379322219577356) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1663115) (lf 83571943604235) (lf 1663115) (lf 1663115)) (node (lf 99517413499013) (lf 8412535038512355262492) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687883331) (lf 1008923971389489238) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175177957) (lf 6125057704176870785044) (lf 16175177957) (lf 16175177957))) (node (node (lf 5570256915) (lf 94567060553772) (lf 5570256915) (lf 5570256915)) (node (lf 6936768500368374268044) (lf 1116987273641410604) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5436465227) (lf 7305577260705321746440) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 7674584207470803320854) (lf 8121147447) (lf 8121147447))) (node (node (lf 10268876937) (lf 1117002667811340360) (lf 10268876937) (lf 10268876937)) (node (lf 169328347856916) (lf 117659824472116) (lf 169328347856916) (lf 169328347856916)) (node (lf 1108007568553853078) (lf 7674611221371986198536) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3162391) (lf 8191102054232423186464) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 3211601) (lf 1044939578966261808) (lf 7158066364012550996100)) (node (lf 106113677893777) (lf 9150449835259330035736) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197744801) (lf 15301640250) (lf 141300197744801) (lf 141300197744801)) (node (lf 56631493189671) (lf 7305658327697637818380) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385055) (lf 819738704125280280) (lf 385055) (lf 385055)) (node (lf 127005875298467) (lf 8412580074508629049372) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453701) (lf 1026943867457142880) (lf 44535120453701) (lf 44535120453701)) (node (lf 13503521126143398363182) (lf 7305703368091958116372) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10268876947) (lf 1116991672695062580) (lf 10268876947) (lf 10268876947)) (node (lf 7449600047) (lf 117659287601196) (lf 7449600047) (lf 7449600047)) (node (lf 16040714443) (lf 7674521149379438624776) (lf 16040714443) (lf 16040714443)) (node (lf 2040055) (lf 8781442895090918227990) (lf 2040055) (lf 2040055))) (node (node (lf 18143888236565) (lf 1035953267681312868) (lf 18143888236565) (lf 18143888236565)) (node (lf 12282388631) (lf 1008906378532044854) (lf 12282388631) (lf 12282388631)) (node (lf 16711950489) (lf 8781505937789120135176) (lf 16711950489) (lf 16711950489)) (node (lf 3244321) (lf 7453367399271520305184) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000375941) (lf 3424613) (lf 7305793463174249873470) (lf 10000375941)) (node (lf 6644097059) (lf 125354526933016) (lf 6644097059) (lf 6644097059)) (node (lf 6644359235) (lf 8855401031261475225664) (lf 6644359235) (lf 6644359235)) (node (lf 127008828350631) (lf 8191246158425383026700) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1695903) (lf 810733703893778460) (lf 1695903) (lf 1695903)) (node (lf 1400875) (lf 123155772080156) (lf 1400875) (lf 1400875)) (node (lf 128106595147913) (lf 131956697071716) (lf 128106595147913) (lf 128106595147913)) (node (lf 132507192107217) (lf 8191246162823429537812) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 47832446984211) (lf 105557411708939) (lf 47832446984211) (lf 47832446984211)) (node (lf 62125695672337) (lf 131952938975276) (lf 62125695672337) (lf 62125695672337)) (node (lf 16174948559) (lf 6493974564656153624584) (lf 16174948559) (lf 16174948559)) (node (lf 3227907) (lf 1044957169407737878) (lf 3227907) (lf 3227907))) (node (node (lf 103914654638221) (lf 16107044875) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953510041) (lf 109963377180726) (lf 12953510041) (lf 12953510041)) (node (lf 14967038159) (lf 1044949471886704648) (lf 14967038159) (lf 14967038159)) (node (lf 3440941) (lf 7305676355290286866468) (lf 3440941) (lf 3440941)))) (node (node (node (lf 40133852274697) (lf 3457393) (lf 8781587035567761784900) (lf 40133852274697)) (node (lf 55528894341157) (lf 9150359765465805717532) (lf 55528894341157) (lf 55528894341157)) (node (lf 15369543875) (lf 12885770304) (lf 15369543875) (lf 15369543875)) (node (lf 132506789404873) (lf 8191029990041315360788) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11879456909) (lf 1116978478555529244) (lf 11879456909) (lf 11879456909)) (node (lf 26941055082509) (lf 8855247897879028072492) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027415749) (lf 7010393326728413020168) (lf 14027415749) (lf 14027415749)) (node (lf 9445818464107209818288) (lf 6051252714582900473878) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 13745439023113) (lf 1026926274868150283) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953460881) (lf 12080070708) (lf 12953460881) (lf 12953460881)) (node (lf 47834326425623) (lf 8191093033839028895752) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293449) (lf 7453340374375221149722) (lf 3293449) (lf 3293449))) (node (node (lf 6375596055) (lf 6715389545532692463640) (lf 6375596055) (lf 6375596055)) (node (lf 12953559221) (lf 9150611981338590085174) (lf 12953559221) (lf 12953559221)) (node (lf 1153045214564843680) (lf 7674512144379207122956) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3359035) (lf 7305703377987562766374) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 1071984265803972646) (lf 1138821)) (node (lf 53330676293661) (lf 900803493190123544) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015575691422) (lf 1026938369496236090) (lf 105015575691422) (lf 105015575691422)) (node (lf 1603336999258325028) (lf 6125039685380314759180) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 9887652990688889487364) (lf 109960223064075) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 30239724199971) (lf 100066027552796) (lf 30239724199971) (lf 30239724199971)) (node (lf 98531217821732469624815622) (lf 1026938369899003990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676909) (lf 6272640663966070390804) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403111059) (lf 11543085063) (lf 10403111059) (lf 10403111059)) (node (lf 8707709974640019669132) (lf 8486367059599694495788) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5302214727) (lf 1044916486537379848) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 7231871356900223533078) (lf 16712130791) (lf 16712130791))) (node (node (lf 1253513) (lf 1035945571099918422) (lf 1253513) (lf 1253513)) (node (lf 12148170901) (lf 9150593965840568942644) (lf 12148170901) (lf 12148170901)) (node (lf 1761433) (lf 7231916385199915925512) (lf 1761433) (lf 1761433)) (node (lf 3293463) (lf 1044928582776078368) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 7674728336952530599984) (lf 2483101701)) (node (lf 7084274890716363292816) (lf 8412679151501408124952) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12953460897) (lf 136347495776314) (lf 12953460897) (lf 12953460897)) (node (lf 13208400242012121219110) (lf 8781397853597086302220) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1187979) (lf 963853892201398296) (lf 1187979) (lf 1187979)) (node (lf 15637815463) (lf 9150449837458353291292) (lf 15637815463) (lf 15637815463)) (node (lf 1477224663142154308) (lf 1117015860944126048) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 131957436235950) (lf 8781442893991406600212) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 10537345173) (lf 12080021515) (lf 10537345173) (lf 10537345173)) (node (lf 16040468655) (lf 9150593961442522431532) (lf 16040468655) (lf 16040468655)) (node (lf 1712209) (lf 5903651732698609958920) (lf 1712209) (lf 1712209)) (node (lf 2105533) (lf 8781505945485701529622) (lf 2105533) (lf 2105533))) (node (node (lf 1946378261) (lf 1117018060974129252) (lf 1946378261) (lf 1946378261)) (node (lf 12282290327) (lf 1116992771199549494) (lf 12282290327) (lf 12282290327)) (node (lf 1818778) (lf 8191237149027105013768) (lf 1818778) (lf 1818778)) (node (lf 3309861) (lf 8781532972581023940640) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7231862348606289805445) (lf 3408231) (lf 1044943977952362558) (lf 7231862348606289805445)) (node (lf 15235063971) (lf 9150666008041444212760) (lf 15235063971) (lf 15235063971)) (node (lf 13624729795) (lf 1008911876761583680) (lf 13624729795) (lf 13624729795)) (node (lf 135805189808295) (lf 1044949472155140108) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1140957193) (lf 85770967138332) (lf 1140957193) (lf 1140957193)) (node (lf 58827831861283) (lf 9150611967044938924060) (lf 58827831861283) (lf 58827831861283)) (node (lf 13490495625) (lf 1117024657037197418) (lf 13490495625) (lf 13490495625)) (node (lf 132507192074417) (lf 1044946174157078548) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 84023517546408279848181766) (lf 126452897726522) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11216124835161333678096) (lf 8264961099116549947444) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 16175079633) (lf 7453205256490795139080) (lf 16175079633) (lf 16175079633)) (node (lf 3318163) (lf 7010483408616565243930) (lf 3318163) (lf 3318163))) (node (node (lf 846764701413228684) (lf 16644137080) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1581237) (lf 963870382929657910) (lf 1581237) (lf 1581237)) (node (lf 6510338081) (lf 1071984263790706696) (lf 6510338081) (lf 6510338081)) (node (lf 3211569) (lf 7305766427282834440228) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9740205143287027277830) (lf 3252619) (lf 8191264204709729747014) (lf 9740205143287027277830)) (node (lf 10773348923200854310916) (lf 7379508363183486566428) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490495621) (lf 117661166649416) (lf 13490495621) (lf 13490495621)) (node (lf 16175145189) (lf 7305604288900155785236) (lf 16175145189) (lf 16175145189))) (node (node (lf 11879587985) (lf 810742499986800684) (lf 11879587985) (lf 11879587985)) (node (lf 1351106279510409228) (lf 7084369473998944649260) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13624713357) (lf 7674476113383164837896) (lf 13624713357) (lf 13624713357)) (node (lf 974899) (lf 7010483406417541988374) (lf 974899) (lf 974899))) (node (node (lf 1261021641035644936) (lf 1080969471201902599) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 3691421747) (lf 9150449850652492824628) (lf 3691421747) (lf 3691421747)) (node (lf 65426780905495) (lf 6494001586253917896712) (lf 65426780905495) (lf 65426780905495)) (node (lf 3244301) (lf 1044943975536443418) (lf 3244301) (lf 3244301))) (node (node (lf 12819112095) (lf 774702705905336344) (lf 12819112095) (lf 12819112095)) (node (lf 12685058205) (lf 9150620988537844842550) (lf 12685058205) (lf 12685058205)) (node (lf 6778806339) (lf 5903633720499123699724) (lf 6778806339) (lf 6778806339)) (node (lf 3211583) (lf 7305793449980110340134) (lf 3211583) (lf 3211583)))))) (node (node (node (node (node (lf 286725) (lf 3440961) (lf 8781532975879558823974) (lf 286725)) (node (lf 12819095703) (lf 8486313005409049673752) (lf 12819095703) (lf 12819095703)) (node (lf 35738356244527) (lf 131953610063926) (lf 35738356244527) (lf 35738356244527)) (node (lf 15504023779) (lf 7231799293808627335180) (lf 15504023779) (lf 15504023779))) (node (node (lf 106507) (lf 3473785) (lf 1071984267951456326) (lf 106507)) (node (lf 125905692565667) (lf 9150395794262824747036) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543813) (lf 125357748158536) (lf 15369543813) (lf 15369543813)) (node (lf 9150666052579048063176) (lf 6493974571253223391252) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1543675923) (lf 900814492534374444) (lf 1543675923) (lf 1543675923)) (node (lf 103915460059277) (lf 819749697295401004) (lf 103915460059277) (lf 103915460059277)) (node (lf 15906414733) (lf 5682263782215928414216) (lf 15906414733) (lf 15906414733)) (node (lf 2023651) (lf 1044923084546768918) (lf 2023651) (lf 2023651))) (node (node (lf 10805780631) (lf 12885426183) (lf 10805780631) (lf 10805780631)) (node (lf 12148170915) (lf 8855337974269622157364) (lf 12148170915) (lf 12148170915)) (node (lf 14967038151) (lf 7674593206973476683784) (lf 14967038151) (lf 14967038151)) (node (lf 3260687) (lf 7305649331493499338784) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335431) (lf 3162443) (lf 1044939578563608618) (lf 1335431)) (node (lf 87046200935750735069642768) (lf 1116976278525132824) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 175926222913568) (lf 123152416636986) (lf 175926222913568) (lf 175926222913568)) (node (lf 130307497435301) (lf 7674566187574735667212) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 11610988677) (lf 9060565003) (lf 11610988677) (lf 11610988677)) (node (lf 10847144912192639614982) (lf 1035913683047759900) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 127008023044291) (lf 8855473100950141190230) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129856929839) (lf 7674593213570546450452) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 15944596496403) (lf 900818890849321012) (lf 15944596496403) (lf 15944596496403)) (node (lf 4228259887) (lf 900814490588217388) (lf 4228259887) (lf 4228259887)) (node (lf 7449862223) (lf 6124994647185017716744) (lf 7449862223) (lf 7449862223)) (node (lf 16577650871) (lf 6494019608349008805910) (lf 16577650871) (lf 16577650871))) (node (node (lf 10404224882845061103626) (lf 1035951068658057312) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 30239992635415) (lf 126455917625396) (lf 30239992635415) (lf 30239992635415)) (node (lf 14430052505) (lf 1044931879700398088) (lf 14430052505) (lf 14430052505)) (node (lf 3522841) (lf 8191147090228696973344) (lf 3522841) (lf 3522841)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 7674737344151785357360) (lf 2483200005)) (node (lf 8265006124671490523280) (lf 1008889886529028120) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1597507) (lf 8412616123096857378880) (lf 1597507) (lf 1597507)) (node (lf 135805726957799) (lf 7305766414088694906892) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1302667) (lf 83571944275992) (lf 1302667) (lf 1302667)) (node (lf 1351817) (lf 963856089278496796) (lf 1351817) (lf 1351817)) (node (lf 13490512069) (lf 1035953265735155812) (lf 13490512069) (lf 13490512069)) (node (lf 1974385) (lf 7453367392674450538516) (lf 1974385) (lf 1974385))) (node (node (lf 12147925125) (lf 1035927978913873974) (lf 12147925125) (lf 12147925125)) (node (lf 16040452263) (lf 9150611975841031946284) (lf 16040452263) (lf 16040452263)) (node (lf 62127843385361) (lf 7674539163777948139528) (lf 62127843385361) (lf 62127843385361)) (node (lf 17248952513) (lf 8781532967083465801750) (lf 17248952513) (lf 17248952513))) (node (node (lf 88521223397517) (lf 15435874315) (lf 88521223397517) (lf 88521223397517)) (node (lf 135802505322663) (lf 8486367065097252634678) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690001951) (lf 8191246156226359771144) (lf 53332690001951) (lf 53332690001951)) (node (lf 3309863) (lf 8781541979780278698016) (lf 3309863) (lf 3309863)))) (node (node (node (lf 581639) (lf 3441003) (lf 7674737355146901635140) (lf 581639)) (node (lf 15235113123) (lf 774704901707366428) (lf 15235113123) (lf 15235113123)) (node (lf 55530236715075) (lf 8855464081656258527296) (lf 55530236715075) (lf 55530236715075)) (node (lf 9076870068535266164902) (lf 6124994653782087483412) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 3288473609) (lf 1008892087498440732) (lf 3288473609) (lf 3288473609)) (node (lf 95669055742090) (lf 1116978477548781596) (lf 95669055742090) (lf 95669055742090)) (node (lf 8560226109437932765320) (lf 5534653800828964536328) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 141303419314385) (lf 1044957169273520148) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 6715326495144419672198) (lf 136347495383051) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16174686383) (lf 100067638165556) (lf 16174686383) (lf 16174686383)) (node (lf 5839151123) (lf 6125057697579801018376) (lf 5839151123) (lf 5839151123)) (node (lf 3514795) (lf 7305649328194964455450) (lf 3514795) (lf 3514795))) (node (node (lf 2214846487) (lf 7084252369413516525592) (lf 2214846487) (lf 2214846487)) (node (lf 2039961) (lf 8486511180285328752694) (lf 2039961) (lf 2039961)) (node (lf 17248821471) (lf 6124985642184786214924) (lf 17248821471) (lf 17248821471)) (node (lf 3391797) (lf 7674737337554715590692) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286731) (lf 3178821) (lf 1044943976341749798) (lf 286731)) (node (lf 18144022470681) (lf 7084369463003828371480) (lf 18144022470681) (lf 18144022470681)) (node (lf 96111964126363120197550110) (lf 105560230330426) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15504007331) (lf 8191029985643268849676) (lf 15504007331) (lf 15504007331))) (node (node (lf 1155211) (lf 3219847) (lf 1071984268622544976) (lf 1155211)) (node (lf 12148056197) (lf 7379517370382741323804) (lf 12148056197) (lf 12148056197)) (node (lf 47834058006599) (lf 131954818023496) (lf 47834058006599) (lf 47834058006599)) (node (lf 1630363545429098538) (lf 7674566191972782178324) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1812127763) (lf 1026915279751708683) (lf 1812127763) (lf 1812127763)) (node (lf 130304007577741) (lf 1035922479140782124) (lf 130304007577741) (lf 130304007577741)) (node (lf 129755929673868) (lf 6493920521460625080328) (lf 129755929673868) (lf 129755929673868)) (node (lf 2023543) (lf 6493992586751244533782) (lf 2023543) (lf 2023543))) (node (node (lf 88520954912905) (lf 1008916276754251848) (lf 88520954912905) (lf 88520954912905)) (node (lf 819754100241744018) (lf 8486466143189543338036) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14430036119) (lf 6494019600652427411464) (lf 14430036119) (lf 14430036119)) (node (lf 3195157) (lf 7231871362397781671968) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 3293515) (lf 8781541985277836836906) (lf 1335443)) (node (lf 123705863954589) (lf 8486367048604578218008) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953575585) (lf 125351439925306) (lf 12953575585) (lf 12953575585)) (node (lf 1062975421309026468) (lf 6494001588452941152268) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 647185) (lf 702645113813434392) (lf 647185) (lf 647185)) (node (lf 12282355879) (lf 10469457948) (lf 12282355879) (lf 12282355879)) (node (lf 8486466157489772093574) (lf 9150666042126304673878) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 61030076833839) (lf 7231889370199221420052) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 83417800140907063963435012) (lf 1026919680415924276) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 7449468971) (lf 8486466138791496826924) (lf 7449468971) (lf 7449468971)) (node (lf 16040730831) (lf 7231799291609604079624) (lf 16040730831) (lf 16040730831)) (node (lf 25233924214) (lf 7231916392896497319958) (lf 25233924214) (lf 25233924214))) (node (node (lf 10671579283) (lf 15033491552) (lf 10671579283) (lf 10671579283)) (node (lf 11437512784544503578646) (lf 136351522422836) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2040009) (lf 7674701293364533772296) (lf 2040009) (lf 2040009)) (node (lf 3277083) (lf 1044939577892519968) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 7674755358550294872112) (lf 10000343173)) (node (lf 6644080675) (lf 8486529178191163850776) (lf 6644080675) (lf 6644080675)) (node (lf 6644342851) (lf 8412679173491640680512) (lf 6644342851) (lf 6644342851)) (node (lf 128108608413863) (lf 7305793435686459179020) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1433735) (lf 10201653272) (lf 1433735) (lf 1433735)) (node (lf 1908913) (lf 8486511165991677591580) (lf 1908913) (lf 1908913)) (node (lf 114912455614601) (lf 1117018059967381604) (lf 114912455614601) (lf 114912455614601)) (node (lf 1657386792661942320) (lf 8781532965983954173972) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 30238650343447) (lf 1116992772206690358) (lf 30238650343447) (lf 30238650343447)) (node (lf 62126769446959) (lf 1116987273641803820) (lf 62126769446959) (lf 62126769446959)) (node (lf 101553901350691461298454544) (lf 6051252706886319079432) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3187075) (lf 1044943975268007958) (lf 3187075) (lf 3187075))) (node (node (lf 103914386186381) (lf 868363) (lf 103914386186381) (lf 103914386186381)) (node (lf 12282405017) (lf 8265042165009354391606) (lf 12282405017) (lf 12282405017)) (node (lf 12913153249393488019486) (lf 8191264170624869285896) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3244331) (lf 1071984265401319456) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1630343) (lf 3342703) (lf 1044946177378304068) (lf 1630343)) (node (lf 55528357404707) (lf 8486276978811053899804) (lf 55528357404707) (lf 55528357404707)) (node (lf 13490495683) (lf 126456722931776) (lf 13490495683) (lf 13490495683)) (node (lf 128108608659657) (lf 7305586274501646270484) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 5436219409) (lf 85769020735495) (lf 5436219409) (lf 5436219409)) (node (lf 26941055131685) (lf 136349911810076) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175328513094792527882) (lf 6124949611188743929864) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9445818464107210014928) (lf 7305604289999667413014) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 7896026205551422750854) (lf 963875882433953856) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106114751766673) (lf 1035926877187293236) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761367) (lf 7305649318299359805448) (lf 1761367) (lf 1761367)) (node (lf 3211529) (lf 7231916395095520575514) (lf 3211529) (lf 3211529))) (node (node (lf 4228112411) (lf 9150287705672744402968) (lf 4228112411) (lf 4228112411)) (node (lf 1414164371814629402) (lf 8486529194683838267446) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101206689) (lf 7231790286609372577804) (lf 15101206689) (lf 15101206689)) (node (lf 3522869) (lf 1044949473765752868) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548899) (lf 3211591) (lf 8781559997477323096102) (lf 548899)) (node (lf 35736342732825) (lf 819738702179123224) (lf 35736342732825) (lf 35736342732825)) (node (lf 105565935550622) (lf 1026930672914726970) (lf 105565935550622) (lf 105565935550622)) (node (lf 195719848542276) (lf 7305604284502109274124) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1155085) (lf 85770966892555) (lf 1155085) (lf 1155085)) (node (lf 125906229502117) (lf 8486322014807327686684) (lf 125906229502117) (lf 125906229502117)) (node (lf 56630687948871) (lf 8855446079352376918102) (lf 56630687948871) (lf 56630687948871)) (node (lf 1974509) (lf 6493992585651732906004) (lf 1974509) (lf 1974509))) (node (node (lf 10134659219) (lf 94565113888779) (lf 10134659219) (lf 10134659219)) (node (lf 8707709976289488486564) (lf 11543199788) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465223) (lf 7453151213295266594824) (lf 5436465223) (lf 5436465223)) (node (lf 7986798679) (lf 8191093041535610290198) (lf 7986798679) (lf 7986798679))) (node (node (lf 1253525) (lf 13422878792) (lf 1253525) (lf 1253525)) (node (lf 169328347742228) (lf 8412724202890844700724) (lf 169328347742228) (lf 169328347742228)) (node (lf 1843415) (lf 8191120055436793167880) (lf 1843415) (lf 1843415)) (node (lf 3211543) (lf 1044926383752790048) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1089541) (lf 3244369) (lf 8781505959779352690736) (lf 1089541)) (node (lf 123705863938193) (lf 105563317338136) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953559217) (lf 126450951569466) (lf 12953559217) (lf 12953559217)) (node (lf 61029808136231) (lf 7453232280287582666764) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647199) (lf 83571943882776) (lf 647199) (lf 647199)) (node (lf 8486322024707295297670) (lf 8486367050803601473564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 9150612004428334268512) (lf 40136939708425) (lf 40136939708425)) (node (lf 13503516619794991923246) (lf 7453277320681902964756) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10537312403) (lf 1116991671687872523) (lf 10537312403) (lf 10537312403)) (node (lf 11879702699) (lf 8412724198492798189612) (lf 11879702699) (lf 11879702699)) (node (lf 14966972615) (lf 8191029983444245594120) (lf 14966972615) (lf 14966972615)) (node (lf 2105593) (lf 7305766419586253045782) (lf 2105593) (lf 2105593))) (node (node (lf 18143888236557) (lf 125351439925259) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819292327) (lf 1026920777309962294) (lf 12819292327) (lf 12819292327)) (node (lf 1117015867253129368) (lf 7305793433487435923464) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3277089) (lf 7674728328156437577760) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221601413) (lf 3457381) (lf 7674728344649111994430) (lf 13221601413)) (node (lf 11208532131) (lf 1035911484293300248) (lf 11208532131) (lf 11208532131)) (node (lf 13356277955) (lf 117660629778496) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941383) (lf 1044943974596919308) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695919) (lf 819740897712504839) (lf 1695919) (lf 1695919)) (node (lf 32438613270563) (lf 8486529180390187106332) (lf 32438613270563) (lf 32438613270563)) (node (lf 128107132035269) (lf 136354743648356) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507192107185) (lf 1044943975133790228) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 47832447049751) (lf 109960223064122) (lf 47832447049751) (lf 47832447049751)) (node (lf 62126769446929) (lf 136350985551916) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101206729) (lf 7010483398720960593928) (lf 15101206729) (lf 15101206729)) (node (lf 3260675) (lf 1071984264730230806) (lf 3260675) (lf 3260675))) (node (node (lf 103914386137229) (lf 16643981319) (lf 103914386137229) (lf 103914386137229)) (node (lf 1499289) (lf 8265105215404137693238) (lf 1499289) (lf 1499289)) (node (lf 14967038111) (lf 8781587002582412951560) (lf 14967038111) (lf 14967038111)) (node (lf 3457325) (lf 7231916400593078714404) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9739988966106397196292) (lf 3482023) (lf 1044957172494745668) (lf 9739988966106397196292)) (node (lf 55528357404677) (lf 94568469331996) (lf 55528357404677) (lf 55528357404677)) (node (lf 15369543875) (lf 9150666030031676768320) (lf 15369543875) (lf 15369543875)) (node (lf 16175145191) (lf 1044917586854330388) (lf 16175145191) (lf 16175145191))) (node (node (lf 10805715081) (lf 10469212167) (lf 10805715081) (lf 10805715081)) (node (lf 1351106279510458404) (lf 9150395803058917769260) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 15906513099) (lf 7231754255613330292744) (lf 15906513099) (lf 15906513099)) (node (lf 9445818464106941382832) (lf 6125039690877872898070) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 18143619768329) (lf 1026926277485690944) (lf 18143619768329) (lf 18143619768329)) (node (lf 16174817457) (lf 7379562419573154644020) (lf 16174817457) (lf 16174817457)) (node (lf 65427317907527) (lf 1044925282630533128) (lf 65427317907527) (lf 65427317907527)) (node (lf 3326217) (lf 7305793443383040573466) (lf 3326217) (lf 3326217))) (node (node (lf 6375858207) (lf 7084324427007554584600) (lf 6375858207) (lf 6375858207)) (node (lf 12953559213) (lf 125356540198966) (lf 12953559213) (lf 12953559213)) (node (lf 1859683) (lf 8191020978444014092300) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 7305766428382346068006) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 7231916403891613597738) (lf 1204357)) (node (lf 35736342700049) (lf 1008889885857628184) (lf 35736342700049) (lf 35736342700049)) (node (lf 1581121) (lf 117654858416186) (lf 1581121) (lf 1581121)) (node (lf 195719848296484) (lf 6493974566855176880140) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 95118293082253) (lf 117656804573195) (lf 95118293082253) (lf 95118293082253)) (node (lf 56628540137507) (lf 864776894657544220) (lf 56628540137507) (lf 56628540137507)) (node (lf 98531217821735768226848774) (lf 8855464093750886432854) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941677) (lf 6494001592850987663380) (lf 1941677) (lf 1941677))) (node (node (lf 12013723795) (lf 11543085067) (lf 12013723795) (lf 12013723795)) (node (lf 8707709976289488437388) (lf 864785693569187884) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6375989323) (lf 8781316786604770230280) (lf 6375989323) (lf 6375989323)) (node (lf 16712130775) (lf 7305658333195195957270) (lf 16712130775) (lf 16712130775))) (node (node (lf 1269787) (lf 1080981567373705302) (lf 1269787) (lf 1269787)) (node (lf 12685058197) (lf 123157382692916) (lf 12685058197) (lf 12685058197)) (node (lf 15101255881) (lf 7305703361494888349704) (lf 15101255881) (lf 15101255881)) (node (lf 3326231) (lf 8781415878990712094752) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630585349) (lf 3490135) (lf 8191237171017337569328) (lf 4630585349)) (node (lf 8264866511433774596240) (lf 8486466127796380549144) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 17248559281) (lf 868410) (lf 17248559281) (lf 17248559281)) (node (lf 13208400238163494748198) (lf 8191120057635816423436) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1187975) (lf 1008889888475185176) (lf 1187975) (lf 1187975)) (node (lf 1368201) (lf 105563585773596) (lf 1368201) (lf 1368201)) (node (lf 1477220814650114056) (lf 15033253984) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1080995317645164718) (lf 7305766418486741418004) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10268876933) (lf 864791188308672523) (lf 10268876933) (lf 10268876933)) (node (lf 11745452199) (lf 123156845821996) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412361) (lf 6125012661583527231496) (lf 53331750412361) (lf 53331750412361)) (node (lf 1941693) (lf 7305793441184017317910) (lf 1941693) (lf 1941693))) (node (node (lf 18143888187405) (lf 1117018059967332363) (lf 18143888187405) (lf 18143888187405)) (node (lf 16577388711) (lf 7379562420672666271798) (lf 16577388711) (lf 16577388711)) (node (lf 1654938) (lf 1044942874816839688) (lf 1654938) (lf 1654938)) (node (lf 3162407) (lf 7453376406470775062560) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3457383) (lf 1044946176975650878) (lf 1105927)) (node (lf 11476983971) (lf 131951596797976) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 9150593972437638709312) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266394310) (lf 1044957168736649228) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 2214731789) (lf 85765799510027) (lf 2214731789) (lf 2214731789)) (node (lf 90067113590792198824411146) (lf 125354795368476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 128106595131529) (lf 16107044970) (lf 128106595131529) (lf 128106595131529)) (node (lf 141303419363537) (lf 8781559987581718446100) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 84023517546408279781031942) (lf 7114014731) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879702701) (lf 8412535051706494795828) (lf 11879702701) (lf 11879702701)) (node (lf 15101206673) (lf 7674566185375712411656) (lf 15101206673) (lf 15101206673)) (node (lf 3326211) (lf 7231844337501482516506) (lf 3326211) (lf 3326211))) (node (node (lf 846763051944411276) (lf 6346382606463792283672) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1482905) (lf 8855401025763917086774) (lf 1482905) (lf 1482905)) (node (lf 53332689952801) (lf 5534689831825006821388) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244337) (lf 1044939578160955428) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13490004101) (lf 3375481) (lf 1044946177512521798) (lf 13490004101)) (node (lf 10773348927598900822020) (lf 8264952078723155656732) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490495621) (lf 123158724870216) (lf 13490495621) (lf 13490495621)) (node (lf 16712016101) (lf 7674539170375017906196) (lf 16712016101) (lf 16712016101))) (node (node (lf 14027071633) (lf 810742494416699403) (lf 14027071633) (lf 14027071633)) (node (lf 97318390292645) (lf 7896026213243641315372) (lf 97318390292645) (lf 97318390292645)) (node (lf 15906463885) (lf 8190984947447971807240) (lf 15906463885) (lf 15906463885)) (node (lf 811091) (lf 7231844335302459260950) (lf 811091) (lf 811091))) (node (node (lf 1261025489527685128) (lf 1080969472745799744) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 3959857203) (lf 105565196386356) (lf 3959857203) (lf 3959857203)) (node (lf 12618104422856248672326) (lf 7010510420318724866056) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293453) (lf 6125057710773940551712) (lf 3293453) (lf 3293453))) (node (node (lf 14966595743) (lf 9150359763266782461976) (lf 14966595743) (lf 14966595743)) (node (lf 12684992669) (lf 126456051843126) (lf 12684992669) (lf 12684992669)) (node (lf 6778806307) (lf 6051207673089068548108) (lf 6778806307) (lf 6778806307)) (node (lf 3309887) (lf 7453367402570055188518) (lf 3309887) (lf 3309887)))))) (node (node (node (node (node (lf 548869) (lf 3473729) (lf 7453376409769309945894) (lf 548869)) (node (lf 14966579351) (lf 8855247886883911794712) (lf 14966579351) (lf 14966579351)) (node (lf 35738356244511) (lf 136351656640566) (lf 35738356244511) (lf 35738356244511)) (node (lf 15369789635) (lf 7305586270103599759372) (lf 15369789635) (lf 15369789635))) (node (node (lf 221195) (lf 3506553) (lf 8191291228506517274698) (lf 221195)) (node (lf 12148121765) (lf 98966515908636) (lf 12148121765) (lf 12148121765)) (node (lf 1630279) (lf 1035937872572366920) (lf 1630279) (lf 1630279)) (node (lf 61030076801099) (lf 7231844334202947633172) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1812111379) (lf 963864887317676076) (lf 1812111379) (lf 1812111379)) (node (lf 130303739125901) (lf 9150404810258172526636) (lf 130303739125901) (lf 130303739125901)) (node (lf 129756332376260) (lf 5903624711100845686792) (lf 129756332376260) (lf 129756332376260)) (node (lf 2023603) (lf 8781370837496880168982) (lf 2023603) (lf 2023603))) (node (node (lf 10805780631) (lf 12886007872) (lf 10805780631) (lf 10805780631)) (node (lf 12148170899) (lf 109963242962996) (lf 12148170899) (lf 12148170899)) (node (lf 16577716439) (lf 8191102041038283653128) (lf 16577716439) (lf 16577716439)) (node (lf 3293455) (lf 7674584212968361459744) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204363) (lf 3195211) (lf 7305793452179133595690) (lf 1204363)) (node (lf 87046201075363972919820304) (lf 10201022488) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953575613) (lf 1117015860944044090) (lf 12953575613) (lf 12953575613)) (node (lf 1062977070778040516) (lf 8191075021639542636556) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 11611119757) (lf 131950455947275) (lf 11611119757) (lf 11611119757)) (node (lf 10847144912193109417990) (lf 85769020981276) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7896134315035445444742) (lf 9150621006130030886998) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129856897103) (lf 1044926382947483668) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 29138736029715) (lf 963869285364187188) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449485359) (lf 109962706092076) (lf 7449485359) (lf 7449485359)) (node (lf 14027448523) (lf 6272568599774962565128) (lf 14027448523) (lf 14027448523)) (node (lf 1117028512710705334) (lf 7231889371298733047830) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 87421711769747) (lf 1080987064931844192) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638307581975) (lf 1116991671688314932) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843401) (lf 8781442887394336833544) (lf 1843401) (lf 1843401)) (node (lf 3162395) (lf 1044931881311010848) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630683653) (lf 3342687) (lf 8191246178216592326704) (lf 4630683653)) (node (lf 1335331) (lf 8855446045267516456984) (lf 1335331) (lf 1335331)) (node (lf 4765294659) (lf 900825485704495168) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777095) (lf 7453340366678639755276) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1433739) (lf 1080947482513244184) (lf 1433739) (lf 1433739)) (node (lf 1908901) (lf 8855401011470265925660) (lf 1908901) (lf 1908901)) (node (lf 128106595147973) (lf 8855473108646722584676) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129856716849) (lf 7674728321559367811092) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 6641530511650192507012) (lf 100062672109579) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040583343) (lf 125355869110316) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502259728) (lf 8191047997842755108872) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17248821441) (lf 7453376400973216923670) (lf 17248821441) (lf 17248821441))) (node (node (lf 103914654638235) (lf 131950455947370) (lf 103914654638235) (lf 103914654638235)) (node (lf 9076653868811560468630) (lf 864791191127326774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913153249393488019486) (lf 1044943974328483848) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326247) (lf 7674755349754201849888) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122439) (lf 3457387) (lf 8191246189211708604484) (lf 1122439)) (node (lf 8338730055520019054755) (lf 7084324429206577840156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55530236715013) (lf 9150611986836148224064) (lf 55530236715013) (lf 55530236715013)) (node (lf 9076870067985174806694) (lf 6272568606372032331796) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 5435957257) (lf 1026906486007955484) (lf 5435957257) (lf 5435957257)) (node (lf 94569476931722) (lf 10469851164) (lf 94569476931722) (lf 94569476931722)) (node (lf 1663051) (lf 5682227753418909384712) (lf 1663051) (lf 1663051)) (node (lf 141303419314353) (lf 1071984264596013076) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 7895918115861830975622) (lf 1105978) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953460909) (lf 900818886352912436) (lf 12953460909) (lf 12953460909)) (node (lf 1522263958621798418) (lf 6272631650169745866760) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 3547567) (lf 7231871359099246788634) (lf 3547567) (lf 3547567))) (node (node (lf 4228128799) (lf 8412417942723020161048) (lf 4228128799) (lf 4228128799)) (node (lf 1116998272919437464) (lf 1008906379203444790) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 15101321377) (lf 6272559594774731063308) (lf 15101321377) (lf 15101321377)) (node (lf 3424565) (lf 1044943976207532068) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548875) (lf 3227973) (lf 8781541983078813581350) (lf 548875)) (node (lf 35736342749209) (lf 8264961083723387158552) (lf 35736342749209) (lf 35736342749209)) (node (lf 11732412989545260630046) (lf 1116998268757737530) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1035953273856082082) (lf 1044917586317459468) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1269899) (lf 3416479) (lf 1269899) (lf 1269899)) (node (lf 15369412773) (lf 7896026204447548293148) (lf 15369412773) (lf 15369412773)) (node (lf 56630151028807) (lf 136352864600136) (lf 56630151028807) (lf 56630151028807)) (node (lf 1630363545428901930) (lf 1044923084412551188) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3422740499) (lf 1026915282369413164) (lf 3422740499) (lf 3422740499)) (node (lf 103915460010125) (lf 94565114003500) (lf 103915460010125) (lf 103915460010125)) (node (lf 129756332327052) (lf 7010429355525432049672) (lf 129756332327052) (lf 129756332327052)) (node (lf 8121147495) (lf 7231862349700968775702) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805780629) (lf 1026930675263766600) (lf 10805780629) (lf 10805780629)) (node (lf 1482805) (lf 8855401024664405458996) (lf 1482805) (lf 1482805)) (node (lf 135804653068487) (lf 7231889363602151653384) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227925) (lf 7305658338692754096160) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 3342667) (lf 1071984266072408106) (lf 1597587)) (node (lf 106113677893785) (lf 864774698452910104) (lf 106113677893785) (lf 106113677893785)) (node (lf 17248559295) (lf 1080989262411497530) (lf 17248559295) (lf 17248559295)) (node (lf 1062977070777794724) (lf 7010510422517748121612) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 385035) (lf 774702707851493400) (lf 385035) (lf 385035)) (node (lf 15503581351) (lf 7896071240443822080028) (lf 15503581351) (lf 15503581351)) (node (lf 8486466157489704943750) (lf 136353804124246) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 110620845065368920025317422) (lf 1044928581970771988) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10182728842672787832836) (lf 1035926879402246196) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4228243495) (lf 963864885371519020) (lf 4228243495) (lf 4228243495)) (node (lf 13893198023) (lf 7305586267904576503816) (lf 13893198023) (lf 13893198023)) (node (lf 25233924214) (lf 7305703369191469744150) (lf 25233924214) (lf 25233924214))) (node (node (lf 711654513434574986) (lf 15033171979) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 11437512780695877238806) (lf 864791188308705334) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1646745) (lf 8191210127429340741640) (lf 1646745) (lf 1646745)) (node (lf 3178785) (lf 8781505950983259668512) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074084997) (lf 3375461) (lf 8191291214212866113584) (lf 11074084997)) (node (lf 2886000675) (lf 1026904285038542872) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 8486466149786613104704) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526599) (lf 7674728317161321299980) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1695879) (lf 10200743947) (lf 1695879) (lf 1695879)) (node (lf 1908873) (lf 1008892085552283676) (lf 1908873) (lf 1908873)) (node (lf 15638012103) (lf 15301689444) (lf 15638012103) (lf 15638012103)) (node (lf 202317723467824) (lf 7453376399873705295892) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 47830836387863) (lf 12214919222) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737416605713) (lf 11543593004) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448521) (lf 6125039683181291503624) (lf 14027448521) (lf 14027448521)) (node (lf 3195139) (lf 7674755344256643710998) (lf 3195139) (lf 3195139))) (node (node (lf 88521223348365) (lf 1117024658043895920) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711606453) (lf 8412616117599299239990) (lf 16711606453) (lf 16711606453)) (node (lf 15101321431) (lf 1044946173351772168) (lf 15101321431) (lf 15101321431)) (node (lf 3309867) (lf 7231871364596804927524) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1122313) (lf 3375473) (lf 8191291225207982391364) (lf 1122313)) (node (lf 55528894275619) (lf 774704904928591900) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907571876035) (lf 1080969471202246720) (lf 125907571876035) (lf 125907571876035)) (node (lf 15638257893) (lf 7453160227091591118868) (lf 15638257893) (lf 15638257893))) (node (node (lf 9731940489) (lf 85769020735499) (lf 9731940489) (lf 9731940489)) (node (lf 26941055131661) (lf 7379508371979579588652) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695947) (lf 6272523563778688778248) (lf 1695947) (lf 1695947)) (node (lf 9445818464107210014896) (lf 7674539171474529533974) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1253401) (lf 963875879145439243) (lf 1253401) (lf 1253401)) (node (lf 132504104607917) (lf 1080962874132086836) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232641470535) (lf 7453223270889304653832) (lf 52232641470535) (lf 52232641470535)) (node (lf 3227913) (lf 7305703371390492999706) (lf 3227913) (lf 3227913))) (node (node (lf 6375596059) (lf 85772107743256) (lf 6375596059) (lf 6375596059)) (node (lf 1414164371814563866) (lf 1026920777712959542) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 17248821409) (lf 7305577262904345001996) (lf 17248821409) (lf 17248821409)) (node (lf 3359031) (lf 7305676356389798494246) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 8191291208715307974694) (lf 77978150488493595035746308)) (node (lf 53328528777241) (lf 8855256894083166552088) (lf 53328528777241) (lf 53328528777241)) (node (lf 105565935485086) (lf 13422362682) (lf 105565935485086) (lf 105565935485086)) (node (lf 195719848542244) (lf 7674539165976971395084) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 80999653353768227677749252) (lf 94567060045835) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8412526040113556504708) (lf 819740901202378780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98530627489893313900199942) (lf 123159664394326) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177901) (lf 7305649324896429572116) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 1116987274648551468) (lf 10403094675) (lf 10403094675)) (node (lf 8707655931444491223180) (lf 8265006130714777223212) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6376005711) (lf 7674512142180183867400) (lf 6376005711) (lf 6376005711)) (node (lf 7986798647) (lf 1044925283570057238) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805780617) (lf 1008923973335646294) (lf 10805780617) (lf 10805780617)) (node (lf 12685058227) (lf 8486511179185817124916) (lf 12685058227) (lf 12685058227)) (node (lf 1761481) (lf 1044928581165465608) (lf 1761481) (lf 1761481)) (node (lf 3227927) (lf 7305676353091263610912) (lf 3227927) (lf 3227927)))) (node (node (node (lf 872488965) (lf 3342673) (lf 7305793455477668479024) (lf 872488965)) (node (lf 123708011454621) (lf 8486403077401597247512) (lf 123708011454621) (lf 123708011454621)) (node (lf 12953559201) (lf 15435874362) (lf 12953559201) (lf 12953559201)) (node (lf 65427854647335) (lf 8191102043237306908684) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 647215) (lf 864774700399067160) (lf 647215) (lf 647215)) (node (lf 1368229) (lf 864776897476165660) (lf 1368229) (lf 1368229)) (node (lf 44535120453641) (lf 125359358771296) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192058031) (lf 7674638249566820237332) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12147925139) (lf 12080021511) (lf 12147925139) (lf 12147925139)) (node (lf 11879702695) (lf 8486511174787770613804) (lf 11879702695) (lf 11879702695)) (node (lf 16040714439) (lf 1044917586049024008) (lf 16040714439) (lf 16040714439)) (node (lf 2040041) (lf 8191210135125922136086) (lf 2040041) (lf 2040041))) (node (node (lf 2214830107) (lf 1080989263955099748) (lf 2214830107) (lf 2214830107)) (node (lf 12819292311) (lf 100062672142390) (lf 12819292311) (lf 12819292311)) (node (lf 14966939803) (lf 7453367386077380771848) (lf 14966939803) (lf 14966939803)) (node (lf 3195173) (lf 8191237162221244547104) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3539301) (lf 1044942878440718398) (lf 11074183301)) (node (lf 11476967587) (lf 126454038577176) (lf 11476967587) (lf 11476967587)) (node (lf 13624713411) (lf 8412724209487914467392) (lf 13624713411) (lf 13624713411)) (node (lf 135805726941351) (lf 8781541968785162420236) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7600842271574581133446) (lf 819740903148535836) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 58827831877675) (lf 1026906484061798428) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912455598217) (lf 15435907174) (lf 114912455598217) (lf 114912455598217)) (node (lf 141303419363561) (lf 8781541973183208931348) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 84022336846697872777953286) (lf 117653516009479) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11215908654132681342992) (lf 7084369478396991160372) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16174948553) (lf 7231844327605877866504) (lf 16174948553) (lf 16174948553)) (node (lf 3285391) (lf 6051252716781923729434) (lf 3285391) (lf 3285391))) (node (node (lf 720662262378037388) (lf 16644104312) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 2039991) (lf 8412679167994082541622) (lf 2039991) (lf 2039991)) (node (lf 1008928926440472734) (lf 1044957168468213768) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3522861) (lf 7305703376888051138596) (lf 3522861) (lf 3522861)))) (node (node (node (lf 79791760533807327459983364) (lf 3359091) (lf 1071984267817238596) (lf 79791760533807327459983364)) (node (lf 55528894275589) (lf 6715425576528734748700) (lf 55528894275589) (lf 55528894275589)) (node (lf 1646789) (lf 136352327729216) (lf 1646789) (lf 1646789)) (node (lf 15638257865) (lf 8781325800401094754324) (lf 15638257865) (lf 15638257865))) (node (node (lf 11879456905) (lf 10470088732) (lf 11879456905) (lf 11879456905)) (node (lf 1351106279510458380) (lf 98967589650476) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027415693) (lf 7305541231908302716936) (lf 14027415693) (lf 14027415693)) (node (lf 9445818463007429755056) (lf 6272613643467817746454) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 18143619751945) (lf 1035933474257108999) (lf 18143619751945) (lf 18143619751945)) (node (lf 8855301943827497320592) (lf 8265006135112823734324) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232641372183) (lf 8781388844198808289288) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178765) (lf 7453376403172240179226) (lf 3178765) (lf 3178765))) (node (node (lf 10805829787) (lf 8264916047727113371672) (lf 10805829787) (lf 10805829787)) (node (lf 12953559197) (lf 1035927976967716918) (lf 12953559197) (lf 12953559197)) (node (lf 6913040483) (lf 1044916486805815308) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 1044939578295173158) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1335429) (lf 3424585) (lf 7305703380186586021930) (lf 1335429)) (node (lf 53328528744465) (lf 1026904284635545624) (lf 53328528744465) (lf 53328528744465)) (node (lf 35738356162593) (lf 1117010363385823290) (lf 35738356162593) (lf 35738356162593)) (node (lf 128108474425541) (lf 7231844329804901122060) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 10537279629) (lf 123154362793995) (lf 10537279629) (lf 10537279629)) (node (lf 56628540203047) (lf 900805692213379100) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768159698950) (lf 9150611998930776129622) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 7231871355800711905300) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 11543863340) (lf 12013756563) (lf 12013756563)) (node (lf 1433647) (lf 8855301941074556616748) (lf 1433647) (lf 1433647)) (node (lf 7449731147) (lf 5682272789415183171592) (lf 7449731147) (lf 7449731147)) (node (lf 16712130743) (lf 7674593214670058078230) (lf 16712130743) (lf 16712130743))) (node (node (lf 85231410240267290920763402) (lf 1117010364392734806) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12148056213) (lf 8486529193584326639668) (lf 12148056213) (lf 12148056213)) (node (lf 16711950551) (lf 7453277314084833198088) (lf 16711950551) (lf 16711950551)) (node (lf 3408153) (lf 7231916398394055458848) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1409392645) (lf 3178845) (lf 1044942877501194288) (lf 1409392645)) (node (lf 8265006124671624773784) (lf 117657945423896) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17248559265) (lf 1117024657037197370) (lf 17248559265) (lf 17248559265)) (node (lf 131407277777123) (lf 7305703363693911605260) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 1302673) (lf 1026904286984699928) (lf 1302673) (lf 1302673)) (node (lf 1908903) (lf 109961632350236) (lf 1908903) (lf 1908903)) (node (lf 1477224663142154248) (lf 9150666047623862812768) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 131957436039342) (lf 7674701299961603538964) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 12147957909) (lf 900819990092513334) (lf 12147957909) (lf 12147957909)) (node (lf 12819226795) (lf 8486529189186280128556) (lf 12819226795) (lf 12819226795)) (node (lf 62127843434569) (lf 7231817306008113594376) (lf 62127843434569) (lf 62127843434569)) (node (lf 17181802684) (lf 7674728322658879438870) (lf 17181802684) (lf 17181802684))) (node (node (lf 2214830101) (lf 15301640199) (lf 2214830101) (lf 2214830101)) (node (lf 16577388695) (lf 7896071254737473241142) (lf 16577388695) (lf 16577388695)) (node (lf 794653) (lf 8781532959386884407304) (lf 794653) (lf 794653)) (node (lf 3211559) (lf 7674737335355692335136) (lf 3211559) (lf 3211559)))) (node (node (node (lf 73735) (lf 3506535) (lf 1044949475510583358) (lf 73735)) (node (lf 12013854883) (lf 136349643374616) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 123158187999296) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394278) (lf 8781650055176219508748) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 3288473613) (lf 864776899422322716) (lf 3288473613) (lf 3288473613)) (node (lf 90068884478223274941366282) (lf 1035913683316555804) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15638077641) (lf 16643981418) (lf 15638077641) (lf 15638077641)) (node (lf 132507191877809) (lf 8191291198819703324692) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118207768879251) (lf 9329000506) (lf 118207768879251) (lf 118207768879251)) (node (lf 106114751783085) (lf 8486322028001467220020) (lf 106114751783085) (lf 106114751783085)) (node (lf 16174948497) (lf 8191075019440519381000) (lf 16174948497) (lf 16174948497)) (node (lf 3350935) (lf 7305631313796454940698) (lf 3350935) (lf 3350935))) (node (node (lf 846764701413179532) (lf 6641530511643681980440) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 2039989) (lf 9150548930943806783542) (lf 2039989) (lf 2039989)) (node (lf 6510223393) (lf 5682263784414951669772) (lf 6510223393) (lf 6510223393)) (node (lf 3260721) (lf 8781505953182282924068) (lf 3260721) (lf 3260721)))) (node (node (node (lf 13490069641) (lf 3408249) (lf 8191291226307494019142) (lf 13490069641)) (node (lf 11611185315) (lf 8412526031313100505116) (lf 11611185315) (lf 11611185315)) (node (lf 125907571875973) (lf 1026930673317609544) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241481) (lf 6051252713483388846100) (lf 15638241481) (lf 15638241481))) (node (node (lf 14027202705) (lf 819749693805658123) (lf 14027202705) (lf 14027202705)) (node (lf 97318390292621) (lf 8264961094718503436332) (lf 97318390292621) (lf 97318390292621)) (node (lf 15906513093) (lf 1044912088490803208) (lf 15906513093) (lf 15906513093)) (node (lf 811059) (lf 7305631311597431685142) (lf 811059) (lf 811059))) (node (node (lf 1261025489527668744) (lf 1080969473014235200) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 3557187603) (lf 8265042163909842763828) (lf 3557187603) (lf 3557187603)) (node (lf 12618104422856248672278) (lf 7231871349203642138632) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3162383) (lf 6493992592248802672672) (lf 3162383) (lf 3162383))) (node (node (lf 10671579287) (lf 94568200896536) (lf 10671579287) (lf 10671579287)) (node (lf 864795044384964764) (lf 1080963973644107830) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7181492323) (lf 6124994649384040972300) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 7674728331454972461094) (lf 3350935) (lf 3350935)))))))
set_option maxRecDepth 524288 in
private def p34227 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12be03684ae8ffb21143fe482f8ffe20ba8b9c5570a0d1e9e44587a6a1ef0c8c06f90f705de465a3e2c01722e61f128edc10502e2055a8ecc08f0406474a86fc1f901ad428604890a0a157014485542a380c60a8a05cc0b921be210a3c2c7850171475e020912781ba449a8eac0ff0a52035a8e9c0ff23a314ac06b47bd8f7a026a1b1c36301ad1e4643487908f271e4c445878b025d468604491588eff02e48d0877ea39f204c3b551cd8bda15828d7c05f235d472e03584cb0c9a12b289cc0fd227146fe2278781817246fc3c051c9811a024c28551a3889e468a895d12b0171471e19490f6a38b2054413c88d104d470e048833501ad470602f80b90efe222c3b58079000a466a8dfc88d104e13a2896c43b0485205e05c912d02b11e0e05c877f0f06222c43d876b102e01dc0038496a37302e43bf8783111621ec3b588172372125a8dec06b066e035a8dac1ed010e46d28ddc6c70a9146e60038078a36f0e9c88451b5821a0e9c8ac51b38746106a8d8c037013544e60c29138a35f0d6c86090f6a357144c02f844f235546b602f91ab896e12628d4c32922bd1e263c480b8a34f02e43bf888b0ed601e28d2c05f02ea05628d1c68909d9468644588310a91467e3bf80b8a33b12dc2a3519ba1f60a8a8ccc1430ad521e644788790e05465e04b877d8efa1f128c9c05f232546563b787dc80f7017c03d5193807601d28c8c17501c60c8c884518f80be447289bc41f06b5442602f9137108a1f141508011000a442289bc05f0ee61e6c89b512ba2560a9a8c6c7970f551d4600b80b90ea21d3a3e7c8450f9d44460489110a3170cec36142fd84ae0bf28c4c069040e16240b3480f90f6203a8c3c257063120763ff881c8f7b1ef405c51858f0202e23abc3e901721d5c0cf518386761bb28bac09122e946068bb842485fb024417e82e6a2ff4574111517d8ede1dea8bdc20122f30ce420b42dd81120b723fac88f0fe91df6422877ca2ef2204402517584ba0cf41745173908a1d6286fc8690f091fce86f87f29103220c44047878f0e02e28b8c171072545be1be8392a2db1084400c8010fe545961349164a2d743a41c8516986fa0e428b3c201083545961c887ed1016222484b512381e2448a3b4c37d07da1da43f951638a5a035a3afc0ef0ebd435e05f80c521ad455e1be91568f93222c3e45161849e18d4154515f817244ac87b47c190f61f028aec7b30edf21ec3b7514b80c6452a8adc1750445456603080b9225a05728abc39104c20fb28aac8910fe5454e04282f301354546069841aa29f0e448a6d0e90e590636026818ca29700e403a4779911a1de2879d0f306b145060448063049e450416f87bf111a1f2a895d12b0f8145260319140a24f078c0da80b901321ef63bf888b0eed1d7e046804b01511d6e40e80b90ebe1e223a6c7bd0f8a1d343ad876b1036449a8a3c7830171449e8938078a28b21ec40b51438f8a211440d5141849e0a8a89fc1cf047544f62278577093d44ee07e91398bda090a89bc0750006055a89ac09706ae44ce3bc9131911a1f6a897c0930a4e035a894d12901711e5e43d8796a25b1e5c895c87b0f0544a63c290b902ad1f863ad87e0a24f001c24c512588e6189a891c08d039e435a890c88b0f25447e030803b01c605d488ec07521e302e4878876a8f5b21a43d6511b876a106a88cc1990475441688287bca22f07ac0ab511591161ef2889c42b082d1ea644687a8a223095c17448139116204a3abc7a90ea322343c0400983421ea43d687510eae1e0441580b9001213a2887c7ad10d220aa886c0b90f021d443d481a0a21704540b247998f3221a43e1510982ae01d4883c793220b222c3b55103911a1e3287cc09121f144061db841aa1ff1d6c3e250fd846e17ca431c88f10c543ee3e280b90eb61e1a87cc33f05c943de12782a0a1eb0d5c879c0b90fb243c6445877ea1af014c0544873817e030420d47638ec621ca3f8c4810c4d105629d85068827105406884128ecf1d9c3f84261a1ae1fca12fc25f04c21c2a877c70f0e55434e86987f2a1db0df4875c72f072643a643f87e5911e1f923b0c8810ec22014210483b90761da63b4887d0e5d439e1fd873ea1b3082486c8416a1cb048c1c950e384b200ca400c769100143861108422a1bf1da44008422a1bb108c1d690db90021fbe44887eea1b303542eb50d791221f8a86ac37b07251e8e0a883ac8ecb1d943d150d3912221f2868c89110751f9e44187e6a19f00b4017860ea19b0d5410e8424a1970cf417150c98d32120428350c788d2005c406888b0e954316440888310910c0619f82e285c3095c18082e0a187164409050c18f7a222c3ec50bf87ea1cfa85ec0c301a608f20c6c06701ea063404050bb903242e64348798a16f12a4325c6410c961c2a12dc0c9019e00ca12cc25904b61c2a85ac06d0a5e129a859c6ed0dee0cec420c53901ad065e07a8067032e136c04042459116210211fc245017e08fa858c52b0ac117c62f8873ea15f1d1c39f50ad8a5201b426184550951429e29490a6a157019c07c84d7010142a629484cd094d429e2668560a14b0ff439f50a387ee1cfa850c34105c9427e3968617213b21fc428c88f10a1426e34e873ea1331c4439750978e261cba84ac72f0df60e42849c3510d9d42461c0840307d5423e12e833d0569) (ReplayFast.packedGroup 6 0x213a958c74124614abe2fa8690a55b116c25452ab8e821cfa954c7ed07214a9e240856aa54b1c942c952a38e8a0dd437752a18e861cfa94fc3f30e7d4a76240862ca537045c0d752998fee1f9c8b75297867e105a94ac87f0e5d4a4e3a2873ea523118c30a528f828215aa8bbc6090c0e00ca347c08b01121a3a116c22d0be508d68bb8422845b08d411680d6a51b050c1d042f786a20bda945c37d07e14a26045808925014a1e395928591022192941c8810e5d4a062fc8690a2cf0cfc8b3527f80c6206c8a290ff24fb451c00682a2a4f7022c28f8824a4f3023407880d6a4ef115426284a6881f0fa42075275893249ce8e78078a4e349c469581f51a6949c60f881f31b5d49be0fe80fd23a142ee030857710ea42ec0ae440d864a107c3c387fd081949b68e78076a4d749ac6ad80db1c4549ae07180dd19f1174e2e985b8a4d307fc08d81aea4cf1a7428652658186030435f5263823e06ba930c41f03ce442a92fc1f1074e055a92ec58902d9496e08b81f7038606ba92cc0df0f2a44fe3bc809a861b03ec186913ea4af1f1415150878412175a83dc0a703b541e683d85170a4241e283dd0870a2a41ea32ac02f023212bc327c64f0caa1c2a92ac60f0e15494e36a8376861b448c1868438a4a30c3434a837688bb1174385524f903a125a3abc08906561d5a882d105054511060cc82428873110421c873ea49b14a4254520988624822925c477010149260c59188a48f09248c9922ba20a0a82152d22b0549491626384a8a4871dac28b8824a48301a410280d6886b10d439f523f80ae04541cf923d8306051a91dc185047548e686d8420a46f10ac20852358f3643fc8e350df80d2437a371c6eb0dc61cfa0cfc3e903da067a919c3390412474a918c6950e7d21061048840a45f111c24b51f5840a01a48fa522d82ce00bc25347b1844a02643bc87b0a3f714e48fd4841868e2102915d143093945768ae8224a4531614913c535094d48963d381a0a4470df41f552218a52129a096c78b0f5e04b4111921f87221f9440184208dcb1b94370873ea43b030405f8416a4371dac8f5431186220c3c39f442f885e1cfa90cc585094d485e8d98866a42b15dc0ae5213805a0a5a908c2092335483e112878f0f6546360ac918d034148362c4816a8f2304bc3c88754a4171154257520983f6105a903c3a3082148162b68631095d480e12c8296a40344148e351ff8ede01e28fec5ef0e7d47b601c91eca3f70d1c3604317883a090a189c3170e7a0c4a8edc5570ded47561a38416a36b471c3cc9116a363107420851af8ede01d28d6c039234b47b403a478f8f1e04ba8d1d10700e9116622c870aa33f01d48839116a3370d1c20c5191864644ae06f804105e644aa8b0c4cf095945060ba9116a15f014c0e790aea27b163425351378f820a8289ad143093100260458008a257021489a50f7810a43da3dec0850f79447e031919aa16f018c89547698e261da2448c06d216d223e19191ae8e9b01943a6488d83ca447a445c325226d220e04591a290f70cbc8da487780ca458243ac51d227921b60f291da90d701b48ea486983ca4692433c1e52321218628a91ac90bb02148d848538652450203cc05f00f101d602f807480ef017c03b419f810e067a150c0630541026e042809a85bf022416f41a1810e06820d2c0870349126e032849a8933019424c4097810a025a24bc065092d127e032849e893b019424e41a3810e068a152c06305490aa603182a8854f018c153415d80c205720acc06102b1056e030815a82af01840ab44e9811613a2275c08b09d50266042809889db022c276481f9106207a3d0c8830f41213644188528fa3223c3e8475390f61d4a3dcc87b0f711e3e43d878e904b222c8cf474b91161d2a405c88b1049202640588088fdb202c3f647d790161f5a3d2c80b0f49212e426884a907b213441e4823909a208a42cc87510cd215643a885c904321d4410484790ea2152381c8910e05211644888608fff224442c45678ffe159a421c7ff10d920fe3ff8846906f1ffc41b4839908a21aa3ddc8450f751ede43488428f6b21a43da474f911a1d3a3aec88d0f6d1c0e43b87028b8320fc2e045679072159a00bc75d002d1d663ac80168eab1d5400b47538ea6005a3a7c74f002d1d2e3a58016a217038c02f910aa3f30fa40f6832b0819471e03191c6a22f04340309116a39714a48e550cb8122432a180c09106010b8604882e0a15301b485450a781f2429a15ac06b05690ba604882e885c7024417142e581220b92173c09105cd12a603684a882cb01a40b2416b80d205aa0b6c06902d90206033808081530234054416980d205a20b3c06902cd06be04781ae895701b425544ad80da12b2253c06d094d42d622d90b4832f01440cb508f80d6423a8fbc5030e7d47d61a39162a29703a40838177036600e48a551f38d321cfa8bfc06903f206140b2510ba2fe01d20c0c1f900d2060488551f1807247be072914ba29647b63b6878d911a1e3409747d590ea1f528f5c0e5229547a621f873f0d320f6c14b50af81e20234054823b215e1a741fa8314a3cf1d1c85f50af81e20234054823d04761a7418790aea3cb0fe434e8314a2630c94074841f06ad1f2e89887caa3c71d1c1fa909aa3c31a7428351df8db247328eec1fd0bce08f28cbc5e7047d)) (q (ReplayFast.packedGroup 6 0x4e466db8067278234ec68281e5020a05c49c853c1819a032c033805d010e04340f5887b262646148ac87a90746068420c82171aa9352e03480671a72352c68e918d1ac536de035806900ce349469e8d0b231a353a473c4b3096e14f42a184b111ce019c6dd80691a5a01ac6bf898b019a032c2b581950b6a15b46db8d3f10f636a434a873f277f109c20b4db780ce01ac6bf8023003216dc6db844f09d220a48a293171b7e1b4439f839d0396051a9dec44f09d14eee0f593129aa310141f54933819a032c4854911859a1bca485c427083123ee1ce83f702760f9a473c695096612dc4c580cd00ce009439f88e707fa0fec17182cd058e19d433d88fb12021cc443f8851121624cc6c682f119e2177c0e98d52921724449dc890a92670bcc1768cef03a6177c6a84901922e24cc13989ba91f7019c6b488fb10fe1cc44eb48fb80ce00941fe80cd05c6359c1fd87e5277623ec8b48900a7770bbc67581d30bbe3532473c98b0b7e23cc398848110fe239c428867511d64ee62fb8614a6874d0c39848d18e7e032c05e80670046006494f843707ea0fdc05481af11a24ede4698d0719c606d468248d391a633a40dc8d3a91a706f40d98ce691a323cc46988d10e62120443f88e710a24ed6139861c849b09342298045002e207424f53a7819e032c2eb478f8f1e02629c8c817113a166c449498b8e6e262a7e5d3a7128525f64b8854112f9262e2cc898a931b019c68d498ba7223f2c4c6898b02a216b41eb893e93173f2c4c5498d9f96032c1f180bd272205bc121898d019e032c03485d71e0549d600a800524e9262e2d6898aa767175c6af498d8b5a26327e5c0cb1f96033c2eb93a4a76301a40338d36a75f019c6b049c78d2a271a9d6c6930c4d4eae34a939ea75301b49d484b709723b0a9d4c06d00ce344c2598d10a74f15044a44149829a05243a853a580da019c84193a3896e375a9d0c69b0e7d4e7e45e8541118d4e768c9876b053e209290fc37b243d4aa695492b4a71f46541ac4fcb819e032c9c78fcaa72b0aa43cc815c9f974e440b780cb017a4e4c9c885ad272a1cd439b80671f9637449cdd3970e7d4e5639b816f00ce4e646eb8fcba72a05d47e55399819602f412183f704794e5e06780bd0d2a15829cac0691ea54e4e1f182429b5f01a40338d35074e36ba9c8c5b111994e3e2cc85d6a71b1cfc00c80250d321a7414b52b787fa4ada9c5c069271305d40bb8e74931b263445c822112d54e1e0ba81771ce14e1646188b9092222ea9c1c06d00d618143315349819e02f49a453818ee2206425b8497000e01da9bfd10702b54df6191911e8e9b1d3415150dd83d607b486e50dba1b6108a9bdc24926f30cc415151ff8a8e03be8ff88348097012c0778080a6ef144c407c4e908d2203c414425b84b612a29bac53709514dce06180c10d8520b619380df228d1abe27686af107220b29b8c1eb021a05729b7c06103e61e1a9b6c0f1038a02a29b5c45f0e151bd619482a88de31bc439c86f4a6d3072494d536783e205722e9c4ef0ba546360f5810d036605c48c65365844208d611a8730a6c721143f15361833a0fb29afc4e70d154d7643f88510c294d6e392870aa6b317e430a53578b724ab42c9466d8c0a19b29aac7390bd6143a9a9c387026e0e829a8c6a10bfe1a2a23fc3fd0d3a029c18c446f88de11fc019534f8bf2185c954d2a910ad4d3604680910d360a5418d534b850e0c4a882d10500f119b63368626a6931b642b053478d261cfa9a2c28f0c514d0e43f87e522dd4cce34a9332a683185c99fc8470fd14cf61bd812b07254cee046808f03b94cbe1fb808d011e4cba99cc51f0d6620e43c353378fce45a299ac87f0fca45a2999c093011a156c28553318bf2185a997c23703b51e8e38c87a28c7f18fc385532b87f24caa996c69706314cae143831a8ecf1c4c1d6872f0ece2222994c5610a154c9e049808f0b794c96389838108064372991c08d011e076a990c1650b3605b270bc1bd0366385a37ec6f90dfa15f2131c26304ca1c2a98fc08906421e1a98ec51b089e127c8e284eca637179c2eb531980c609243a5524588aa491298bc51f089e18d424f53158c6a1272989c10d102d4c46045851d10494c3e19781f5228d4c3606f80e919d14c2e1248278a61308040d7530781f607ec06b530589f21cfa981c0fb03fa035a980c53709594bfe2188410a5fb10ec2169030892704340f58061230a451c8ac874f0f82124c15450958846200c40287e511024252027c04f01014bee2fc909ea5f3187497bd09d0e59163e2c7845ca5eb07ec2ca8242a5e71d8c44252f1846a425a977c6990d094bb62fb85ff17dd49b69368496a5d703f40788df2a4e7145425b927309394ba619183271d514b9e21681fb01821062972c65905694b8e22a85088f1f1e3c3bd52e1a35e1dea96fc6990c4d4b768d18158a5b70b1c6e952d981220cfc06b52d789e637c296ac105021a377a969c74f0ed94b4603a876d0ef2217240bc061102d4b3e02c8032a59b182c391870aa597112422390428f970c841ab87cb05b94b2634c862ca58f0c8412582ed05bd44ce8998358a58b1b1c1ad52c383fe046c0b652c18b0a4afe29a84aca55b14bc9564e739ce6161473652bd84020cfc20852bb8bce16ea95cc7e710094ade05381dea56b17dc30b52b38ffe) (ReplayFast.packedGroup 6 0x207c74cc4bb1d23118c2b549c9915201ac0368ea1066201a473685e1111a1aac4e44e83807601ac0368ea1066201a47368ed100ba1cc4443884b0bc205d40f285bf23261dac3b6927b0ef23b3c04c8e7989ee37ba73bc06d27891f7612684b1096a090476384810fba39be1638e988fbb244c0358ea5007601a4738898b0646399c20e87dd1cde0f6c4804e6f8e62221c42585e1270e07942df910a8fbb107407282eb0d3a0fd41ab873f0fba10fc3b78e8d270e01d2733c06b1d4a0c8c072824900d239c406584411d1a4e1c0f28867232646dc1d1876b1d7e44548cd82a30c6a3b8a220c0cb017a1102489c2cd1d6d090606780bd0ac24d24489806b1d3e3b3431a83310a461b14066802504823b1422786af0d120ba4756424180d63a7c3748eb101ca3b3419886c5019a009427b86e51bda021412082e31d5a0bbc8a4877d10b9244e37486c509e6140437289131cde37c476e80850a46399a737c08b0a36399e1208e670fb706649cc4241819602f402e802305d60ff41fa81af04821f6c7428de91d7639e401b8331224d1f6e034805d01ca0c8c87983590fb61de442e8de103ca3772489c0cb017a01ac034805d00463a747328ea31bca0394974851b006e244c17583fd07ea1ef40d7824103d607947ac491380d63aa475180cd004a0b8c74d82ef0d12244a733c06900ba399c73b8ebb1d223b746fc80e5064605d40f2808b0a3600dc88e4e6780d2019c02e85231cce49ac7458e6f1d6a37c40ba81e5010a00dc8864e678c6a0cc429180cd00d20174012808b089e1abc34482e31cce379c7558e83006e036c0ba81e5221b01d43b7882c918b0754054424d849a01b403488c527863d2a462c8c5049a4e9406780cb00da44342eb8ed2a78b0b1c74b510d8a860934453910d033205bc25c806d007204149e18fc120ce1e3c72984fb0b711e3e0de878ea78723149d34e159c2a3d7c0dc8e209c2b06f40d98e14a78317e49ae53a5832a44329c8c7010df615f2886c8c50962271e4c585b4918b229c25c824d0a8201b403488c502de271c88685691e7a444e0ba8fb0a21b262c06580bd136f4e64121843f23e626da739d05310f63dd24e3c8c502de229c25c824d0a82032c05e806d00d239cc4e79399048610fc88681731e9a271c79e510d849a229c46280691ce6273c065816f017a090c21f93990972150403693a91daa271e4e386210e7d39ce0bb81751ce5273e03680691dfe05cc74449c79316032c05e9399048610fc4dbc73f12fb1a544e389cf136e24c62fc88e7a6ba1cc2462c8a711ce166c25c898b11961cc443f88510ad6120445f86150bf22312473c98b02460654465873110fe1f942df88ad028622c48b788b4914f0934033806d1b8a239c29e8543019e032c453816f032a06646898d59126225262b685d69263019c03680691a5e0794082806b1b0203340658817065e0c8c6d591131b39239e033806d0116021c6e085b71a81229e036824d00ce01ac6c080691a5e14f42a184b11316032c05e85b50ada177c6ac823d048610b46d581f1074e0cbc43d8d41038a070c67b8d13010a04148ac47918d3a029c28746e78eb6127a126c5410dce239c4c589cf096e01a4033824d0b3606540cc899d0ad612041f083dd059a0f544be893112921e44694837b0ece107c69047918dce15044c583d512920f844be8489139e1cc4444880910fe1f9425b806b00ce1e446a783a708451e460b78541114e01744db83e107ba0f544be89311292086c1bd815307260e44022826f0f21093647385410dce12cc25b853d0a8612c4126939e9bb310b4121424d9316229c4e78731110e1d946ec824d0b693766035806900ce3494696817d0902084434282cd058e18c469489451a4509364c589cf0e62221c3b2887f10a209346d7c5df02fd352e34282cd058e18c46cd8d6b128b09249be424d8ada229c02e8123020a15ac2408685136e187430a86310499239e4c585410dce273c398887f10a212cc25b80cb017a019c9d293b11b7a15a468d8481136e239c9cf8171275e090c21f861511a217e44e348e7819e032c2cd85d68dcf14f437384b700ce12cc6de85691a364e949d3856d2762032c05e859b128a1d1412188e6928b4e949d38067096e166c2598dbd0d2a4ec42b48d1b0ada1cfc9cc88e7a75e05c425b8067096636f42b48d1b27624e9406580bd11ce4ebc0cc939904864eac21f873e91cf0794082918d02b235243ca85b7104e4ef46e746e7896612dc29e85430962262c06780cb00d2019c02e88e70e8a1b5c3738d4b221a25142eb8dbb1a6a368c2da816f032a06642dc8d191abe04140f293911b5e376419391289b5f033406583a3083236ba9c8c067010a13ec67e49458a8614f425b88e70e8a1b5c3738d4b128a443606580bd00d601a4033805d1b0e34946c58d7b0b6e0c9c6c1808b089e13a4417878903ca11046a74945928a16dc8864945819a032c036806900ce37642c986350e4a1c8420c8daf128944362b6859b2219471604591bea21b032c05e80670486177c6b18d5b089e4c5c6dbd1c509d1352e2a1853d096e12cc47387450dae033c06580bd00d601a403385bb0bae15b46a58d7f1a5a36fc69f83310b36090c9e04d4b8ada032c05e806900ce01742b4859b048636dc6a58331272234846818d1f020e06cc04381e32219))) (q (q (ReplayFast.packedGroup 6 0x4d244178d0d25d21e223adc4b1019e02f49cb856100ce01ac68580691a0601b4689805d0b6a15b474d856b1a0e13cc28081e51a2a338c045851b01ba263437493491a1a3474974875b262d02c62ec898b0d0e093425880cf017a01b4035806701621e846e18561272e06542da856d103e240449786e51a8a1984461822112f124be035806d00ce36040348d2f019a008c00c8025073a051c1f383fd03960e8c1718d411b2248d49b8490180ce01b406785d9017a12c46e18561032a008c00c892f028e362c16386e50cf612fc6b683fd1042240444290ee9b1701b40338dc6925f033c2ec80bd09621584033806d073a1b946e3481f804600643a286e78e7e4a7c1fb8146816302c4343824d032a24bc40f86350dcd24be25880cf017a019c497856125b635c2497c4b11316019c49785b51bb6374c4c593971a8b033c066806b00ce008c00c80250dbe1b7439f839d028e0ff447d872505a20a5c9c186c2925f019c6a2806726920b1c6bb481f80d6019c6c482c71ac91b9e29181951316093434387a1016212c406780bd00ce0cc4373892f0ac23512373c5230d3e06544c5824d0d0e1e84258806d00d601a4033805d1a6e19840f285690b6a207c4518dbd0ada087c22386e6925f019c4978d45858e35c2497c331131601a4033805d0046006437486e5073a051c0ea88fb07460b1c33a82a71a4635a467588a30f82079441648498e62232a058c6871316093405887a18bc221243d0817f11021cc40ca88ca912b063c74d40b184d21a1c25880cf017a01ac03380b10ac2225449786df05a1340603580670ad235fa497c4b101624e5c06780bd0ac224bc375806b00ce01740118019032a1cfc1ce8147039607546c48ddb1a9233fc2918331010e475a497c06b04d2019c16848958962033c05e868701621584126898b26921ba40ca86e5073a01ac033805d004600640a383fd0396075433d8675112a2404024873110fe1f94497848f1a0233b46c58d7b1eb234f2680c06900ce017431a8d391b4e34040f2832301d2256e17987bc925f24bc8b7895a912b050c1fe890110471cc426087dd9046221a058c067049a37444c58569032a36e422380491ba61f7405882cd1b4102c603480671a6607940358d85049203a4058810e8fbb019c0428087112633ec6a2821703922252087c32300ba46143c3937d0e9e43fc31b8633021e04441508703029221f439588ca816301ac0338d85064601a4699805d0162123c28d82a31b961efc3a7810d0b6e3512343c24d096201ac03486870fba15a40ca8ead1d7612d476280e31dba3ffc79f824902ea464c449876b059a445481d8323111a123c1514edd8076262c06780cd017a01ac02e8023003200942b093490dd21b941ce814703aa23ec1fe81cb07460b8c76e90051ece38c47f885231eb30c9c771c087224d3b760348edd1e5a40747b6817523693b7612480e300d2017419188670542491c7a28f2721fe0844291931e9d8b00ec4c581950ad201ac034802300323b14727939726921ba43728e9b073a3eec7c68f9f1dfa051c2918331049203940ea88fb0396387c1d18f5d010a124a727c195019602f40358fb51ffe110411e843b1c9d3b160ca80cf019602f403585611f6a3ffc1668441047a393e0e7903b083a06c48c88e4e9d77262c0ca85b50ada033c06580bd00da01ac75d8ec50ac240247df82cd088208f40e79045083a06c48c88e509d8b06540368ec51f7e1a5474d4ec58076262c0ca85b50ada01b4034802300324e5c37486e51d360e7477f8fa1028e075447d81cb1c420e8c7af82f324b24dc275dc03b13160334036806b00d2008c00c802501c63aec76286e90dca0e740a381b103aa23ec1fe81cb07460b8c7668f1d1ed205d48cf4ecd80da01a402e8ecd1c0e3cbc87b8f289d9b038c0ba8867233e3dba762c0e300da01a47a481751196464c398876b0cf619d443e9121117e230c43485f70e1e043c08887029d77038c4c580cf017a01b403580690ac240247a4824902ea232c8c98893118e1cc43b582cd110a445482287630646223415186a70d913ab634384b10fba093475d84b5058e262c0ca80cf017a01b40358069004600647888fe51fa215849cb86e90dca3a6c7eb839d1d5a3e1275dc687096206542b487dd049a033c05e8ec51fc63aec2b093971d363e0a762c2c70fb93aee4c580cf017a01ac034802300323c3c7f18fcf0ac21ba43728fd5073a3ab64338147074623ea755c8270f7d3aa619791b691e716fc47949b38cea15823eec687049a1f74258806d21024e5c06780bd0ac201a47a681951d363a8c7e147dd8d0e093425880cf017a01a425a87dd136641c40ca8561272e3a6c7dc8ea382ea233274dc44127324a4a4d9c5690d0d207e461813b0b7e23aa3eec5691e851a1e12684b11316033c05e806b0fba207c25a8ee11d4e3b947658561272e13cc28086c51db637dc045851b089e00dc06d89c91d363b9c19886350d5e270c343873110fe1204428861513653a6e0348e7500d63a9c741c6df0dba3ae439f83231cee1f6c7474e7780ba4e2c0f2911c9b6f1f941ca49c9889e146c06780cb0c62175c2b68db7093d207e3ee866580da3b52330c6650e0a19823eec24d0962262c06780bd00da1f74768856126923b5c73b806d1da21ba475980e51d0619d44e189c91092) (ReplayFast.packedGroup 6 0x334033802505d60b8c3328ceb05da33ba373c7130d9b453486a466585de0bcc6b345cf933a25b41a8890684a70bc46c640b18162094c03386650b9e178c2f685eb1abe375c03386cd059a368a366c06900ce34d40f281950046006407488f70ad236ec36686e692f31b8440f48f78e6e0654033806b1b0e033402e8023003200942b48dbb0d9a1cfc1ce814707ce06c41fe81d5074633f4171804321ee3652366c06700d6361c191806d1b8a033402e802509ea1a742818dcd05c633f428d8d9500860bbc3de45cf8cca094c03385cf0d9a374425985691b751b3612980b10cca173c25885e70bca1b3425985ab1a02145447b8001000a25e42b4806900ce017401180191b7a34b46ab873f0e6e0794075839d12e2051c19488fb228e0e8c89b49798002145403480670ad236f46968d570e6e0794075897891ef01a403388f70ad236f46968d5703ca03ac39b89298a2a019c4948d8f011225e634c86951a9524a60668067004a0b8c34d8697060e352c0428cf491ef24a439f873711ee25c6066806700460064012839d028e15a41fe82e31b1d24a603385691b7923de49482cd11ed24a628a80ed0c3318641278329011201a403380230032051c2b4873f1a5a072c47d8d3f0746124a47bc0670ad2366a366c0b10bca094c33280cd00d6019c02e8023003200946c28dd3032a1cdc2b48db90d9a1cfc1ce814703620ff447d81d505c60e8c67d8d9300860b3487b8da08d9b173c332806704a602c46e985691b72111c2ca80691a66179c6ae81e50e6e06540358d85019a009434e82e3059a0b1c6c98da11ae2022412782ed01d20124087848d120d173e332806700da02c46e285cf1342019c332806d00d234bc1298195016237142f38d591b8e1cdc46680cd01960544366894d07a226041668d9d083e1d6e20b8daa8d9b019c332806d04a606540588dc50bce356446687110e5621fc43e87e521a24e44033806d00d234bc0a88253129e1b348b889388d9b050c1e488f7042a261a332c0b104a601b40348665097212d42ca85ab0b521b3483f8f490bce1bf67518fbe8d9b01b403485e30bda17ac7a58fc102ea232c45d87110e5621fc43e87e521a24e442dc84f50e7e0e741c988b08ccb02c42d5825301621d6c2f185e70bca24a433285950b5215a445d88cb0e221b3439f839d116243b445a46cd91961c4444980e300da01ac03486fd20ca3cfc7ff8491091a15cc838872b110a21f43b1825108a20cc419190730d9a1b4446346fd8e2212dc395887f10fa214486886fd0c2a1a6445f492980da15a4484cfb1096e3ed23adc75b121212dc2b4906f0bda3eda484c06d12111d6e036875b121315a4833475b81c6199403580690b2a16ac2d485691176224c46590751e824004248848d0e2215cc395887d04a211441918687859a40f2332c56900da01a433284b720ce3cf42f391128ccb19948378f3f0bce05d47da46658bc617b47a081751f6d18de74d8fb88c330e7439f4587819e02f44d940b1816226b21d4c3fd1211094e30c825300da019c68983a91da23b549d480691cda01ac75080b1019602f42c388bd02ea3a2416382cd047a4e641218e971d6606c420e843f23221cfc2828dee8b0f02c4129806d00ce344c1d48ed11daa1cdc30c89a9113e12e407393a900d63a8402e816f0b3612044cb858713451866129806d00ce344c1d48ed10972039c9d485ab00ce01b468980691cda3b4c2f38e8902ea3b5439b806b1d42232c449805d0b2a120445d88bf0b0f1c44395887f10fa214486886fd0afa18642b18565007609249699192875301b41298ed30bc602c412986650a7612c406780bd0ac219d44d2898b13521c3c395888510423a62129c0b10962033c05e806b00d2094c25b84b507523b847658ea71cea3b942f1889f0ac24e5c27985011db637dc28d89c9006e036c4d286351d063b9a1d4c253096a02c425883a9048212dc06580bd00d601a47388ea50b0e22f40ba8e8d048610b41e88ebf074e250a2c3ce6f07c20b347338eb68753094c25a84b700d20ea42f185e71d1a4e1c2d588cc87533b7c764826b89e616e2129c25304d616544c5426b8162019c68c82530b3615b42c3859500ce01ac68580691a06032c02e889f117a26a43ad8d17131a1454229868712f224043c38d1d0fc243fc1d4863709161cac443876502fe0b3468682c71a1209ac12489710542107c1d1919b1a1d09ae44f805d083a0f441ed8357128624a4135827102910ea644f83a9134925e606580bd00ce03ac0768d07225a3432343c06900ce340c06580bd03e207946878dd91a0d0ea6033845300d6342c0348d0300ba24041d48d1d06f218fa129c0671a3212c434389c700ce01ac68580691a06179c68385e31a2e4ea44c68515096603ac4d084910ae615ec129845308a224be042808b19c613ec68a445380ce01ac6858323059a3432129c0670e6e01ac685824904a60944684884f10fa188c30c872b137511460f2911e84a3094c12887028753451c8a2849f0026114c228915907521e82480c6350662451c8a2849f0026114c228915907520e943d0c72b0e0621f2343c5ab00ce4e9c68c40b18962033c05e806d00d601a4033805d0bb20934343898b0162345c6898d030ac21d6c0cc8d0703ca15ac27985011a2a338c045851b089e263427480dd0dd2)) (q (ReplayFast.packedGroup 6 0x1ac7fd88cb0e5621f41288695112601b483480e700d63fec25882cd206e4df434c86310d09231e0368ec3032a01a47518f3c90bb01b483290690e6e145c073819500d23cf425885b50ada217448485dd02ea22f242ec06d00d63fec0348f3d019602f4121823d085a070c73945a180da15141208ec3032a02c42e184b10b4215d403690688c6f181431345a18a8a090403680691e7a17b47d881750a763b0c0ca906909761cdc2c3c821119615be4428730848309042b78073096e12d405885210a8a01ac03485871e7e3ffc83881f30aee1cdc2ca889d058e0b3442e4587848215bc25a854500d217b42c38e6b02ea3a1a2c3c2410bd617b42ad85d90ade01cc038816f096a151405880230032161c2bb81751f72168439f839d1b1e16544be8147059a241c1fb8f9f06a225b22d0c4b50a8a09042f6856f02ea3ee439b806b1f1a02c42bb81f30a4213d47d9808b089e0b344898f9e8b0f1484035806900ba3c6c7a18efd03d2161c2818e05058e0b34787898d1e59161e034806b1e36017401180190e7e0e746c78147118a0b340e58e051e5a3bac0428323224d09062b7816f096e12d42a280b10b8612c403482410b0e05d479f85751e85161e06580bd0b0e393c7da8fe3031e090c21f839f2719161e06780bd0ac24e5c31b8575819e02f42b087370b0e16d22b7c0b10962151425a84b70ade01ac2ba81951d3e3b2c12085a1059a369c7584575816212c42a284b5096e15bc2bb81f30a42170c45d85750b2a224c035805d0482231c7ff90711b2a24be166903a918f22ec449806d00d601742c390031b2a40fc36f8661137641da2c3c06d00d21cdc2c989790dca1c941ce83e684833b1c1208eca8aeb151425a84b7019e02f425880b10ade15dc2c3856120e2170c45d8dcd0aea24ba2c3c595117515d603680690e42164a2b7c521019e02f403580691e7e39ac78d8f430e6e065444988cb0b0e158446387310bda221443e8efd0ec6038c0f4899d0c62165445d85750ade09449be86ce933b16549c24587832a01a40358f1b0ab61b647a286350b0e230a42ecfe32076092442e492f8e6e12c434282c725912176489848b26f920b619186351146447a2a2c5690a892056034806703d207cc690462380d6019c6c280eb1a9d151605885c30a8a188c1358ee08c4702c43118545102a20b42bb84630e6e21742608821110a23463988595133d217639b80b10c46151440a882d0aee07cc290806b059a2174468850109f63a9475b8ed90116113c48948d180d601746f98de51bd213cc2f68df11bc2022c0ba8d9490bb148441681f3059a15dc035805d010a036c42e84f30bda0b1c4978e9d1d0a3a54468817523264e749bf492f81b600dc042806b00ba24bc0ba8d9500ea3a4c3b682f3227d24be035805d1d02263473f48d180ba3a1475a8e9502ea21d48e7919290bb217475b482d80d239c428085ed1cea377473081e9105a0b34734482d80d2019c68180db006e39d40358e6500ba26341638e62902b151403386230962118c0588069102a15dc6818e71048239d240ac5450162188c29084b108c601ac034882d102a1cdc1208e711d4a07cc4688df309f63b6422782cd1d6e022c489c32301ca01746ca914702de01c48a2810f053b127c008829d22b123462588463048221744894435887a10d242ec0db006e01ac752805d131a39ba40ac82d0a42033c05e806b00d201747708ea71cea13fc27985010ac207cc76d8df7011600dc06d8815262e3b9c36f8eb90646365473b816f1d363a3a40ac0db011601ac75380cd00ba009440a91450ef2451c42e832905d60b8c757482d80ce14840348d171a0624bc279850103e634546718d1b019e02f42b0806700d6342c02e93490dd234746869317228a20b22a2c4810a89114e033845300d2340c0f9805d0f1220fc2e645458c4612dc0338d1b08a61cdc05880691a0615dc0f9806b1a16148425888d1133a1b142a286850c620b1c93f8d09093e0924007911e933b019c68d84530e6e01a468181f300ba25f434a899d1a0e03ac2a588312622209468a808509f6338a4cec20b03323a6c2ca88bb133e05fc3d288890e6125f64d38595133923463118067096e346c39b84630162032c05e85d90bba15044be8d070332090c21f88d08c47118c05880cb017a01b46dd85691da23b5439b86230bb217742a08e89033226da311c06d00ce344c76a8e830e6e01a473681f30a2e039c0358ea10962017473391470f121dbc3dc87c1106e188c2a586c50d0a18c416382a304923a5a311c6110c463a5c01d8249232609f444682a102de0e3c74483a3074e0f9c2168ebc9d5b223474b4e9984920a82741c06b00da3a8419182cd1d65399e0368085011637bc27d8ece9baf0b5c8484dcd80da01a438285929b7702c42e1826a9b4f148402e81f30aee22746cac0e50646209440b876b000601d26c9c69d06ed363e011801907f20ff40a34d4b8c6a4dea6a2c24f223d34fe19491489a330394036806b1fa238cc01d89c985e64b424e3c1f1236d22663de88af029e241a0e8c32303ca01741d3841f0542226487d418f831e008c00c839d03a2051a4ddc635118526ce0d78d4093471a5c39f498d86460924179898c918b02f400c88c4931b1ef404d848f0ef61f041514987882236aa4c0c06b00ce0c8c1908d7891ef) (q (ReplayFast.packedGroup 6 0x54c033829d19fd231e2ca80b10b86082c2a2815304a61ce42f9824103d203340338025058e0b3434e850305c6114c14e857719e233bc67582ed120d229619188a484a702c42a281530482094c39f85eb12b615dc463495b80d2019c6968927896634ca463c5951341186603393a91a2d0a762d480dd010a15140a98241016207a4229852100ce0a746888dbd032a0b1c1668d6b1b360924020937d0916043a14ec0dd010a02c42a28153048207a422985770a42019c02e84470086186416082c71b4a346c19181950f12043c40e829c8c33010c25980dd04a614840f480cd00ce017401286191ba635d42f5873f0d3a0b8c6cb832905e21ef230cc4b301ba02140f4825308a615dc290820b0b8612c40668067004a0b3430c8da11ad217ac124873f0b421a7431882e3223e22961948d8c8c33111c25980dd010a14840f4820b0b8612c406780cd00ce01741918789103a127c31886350b420c742ba82f31ae235dc36c86c08b431ce42f986e525dd114e034806700ba34b4672804301ba34dc16382cd1a4626346944253819a01a4033805d004a094c6968d031a6e06541ce89b70e6e0b1c6c781b103aa23ec69182cd05c633941d180491a5243dc69342538aee0334033802504a6114c1638d1b19fe06541608d8f0b2a3694171890705de365a229c067061e23141638d1a84a715dc2e1820b0e7617cc29081e90bb2168412982cd09ee114c1ce81d5136d114e0338d0d1a2a03a404584528b431cf40338d1b1aea18bc0ca839d1b1e16542ba892704e62662129c7370b420b340668067004a34346b48cf1032a363c2ba82e304a5168639d873d00ce03a419188f70292344467a8d6b032a25c402086188293032c033805d0046111c2ba83fd07f226dc0d78d0919c634141248049010a124c0a493128aeb1654483424182a61514058806d00d601a40338d811a4a342c6bf852103e615dc0ca84b31b0a36242f685eb1a9e09046c782c70b2a2314166890711ee35ea120c06700d6033402e80250e7e0b1c166869d0a0635946bd82e319da0124074898112b5054e05885c3096201b403580690482168425c81531d423c74804900d032a15d42f685eb1f1e05d4452873f058e0b342818d191fe522960ca806b00da363c16388c5059a22bc7e88e3305e63fca0a9c5a1007a09040588153114a231c2f685eb12f207a44ce49b7804600642d58146933b038c2f585d900da01a40118019133a3b547a6873f032a0e740a381b110b9267607185eb019a032c0368069133a39b4741873f02ea26dc21a84271d6622a475e49b7859a3acc43391b70746104475e499d8e6e03340118019004a065439f839d1b1e051c46282cd0362072c47d82e307463b324bcc0cd00da01740118019004a3a247e181950e6e1cfc1ce8d8f028e231416681b111f638847d082e3074643dc7cb48c7914a054c12085450162170c25880cf017a01b42b088c712f23b5444a8fc292f301b44bc8e8912fb06542ba4979833215d42b548c7914a12c40a985a1007a090405881e901c601b4034805d118e39b476a81751d064d2476b852500ea1dac98888251d9e021473c48c7819e02f42b085c300da01a40118019032a15d47a68175118e1cd439f839d028e244e0e585ba918f065445e806d00d216d440f88b70b26086c39288ad02860f9a452c1530b4212e412085450162170c25880cd019601b40348ed11e9242040ca81f30e6e0b1c1669045114a16d46e685930c5a1c843928685103e3a6c20c8fbf20b222a61d38866914b0c8c072806900da3d2406680cb031e3efc2f9817510ce1d1c8db83a3083241620c7c18f23f921760ba86fda2ba01d2181d2a11d35054e2d084b9048202c425886fd02a6093c124885d019a01b4012902b1fce0c0c171485d819a01b401282c70d3a0b8c7e946fd80da01a47368ed11daa13d44508e831d9e3a24045851d058e3ab2370c76b00e9054e2d0803d0972090405884b100da01a402e8023003206543708f4d210207cc9cb88a10bb23f0c0718175112601d43b687710eba1ed411281b1028e16541c7839f079622ec7f388b302a609f4232874e8dc31cdc0ca85a1007a12e412080b1096203340368069004a0b1c16688a50dfa1b8427a869d0d32140c171868510ba18c44548f2f1f42407c82181f301c60ca428e911e915301b403480e506460a8c3df911521fe1de43b5807511523c448a98e0691534dbc0ba851d1f791bf603680690dfa3d22452c5a109720904258806d11423f9482285a1097201a4120806d096222847a4803d0162170c07283230d2a4bbc318866f05461efc87f877910ba4dbc28e907909fa454c72848a18bda4e5a42ec8a911421cc443f8863251222922d0c2410a8a02c425880bd00da01ac0348ec31e7a3fec0ca81f30b424194073851720d21cdc42e88c71f62063c2f7873f122625f41668695206e0c8c4bc82a105460e9c31890530d0a10b434d92f50b9d25f6036806b12fa3fea489c0b10a8a09040368ec30b42217483288c71f6217bc0c7873f20d2145c07380691e7a07cc0358ffb122605441669037064625e4150897d84920b1c7f0497980da01ac7fd832300ba1f0487f9147263e02148138e4d060e448a489c545048201b40348f3d016215c42bc8ec30b42217483288c71f6217bc0c7873f20d21cdc28b81f3032a) (ReplayFast.packedGroup 6 0x3ac033806d00d234bc0f2810502e205643cb87b300d63604065802301120ca440b853d053a0892186c06700da356406780bd0ac21b141868571007e011c67b85011b6915c63bc806700da01a4697810500d6360402e81d119ee14046da84f7097e37046c885458892113225fc0bd003202a4175806b00da019c6c082ff1b3a0c8c074835883a306f40e8430d8ef2019c03680691a5e3564082806b1b02048c066805d004a06c495b830319ee140427b8db51b82011c224830d089b0224127874e860700fc0e8c0dd0131063e036806700d234bc08284b1033207442209399087e063c9cd8dc2831f1104033806d00d234bc2168dab03e201ac6c0843b1b3a0c8c1d3818f01da0c0c8ac887b010a35040e28cf6860706649cc853d0a7e269c34a830283a3019c03680691a5e04140c782370bda179c6e18dc50b2a22740e88d9d059a371a0e8c06700da01a469781f30a2e01ac6c080cd01960c8c076915907460e9c4c3418f833201ac03680671b0201a469780cb017a008c8ee823b047a371421d842d0bda36746d58dc301da145c43d89b282a7032c01181c7035d0526033806d031e370c0a480b100d234bc0a9816f02a205c40a78d590bde179c6e2851703a21cfc34e851700d601b40338d81019a02f422684bf06460cbc1988d9d25fa494c6e444bf897e01ac03680671b02033402e8025228e1f048e3830c897f03340368067004a0224186444d819a02f4036806701da367434a843b06ed0746035806d00ce360406680cb017a017401284370476074c1fe8cf705c6021407091a91b21054e033806d031e370c0a480691a5e151425f85e71b8a07cc2bc85710a2e16a4465889302a6019c0368dc3016201a4697810500d6360402e8463008e074439582cd10fa3674128832301da451c8948753074a113438144bf8a8a05242d4806700da356446587110162054c0df84be8a8b16ac0a444bf8162011c033806d031e370c07580691a5e07940a485d9020a483a0cac06700da01a469781e5020a01ac6c080cd0196017425f82250f661e5c436925f0746065225fc0cb00da019c01181b1053b06cc4d94253837a1ec20c7cd8b00ce01b40a485ed031e3562120c0dd0f1d063e058806700da01a469781710a761cdc25f8821110a1cc446583d500ce01b42f18dc50e6e17ac0348d2f03ca01ac6c0894d074e36ac1668d9d01d224cc463873f19ee00fc14e4149816212c406780bd0292063c29d85611b161cdc25f8821110a1b9439883d500d601b40338d8100d234bc06680cb129a0e9c0cac90b1b55063e033806d1b8602c40a481991ab2063c2ee806b00da019c6c080691a5e033406583d507c210644a183a71b55063e03680670ada033c06585d71b89054e39587dd097905262b6806700da01a469784b1019602f42da898b0292370c0a993931ab1054e0b885dd117905262b685b51316170c09185b909e615aa058c4b100da019c05885c30a8a054c0a4818f032a344c4be8d8a832b12c403382411b7a12c41208521019e02f49cb856100d601a4033805d004600642238d1b1a6e06542bb889503e635846c482530dbe1b746d283230e7e0e74462814719fe072c0428043224e3522129c06d00d6019c3308ddb00ba0cc431a89a51186228c24f9145043e451a120c5c312fa15aa0c7c54502a607440a480b100da019c0c7824104a6370c2ee89ac84a715140a9861903a2065439b84b10162170c0368069029216d42c9872104a6063c120856d102a01ac033852112b621d425985dd1afe36fc31a89a490eb01ac033805d1b0a375431a89a51186270c451821f1201094e06780cd0d85090603680671aae35742598d5883a301b40338dc71b7a12cc6e9418f8162170c034815300ce151430c81950196052405e8243085a49c411e81cf036210ec20e806b058e063c290824104a6074468084b31b09094e67d84b319e909066cd84b31b410746042805d0646037c47b90f4831f01b403580671b02367467b91911ad905260a9854501620334065806d00d2019c02e8025048207440a48db51ab234bc68981990bda063c0f98dc304a6145c67b8dc7008603841668d9d06461ef417582ef061b0b8c6c841498962032c0348067029234446968d57032a07cc2f6818f1b72094c2d48dbd19ea0384494414980ce0c342f68d61029216861668d528293019c034830d0bda34842bb8d07032a358439b88150bd6148425883230b421cfc16388c511ee4c340a445a18646019c0348d21102a14842e1805d0e7a140c2d084f5261a18c46ad927f10e90c3622384b30a42033c06680cb00ce017430c895b1aba374c0ca81f30aee063c1298cfb059a3684186881d093e18c431a8dd50da21b02186c0850646037c3c44253861a448c18390ae83a309040a9854501620334036806700ba00941298db51a2606546e3873703a233dc0218971073a363c4db82cd036223ec6ce82e3074643dc6c8497180da019c6da81d119ee010c06e81e90416170c4b885eb053a1cfa4b8c5f30eb71ce428741d1832a019c03680691a5e082c2e180cd0196231446385f31b861d1c28b80eb058e0b346b68d9d049207443ad48c78bd647da462cd8f11890a76066806d00ce0174012869d09ea0b8c6e08d910a3a0ca43de82ef05e236741608d6c84a702c412985c304161ce42f98503118e))))) (q (q (q (ReplayFast.packedGroup 6 0x6c415087bf0ef2025c70385050af1025e179809684f70524058818f0b8e12c4036886d0f6221d439b8199007201a444a80e700ea1dac890860104f63cbc082925f25fa40c422088a10bce0e8c82381f302ad1806258806d0f6221d416385c7007201ac0348f1d1fe60414034806d00d63c7407381991126017403a876b224218047fa832503e220942898d1909f6401a300c06900da01ac78e842d114211041d185e702ae07cc805427b81ce232c449820b007201b4034832323d61dac3b68773224244543ae87e1058e22741d187130e5622144448855101222844518249054609ec79a81052632180431c8423258909ee88a832304920a8c449806d00d201741d388b10c7218042fb931904f609f408382f302523bb470381c5115922c6962851908162092451c06d00d23c447ed810524bd228606680cb085a104244ec06d00d222cc92382a107a20f2c7888011116e22c492f9094912b02c40a4818f096201b443687b110ea1cdc0cc88cb08c6171c0359009208a12ec19180e510422214163872b1fca1c4c92348758332171c43a81731126225421684410bce05cc036806b00ba4034840904921060c8c07391eb03e6490a44ac87500da01ac80690812092416c19180e7138d21d603680691e9921b6058885d824615aa41dc35108491ec606780bd033222842f68e9b0ac1171e2e3843b0f611f7683484b921011ec606680bd0d2a364a2e3c2cd0b8e10ec06680cb017a00940cc8441047617bc39f83fd05c60b0403680691e9a3f9c8158e5502e60bc445745c7887615e406680bd24a115e606580bd0332110411d85ef061b074c39f418f80da063c1868fa100da0b347e1430d816201b40c781490196008c2bc81b1061a02c40a4818f00da15e40d880691dfe041409189cf00d63e3c8f5876b2242497c7d487730fc20c8c07280bd003202a41758357083a3f0c035806d1f1e273c2e382c71f09171e06680cb240e491a2bcc06d00d23bfc0828123139e01ac8f88f8e831f02c40a4803900da01ac0348177031e171c2bc87b1016607940f38f1d1e923cbc17f91eb1e9a1dac3b68737222a440c097801102120a843b389a90b56232a3d8c149016205dc01c806d00d601a43d890091e92411408291ee8f630524058817701c600e417f86fc8af31ec417f81490b8e02c407180390af21f7217fc5d905fd1f760368069059a3d323d8c5c7031e0524058806900da3d24082817701c646b23cec10502ee47b22e3c18f0162032c0368023036206cc2e381af1ef1171e01181b1019602c40a484b9035e171a30cc0e30072017488e45c7836605dc071806d00d601a402e8e151ed23bb47ba8f7b03ca13ec7bb82cd0116144c7b7857da3d60c8c878457983ca21722b8c711107615f225fc2ff11c90c3e071885c832b032c01181cd035d063e06680cb00da01a40c781e503ce3cd49df818f03ca01a403681e91e96178c034806d0962033c05e85610dca3d320c7c149016212c406780bd032a15840c7830f097e01b437286e302ee00e472a90490a8b074429ed17d23d512fe06780bd096215849cb84f700da1cfc37286e30dba4214198817701c601b402e907d209249ec90d430f819e02f4258856100da01ac372900c831f12c406780bd032a15840a480b102ee01b4035818f061e1ba425f8ff3058e346225fc6e90d8a05dc0718039019a032c036806900ba01d43b5876d0ee644843bc87e103a2381c71f886d11160c8c1ad83a323623912187c18f029202c40bb80e3007201b472a8223a5c207420c7c0cf017a12c40ca8561029202c40bb80e3007201b406680690032009428084f7031e01d43b5876d0ee21dcc88187b50fc2088c25f830f01520fec17182970cf614f479e8105025d14f601c806d00d601a402e900d1e9a41f481581050a8912fe071806d019a017401284bf06d61b7c37482e30a7a15c4842927b20f915c61988329205912fe36280e3007201b4035806700ba0b4436c84bf0ae2401c807832724f515c607180cd017a0064012832306b20bac05481cd05c615c225fc06d2086022c25f4571883a05dc071806d083e0c8c1ac857122963d922b8c323019a032c03682ed248e481c810453d80da01ac0348f1d200e3fbc7e8900f01160cb428f888c897f01b403580691fe63cbc81b8fd7020a4b2c98c4195829202c40bb80e3007206548d787b2832b17640a480b102ee038c065806d004608940d88195061b06bc70a429d8bd61cfa0cac50109ee231c0c7c0bd0362006405481b302ee038c01c80cb00da01ac034805d00460c1418781af1eee3d947b58f751ed23bb42249193020a11343b6414980da019c05880cd017a01a469781050292063c6ac817103ca05643cb87b3053a0c346e1819501ba03a467b8d9d118e140c21a830b0ab60dda0cac5d900ce01b40348d2f03ca05c41128195037a231c67b430d8bb2019c03680691a5e0794082817102b21e5c3d9879d107e02f400c80eb044a06540d881bd19ee02a434e873f0bca371428b85c6853b019c03680691a5e02c40a4818f1ab20794082817102b21e5c3d9879b0fc21e54258830d1b8603ac17f8225036206f414e8cf685ff1774126429d81d6019c03680691a5e0794082817102b21e6c3f090b900d6360405e805d003202a414e8d91097e0bfc2a0853f1b3a227c1918784853b) (ReplayFast.packedGroup 6 0x4c341d281f327651e7619183311aa61b7c6b143a580ba063c01f8095010a0414033802322520e941d387791aaa02640d8930911a5063e01f8085020a079406e818f03a11e5603385010f390c0e43684f3025a06640b780b1020a01cc035806700ba13ec3ca87b90f7a21d46c28d5d03ca06f406e8303031f1dec3bc8797074a056405b8489031d21d6058803f025a06640b780e1059a4ebc0f282ff04a51ef609680670f391ee603380850f3b0b3467f479590da13ec279812d0332019c3ca808519f633a417f85ab113d1e5643684fb09e604b40cc80730162019c3ca8d5d1aa633a428a93af01da1e740f981eb1abe16dc69d479d807e019c0358d4f064601743de82f30f251e5643684fb09e604b40cc816f01620414039806b00ce01740f2879519f633b4678851501d60bfc19186e90b8e15dc1128cfd0b6e234a3cac1e5025a05bc058810500e601ac033805d007e06f406e830304a61de417f83a51b0a0c8c6d04793858e35323c6c06b00ce01743a7878d0f26093c1258d648f2701ac0338d790492359a3c6c0cd004a1bae18282e28dd3079407488168d5f0e9441384e88d0f021c0428089019a032c0338023004a1a1c6738cef05c60ff40d74687810e022c033819509ee350a1d2c795074a461230cc44d2309171e3d987af0f2e20941d2c48d02b10c2e03382cd1ac104b60cc816f00e602c425884b50f2604b418585011f720e941668f9e874b01ac2808f8d020a033c05e805d01ca47ac191876b224205247db85e30ac24d2427b86e51f763ecc0ca927b03d63d72185c12d016200e40cc816f00d60c2c7ca8e1b058e036c7be82cd13923e2a185c12d00e602c401c8105061606640b7805d059a38a406d85c705823e22185c12d0f26066403980b106160e9406d80e51c390e9625884f3033205bc08280cf017a1a1c8f5876b2242052404d86191c4e1b142f18560813747ac3b6877900720e9404d46878072041402e8e1d1f4e171c1638f7e8c3300e408291eb06461dac3b987e106b20e947148e23058e022c22793191c310e96175810523d61dac890925f0eda1de401c805d004600942e3809905de06c40dc83a5058e3eb41808f9a874b3e049848f56861704b403984b5016200e40cc816f020a01747dc8e1f01b6171c1638f82825b038c3c98073096a02c401c816f0962033c06680bd00ba009430c87b90d0e4e5c2b086c50f1a140427b812d0dd21b7c375906d20ee1cfc28d844f0c6a0cc4357830b0d120b8c814412d8962033c05e84f70a0215840f280b1020a01cc02e903f20724d24372808b0a36113c820819506623db48949185104a06cc1d383a50e9e0924096478d81c600e48d184b1019e02f42b0805d0f720414065814910d215b4244848d031e175c72e86e91c811a1e0f280e3007205bc08285d90bc61a1c129878d029239741668e408d0f038c28091a302921a1c83a46198f2601cc25a80b102de12c42d586188f1b038c8d1461983ca038c01c806b0f1a21d427986191c72404c3bbc1d10a36113c3bb878f901613a230cc0cf017a13cc2b081e501c600e4082806b26921ba445186190f3a38b230cc06b1142038c01c878f0c31228e291851b20292286042808b1c691e3e03583270f1e38ea43ac0cf017a1584035805d200638c49a486e9010a07448028ff10eee148c19388248f1b033c05e856103ca038c01c810500d6017428084f720063ff49a482cd0dca022c28d90051fe206541938f67230a06cc3c6479380e602c401c819902de16ac30080e30f2621d403a84b7096a01ac7ff81050ed6448440588690912123427d84e9202121d607184b5096e00e402e87b910ea228403a892f114201743dc84b7007204143b5912110d2122427d82cd209a3f6404593189143038c25b84b50072041402e90711fda01d4124876b0eda448427d886921121224045874e90eb01743dc84b7058e0b0482847b983ca038c08291eb06461dac3b79121222a21a4248848d24f91e4e25b87b90f260b1c72d47b9820a1e4c07184b7019e032c71591930ed644840a48869129239623c9c0e300721e4a3cec1bd23491e4e03a81bd0f39171e04285c68c0312d425b8039020a01b4035805d12123e447e486011c4a021406d82c71f0e171e12485c72326122496946018c020b1c7c3460180d63e4401c805d049213ec1668fc71f46022c22792d323d5171e124808501b6464c3b59121222a4c640ac848b01660a8a183c5e1029216fc3c9429b8246019c46981d7115909ee2ca85ab1175063e01f8085020a07940e880dd0ef61ddc3cb8753104a0a6c0ab414983e615dc0ac4073896221b40588149031e171c01c806d00d206643d888750e6e0b1c13d817300e63d247978f110c023cd43dc8e07112a0c1c0e281071dd91ee6034806d00d605cc78e8199007202f402e808505e622740d8812b23ba4c2c7a587b90a2e4c3a44ec2f304920c8c8958097083a1dec3dc87c126160a841c783a307cd0c1e034806d00d63c7419184b10f623d240cc805d112a07141838eed0f5a021c0f687850a2613ec7a34895819602f400c823b047a02a428291e6860f01a4036806b1e3a0c8c066805d004a06c40e28eed010e07b40cf8f2909f60b8c7a382eb060e144c87a841d0af11806034806d00d63c741638f1104920c8c0cc80cb017a10b4450823b0746)) (q (ReplayFast.packedGroup 6 0x9ec9c284890af61cac43f885100ea19bc3b588bf0e9617f430a42418ada4b7204dc18f0e6e04b40588073021e094412084630136161c260409b816201cc087818f04a2090403580390c021404166824d04f6178c2bb8f931f4a389c072809a849b02c4039812d021e063c12882410e6e0932128c18f0e6e043c258812d00e602c43d882c704a200e40b9829b049b09348628848853705cc4498039020a01ac2f3827b091215dc80b8feb26321dac8f582cd209d0946258818f0f621cdc0878463025a01cc03384c11042221412885e71ba215dc46842518f620b1c0338d7100d6361406580bd044a4e64220823d0e7e0b3420e81b11b4246442828cfa849b041418388bc848301ac033805d02e6353c6ae8501059a33a46a9803f261a0c0a0c7c10f096202c4120818f02e6019c6e987b11ac109060588171031f04b4466410f8162043c0b8812d05fe224c07581e500e612dc03580670482063c67f8d8909f6373c1288da5049a01141608d7484a305c41918542849b01cc2278067096e01ac6c480b102e2079407582ff025a224c0828da5058235d498c87af0749090601f8252831f02c40878171025a1cdc46582ff117a224c07581e500e6145425b810500ba09ec24884890aee15ec2b9872b10fa222440482c7031e01141268251263209043d7832f084208a2128c06b00ce171a126c1e502e203340358067004a25146768d870a0a16842f2873f0dd626020c7c06b00ce359416682511ad20c8c228410f80e6145425b84b1025a02c40918067031e0a6c22693af19d20b346a984fb254e356c045844f0f2601cc25b806700d6353c19180ed275e1cdc28a812d01620414258804504924c64126810f10621b140f988a70a9511362209399044a10b421d806b00ce1cfc34a850509f21a646768cff19e233cc67c87370d0a03b419181f1074e022c31890b68537063c03984b7096204b40588067053617bc2f3844d19fe225428282370af1113628a806b00ce1cdc163844d0d2a141427c8621059a1a146768cfd19d633c467c863103e6092407683230116447a226c7370a2a032c05e806b00ce1cfc1668437047615e41fe83fb038e33b46758cf107ce23dc6738045049203b419183a3112e124a14dc4b700ce4ebc14d80450f250a6e03384b719d213ec6ad844f0a0a12c49d787370a2a14ec08290c90116019c0358d4f059a354c19180ed0bb2093436287430a961cfc41982c70f190936033806b1a9e01743428631058e1e546a6418f80e6145425b853b025a02c408280cd00ce009404a803f01c2063c1268595089a4ebc285869d05c60b346a982c7053511362f380e1012a021428a84b70a760334035806700ba0094285869d05c6173c6c48dcf1b2e4e8c2278329089a07cc8c245cf810a01ac033805d058e0b3414d8d7b1b46367c6c688a503e6113c30c429b80ce01744c08665113109360708515096e12c406580bd00d6019c02e8019004a0a6c220823d2732089421d81b10e7e1a549d585cf0d3a02648f4877b228a093439b86850b6a18c42b683d1093e3f2c227814d1b06367c4c68d6e849b038425b806b00ce017412645cf81c212dc035806700ba1884312824d9b1236941268d748537019c25b93af012a14ec2858695059a173c6a9418f816201cc09680e1007e12dc0358067031e13e414d93991a9e4ebc16682c71aa6353419185cf05e6454c36291328537038425b873f044a4ebc16682c700ce354c0358d4f012a01746a6831d0535173e25b93af00ce01ac6a780e100ba4e7c181c24d0f25089621f8440831f02c4039812d01c200fc25b810500ce16a411293af0bce4e8c2bb84f9031d08960588073025a16a4070803f096e041406580bd00d6019c02e8225058e17bc2f384f9260a063c21b82cd0aee08ec6d18d871ae60ff414dc2f3049a22ba112c0b100e604b425b806700d6353c2ca80e1007e025429d805d09f208942f982cd1aa60b1c6a6824d0b6e0a6a126c2490646454c4c6877b029a44da112c0670e761d1c2f28743059a357c163831d1aa615dc2e7418f819602f403385ef0bce4c1421b823b0362071c873809907ce1dec1d1879726e205740f98d46825b01cc058812d10da0c0c0c785150a7606640358067049a188c6a78d831b120bfc04582250b8f0b346bd422580ce01ac0cc8d4f03ca05bc08280230b8e056440b8797064a1ecc6be8225036206cc9848d3c8b8f019c03580cf019615b42bb8d870b56175a2d0c1e5020a0334065806b00ce01742e3912904520e8c20e841f083235f2126c5ab0499150e07581e5020a01742e383a5837e0892126c59b00e602c4096886d0606063c28a819902de041403383a51ab64ebc04586af049a150c0f98577102e0c8c2d046af833204b40398067019e032c4cb857727650e9603980b1025a21b4181818f06170bfc4d6424181d6079428a85c7225208a41d38420831f06640b780670b56166c0c78241074a372c6ae830b01d21aba3cac24924ad0c2e082806706161abe6d082cd1ba50c2e0f2844f0a36022c02e830a874b05bc0cc85ab0b36063c120810500ce01742808cf919d2022c28d844f0f2a079467880e906170c8c357424180d6019c6c2850119d9063e082806b00ce00fc0c782411a9d063e04a84b1019e032c05e806700ba063c6ae8d5b0ac2146c3ce830b1aa6) (ReplayFast.packedGroup 6 0x65625b87dc831f32243508c8a825b092419782a0821f080c94d410b8e161164084c60d0065037622a9220819f1d1437940b3889213a2058c64726e9026e12e90ca812f1ae406a86ba80e70924150827d0eba1efa02ac0550151017602884dd0101011e38785f726ba1cb2012c63526f100660348067013601cc25880cb017a01ac0598019004a011c6928d2103321ec41128441047a043c20e843b03624ec469482c71a461cfc8c8850519c9011e2588069019e02f402e84b7008e01a40878f010a0a089439f4047896201a406780bd008e01762b087b10dca3c12023c4b700d2032c05e806b1e3e3c047a88e0b03320b1c220823d059a3c4c20e81b123223cc2012c019016601a404d80730162048c258806b0416009401c84b702ee011c0ef805d1e3e3d4470582cd03a214f4798405d80d2033c05e806d00d64e5c2b0873f0dca1b747078f231eaa19840de863511d5011e25884b500d2033c05e80470ac214043728f42808f05dc25b806900d6043c78f8f5109f60b347a78f310a36113c8f5878f0ed50096033809b00d202cc00c8025061634ca012c06700d212c406780bd0ac21b9469b40198166026c03980b1096201ac03480670fb6006423184b5008e256c6928d211a6e0b349a48d291a7203a41918523004a065427b8d1f1a62041c0d981e300110096033806900d634941668d290646348407480250e7a0174672850d037a449c0968d1f102a16dc69a401981661f6c0348067013601cc05880971a4234b400c8d330a0213cc6728d31007e1dda00cc067013601a40358d2500e602c428a93b105fe03ac1638d23008a09241668d290646037467281950032347c1fe81b311c9037617f80b1037a0bcc1d484be812f1f6c0348123007212dc06e8f51058e3c4c780938701c6464c3b5876d0ef2063c88a806900d63c7c12483230546122c04b8e0b032a3bbc04381072631025e0de809681bb00e403484b1019e02f403585610f621b1406e850102123bd47828dfb059a0b1c06d8ef91de60bcc191913322a5042625880690a0200e407181770212088c70741098a020b341639349021205dc071803900d601a403a876b0eda44543bc81d11bfe352c708410982ee00e403580691bfa3c242a28f0c81bb01a43d880cd00d63bf478d8f4302ee0b349a48f2d1e8a0c8c8f586350ed644548a4937b1e4e0b8478740b3813601cc058810901ba12d405980390bc617ac2f685d900d21cfc46384ff1dfa3d0470280e302ee07a412940b3896a00e42f185ed019a032c0358069021602cc05581d302ee079c0f48f531e6e3c84163842708223c541d1924683a702ac0598069019a032c03580231dfa3bd47828f030a021cdc16682c703de07d46fd8ef91de63ba477d8427082206bc1d181b1248e05bc44e410b896a00e42f185ed00d201ac02e810b1dfa3bd47828f030a020b342908dfb1df2021406d8323230a20943bc875d0ed601d41638ef304920bcc04b812b04f1042e25a85e300d601a402e80e302ee042c0e98f411e363d0c7028521059a06547968eeb064647ac04390f083a701a4035805d0a0213cc7078dff1c1a38241668521011615f4701410b82ee038c01c85d9037a1bf206ec1090bc617b40348067013601cc0588d211a6a2054085829d03a61a1c06e8ce483a7148403480670a02065469684f71a3e111c6988107036613a488781a081bb01a4033809b021201cc2f685e31a6a20542908d21016200fc06e81bd1a6e04b6033806900d6349402e82cd1a520c8c8c28779012e0b1c691410b8bda178c03480671a6a2054690806b1a4a13fc2818452821301a4033809b00e602c4035805d021e04246998d250a2a4ec439b85ab059a34a4076812d09f21654698808b0a0a1a741638ce51a4600fc1798249122e22bc0858906825b01a404d8067021234cc03993b10e6e02c42d582cd1a5203b40358d250646145406580bd00460b1c6918249025a1cfc01281d323ce0ff41fc823b035e0f9c6908d1f0b2a0e8c0d981e3216e124447141d381360424039810f00d2019c69993b10e6e02c42d582cd1a5201ac69282c71a460924096873f004a011407683230a2a017400c8ce505e6245c457810b0ae9006601280bd00d2019c02e8019032a02a468f84fb03a6041c6988d21089e078c3a84025819a01a403380250112021469386eb19c904b6076851500ce01a40358d250bde1d0c2f28d35102a04b431888ab26f904b6033806900d6349406780cd0d8220b469c410b86461244244871126fa0a8c39587bf10fa221c3a790d10eca042c0be81e90afd042625880730136043c03480b1024600e425b8f510e6e04b4780938701c616ac04d807300d212dc7a888cb0212063e1668f308213224c04d806900e612dc0358f1f1ea202c401c805d064647ac3b582c7222a3c4c124924705461c4c24586330e561d2c43f810b021221e2096c73700d201ac78f82c70bde3c4c12482cd1e620394191812d0d2a188434285050c62382c151877d22a504b6072806900d63c7c0cc80cb017a1cfc21b823b0af206c444e8e0a821f01a44ad84b5096e3cfa04dc86d025a02c4231810f031e1cdc04d81711196208c0c78737025a02c404d817103ca0414258803901c6093412085b4849b026c07180b10072063c39b812d02e2232c4498463020a01cc258805d0b2a))) (q (q (ReplayFast.packedGroup 6 0x42d26dcc1ab0b7536d619a82e4813307fc0b34043808602626d3c25705cd368e0ff811b02c9115e22b80329b4304140ac4d9f86de0c726cac33f05d12e9e5d38af493bf277c2de4d93868e1b0a6c8c5350951069e0d381d903f204826bbcd7716a9363e2bb93ba9b17310c2018c069b1313c42834d879b4240ec25a90449b0706a42dd45438076150a6bec7231aca1c2a6bdc403187935e622a8d6e974f2dc416b8ba69aef337c16b8c429ae7420c9d1908a9adf0e141c380329ab70fec23a8d5a9acb0e241c580329abf1b0c3784d5d80c636526adc1431ab34d4c1d083850065355e053850a9aa7100c51342ff80ca0bfa6a7c1a90b79046608c870a9a9b030c06982429a9707f42eb4bb386fa0dec5d9409d813a076a6a4c70f1951351e2b0850e91a309cc4684d439726166c5044d4189ea1cfa69ec7210cbd34b679f8d2d096e3cf269dcbc7145e05446284d398e263012482c019120934d616984e70d2134ce06080bf083134c622a84aa9a5317e434546ff8eae1bfc68c47d788c6011a343c6a10d0d0bee3eb82fa9a4f09cc5d545518aba154406b4d238e22328268fc7210e16042630581089a3b1a5423b9172973718345cd4d198ade185a426c3512126177c21247e7909a1f9c30dc3950722048c37f861b0ad5345e238856a9a2b0a0414680329a271c8c158860b0942198a688c6950a1d15be423856e9a1b0bb467d4d079a0e1cc2685c0ed0d8e0c9c8794d098d2a14323d0c7130f41341e84e93309a0b028c0ef4ced84e633b2681c19d03b1340602b921299ff048c0bc4cfd86a228aa30dc4630c351516024854499f717e434647d78fae215a67cc273269d33de1a89093100e108267ad0e125720e4a3cfc7e50f3d15662a7855899e720fc00b4ced86f64aa2674c0c30bad201e3b18806882b139c20a4ce789ce118c2834ce586a21b2a5cdc2ab0cc52dde12587530f9a0b725acc6050c5521be349886e95cb1a4c3174a2b84421092501c67b05230a4431749df8a62175a4e7c08d012602ec06493289173006445c49c98e261c3c5fe42838c120a0c31649c78bfe1a8434649c38e261c445ac4917922e15aa4ddc6630cba0abc35f49b78176031412193229367150484940f183b20774078824293530d4421049a7866a0b8a4d2c7110e262f524cec461006521d63498874933308cc22149978e460ac4302866f0cbd25f6380897c931b1a4c955498b86f645924c3c6630cbe14dc253466d8d3219b24c0c12321d525f6872856a92f3137c2b046378d32120431b49718ebe13924b5c0471691256e3898c0092b30d44139921e8fdb1fb41ca494980a602a24a1c5bf152d24ce2df8ae4925f2b9c494c5bf1979248e2df8a86922f04ec2da490b8e461834385490980a6241e07980a88bb7176c211490198ba16fc55d48fb8c120a0c31446698d261814334862691ef17fc45548eb8e421c2a472c72305620f1a469c2ab0c1a099a468d3410729231e5cd85bf1509231653c85bf16ed22fe0748944917b016402b856a91771d8439648b7a5ee4d62449c34911251e861bd87a0916303c405448af85a64a02455c49111561cba3ffc7ff10f922ae44288550c71229e2fb870f213d22961bd87170e051e0e34f87830de5228e99f83949143460c37b489f8cf61bda44ed18b0ded2266068823a912f09cc424c849212d033e1ba80ce912b156c2f9489384161092447c55b0dd9222e10d82151405220e139888186f60e4243bc37b10ed117e22f860e90ef09a41c848758cf6189a437c6050cd218a2436c36b0ded219629986c290930dec8b548458a4e1582419d16f07260dec5da482d8436085452048238e42199a332c3f50cc9205609a80328fdb43a439847dd86d61bc22e7c5cf15651f6e10d89ea8f7b120c94747b9822e051a3d9c40325e11ec600c89928f3b00644b5479588ee15ac2d781468f270cfc3c7c201082d1e360ce928a8ab3156406b4783869210923bec84510dd1bae2ad87430dd51dee13282570c511dde387928726a119b623c866c8ebb03f42b04757a2d61cc23a6c5330d7d1bf643288810e6118de33586368deb218c43886c88bfb0d9c2fe46eb86d61bca35dd2b908491ae6076877e8d5f03441214261a51609848b44687892218e2332c36706391956337862888f711ec28746338fda0e4a312c1f701ad188e33d86288c4300644914619851618ba300d111063917f6145831c8b9f085c51545c7803223822d0c22113bd161e26f84c90cc115fe06080bf05d200b40d7436986d20c722bec3410d7d15ee3898b648af3039c8ff4575840e49722b9c1ed0ead152e07393808a8b11249bb454381ce49ca207c1f321750cae195840e8a7b14dc32a44e981ca223a0cac53b03290106020915289bb00ec98540e18a464c5204cc0e1013112fe19c9306892707f498d448b8d2a476a244c0e91115114e28d888283a30cb443b40b38a2602ca01fc03f03a111461a292e4889b0fe49a64441860e2562208c2cb059e1bc21d4c18721790e9631a822486171a0c2724307810e022494543038a6a161493b42ff8f060004007926c85c32094007849685371c24331427d82ea3aa213dc6cf25e61cc213cc0e504490976883807684a710b497a425185da44c2126c53304830d0435e4225a4ea1d32111c24f0de9074e38a871119b106f639287230955) (ReplayFast.packedGroup 6 0x7b42db8dde885307842148416906b145441a81e1088e37b427c85b71bbe07b40f181eb1bd637846ee834308520f0c20c477f801e0c9c36380ed0a2a01943bf48358932451441a8eb29ef737a419380ed096e0e946f282b71bd212dc28a80ed1bc600ec03c8775106e3aca7bcc18b241906160f08f791bc245fc0c2811b02d6377c0f68deb085a34cc1294f7983c6377c0c58da29eef00946f74f758c6a111c291849e8c8b4a64749463f8c8a18fa7b7c69706d63d0a7b6cc6d186e100c5fe4f6b97ea31a42018c328b17162c3854f6996423d9e58484031629354e50c8d5314693c3684b8bf49c0717dc31e4dfd81c6456a178cdfd05e20bb47014dfd9bfa0bbc7864549864a3ac2077c0e701de15227b2c17502b53d7e29288249ebb07ac3d681a09eb303e471f4c2198422f842018c549eaf12dc2598dbc99e3006c01482971ace33c2450c6991141385634c8e149ea7425c86990909ea30234048932a9cf702340478ee89c2b12047194d8d84d219522fec69b0bf9359e00d80291acd33c61fe8cf09ad30fec0a1933a9acf0dac14b465d8e0e1c2432e4cf1811a024499644d78d26135a677ce151cf533ae6778d6719d60bb46784d6785de0bc46b4429b8e0e0a6a677ccef1ace0bcc6c64e09806200bc1c6485785620dac34b867505a20f54025831d06261cec37b86ef01f2382400f808087e70fcc9a94633a6b222dc42b86fb0c653d3e0178edb8b7a3b6c2dc4f4b88e213c493345d189de17442dc42858c120a1406f4f478516037a7a1c3f9050e0c52094c37f02520e4a7a0c4e71a51159e07a804e89171a0c1b5848a802f159c00b4f3f86460a8a79ec5150a8d3cde0b2802d05693cd639183c69e630df4797c2d707e13cb62c290b49e53048c9a14f278b7a043c2dc4f2184e61bfa78dc66f0c0a1fc634c87f0913b14e444e4ee59dca464a78ac6db049901063df877900813c4e34c862e9e23045c2dd4f0f8ab6141a71ac091068238d2784c4f108c10e9629183a481b7036c03c4f0383ce03ac3c44f0186820ba277ec52909593bbe848840322d91c0638085809cf737bc74481b51cf539d673a86ce9ddb00b40a34eeb8232051a774c3f703b50b8e13182e29dcb46541ab44c389860372770c11524793b7e27385b89dbb0e041f64af395e645bc5884edb840606ba76cc20702d51f2e12582ed0f953b5e028924a959b2b344f482211569026608d80989da705ac0b480bf003a0202767c52f08b612ba766c00f1d97005488f4ec99d92317c51a821715793b267648ad3042a292a764c221043627ba32ac6050ca93b1e0308063075d36863cb87530ac636820c1c1831d8b04540b44ec381ca4e3c03c45498a26152202cc059052d198e30584a50cc5135e1ba874510de19ec37b86ef0c5e14b43619373068a0b441f0805109ae0202138c27122d139a62fc884710b239a430b4ebb87ea0dbc3a284428deb1bd43454eb980b2115a13cc32304f13ade0fb81ae9d6b07140fb81af004649e2759c0ed23753ac602f91a69d5f19349224ead81f2019c10491d08867146c2278496885310cc214873e9d4f07cc90a4ea59f4a3e842bb8ef89d2b3a544014ea381ca01e2750c71121d9101620284209d3f16fc4d6496d8b2e25b274ec4031d253a6e1c093609d2f16bc4ca4e85853e18ea726c72907cd275e29182491c9924e649c89d71342426400c887f1d0a265274ac7f51d270df41f64e858fca3a140918e8788ee15aa742d16f12cd235e2df88d69d0713d42724e81896a41c24ebc01913ae16b44ca4e7f88c600642408047131d39e63a292309cef1b2c73ad2f30e5905ce0b981711ac139ce1be87029ce31f941be897d0e0539be0918e6d89b215aa735c6770cc50eae1c08403075539a667d826905a60c52733c6970e8a0dbc3774e6580da01ac0348e638e46386438483c69cc3098c17447c584921f1409645fd87ea17f2195c1ed06550d9633a83649cbb029c9334d138cee344a72dc74721f9037e34c929c8083037c0204e0b8d36382a72cc08b2671395603091289ca3078c86e440d83ce1032727c635262e450c1534e4d8c6a44d40124e41897200f403b454b8f861dc403a80050545004e0ba854b096e42e44348013000649b235dc08727750db635d916e86bf0db41af80d69c7f013404046278c4e23ec2374e3b87f2426a71cc3f90e7d38d607e91629c5b0ff484d4e2b84d21872311c6930c45383e1be8a03825643aa44ec33b26051bb644e86ec914318149a2486581a2034c35f46298d2619ec50183fb051e18a4384928c8cd3120434987430ab62284376866910ca141a501ca030d2619ec47d8e2b0902387c317862704d21c24382856b026a38cc01980690196033420b8e2d1c1d38ce04680930a1938c6956924d0a0d38b615b83c686cb0d9435b86f09c571a4c3a290a29c471c8c15889869c3f181c8924a038d26121450146578cae1c2a70ec3f7046e077a70dc209082d386639186629c1f18843d88019109224fa6adc4851ab5383699d813b136d382e30482850c511dee3bd82e89c131adc17446af81821aba6c5c5390d8535266c58c7683a7074c6a442f585ae0bd2702d3630d1937fe2488cae9bab12042874dd185da108222bc09308ad37366b2935a9b9714ac2eb4dc196e62e945d48af70bfe0b5c3484dbb88062d9269ec6611a7a)) (q (ReplayFast.packedGroup 6 0x377c96a807b0ee206dc7ae41fb829237cc073829f202237940f0819703ee07ec6718ddf1bd6021c19791c081cf039c81c429f8c62089c6f7829f19c613441138def0292034c25492ad25c50a7e31882271bde0784069829f12f212a495684551be237b404584d4853f40446f2832f053e37ac8219045201525e61138def1063133c6fb44d5807a3ac2113c1491be613546ee81f91bc203ac28a81ff1bbe021c0f090111bca018c1028deb065e209441882071bea1774113919d19c5089e8088de500c605246f984d51bba07e46f080eb0a2a07fc6ef808703c208146f5832f228e1f048a280bf1ebe06241138081074601447698ded0ada12cc91744d5829237cc28a90111bca018c0f084d51bc203ac4bc85771bea08241018deb1bbe4b5419783a7010e451c72a87c102de05d467182271ebf138c6fb4227a022379405f804f044d25e60a48df309aa378428a80eb0027004c81c44d5829237cc28a90111bca065c0fb81fd03f6338c6ef8df51bd6039c2bb887a858718c43604149829237da058c521016237ba113c12d1bc505260a482cf19c505268088de500c607846fb82271bd607ec10282010412410c6f08ddd1bbe4b546fa80e3010e13540a48def01620b0c85c88690ada0b3406e8de91bda0c8c01e911c858737dc1138deb041237d482182051bba080496a81fb1bc2038c26a81491bde02c46ef80872022379403181e10ee2464c6f182c30f0902c6292851d1bf202c46f842c3a022379419190468293089c6f582011bbe021c0fd8de101c608246fa82051bba4b548218df7202237940f085210aee05246ae90b91bd21dc48c982c289ab12c426a84cb1bda37bc01e825d0291089e6fb82271fe902c622d80b0844f089c8108ddd03f2378407181ff1bbe021c1038df51bee078406980bf083e40b411485d912f240446f2832f00c6078436286d9091237e47af87d8a05b089c8108ddd03f2378407181ff1bbe021c1038df520223794197806303c21ebc3da88250a96148431890411bdd089e8108ddd03f2378407181ff1bbe021c1038df5202237941978df700c6078406980bf0d6637e426f86d90ac217648168def0a421e143da82cd1bd2107c11350219bee034c05f90210d6605d46fc84df23be3782810d0111bca0e9c1978df7209a40846f080e31152491c82442c38586378a826c79b21fe40446f283a71bee0784754812d01ca41266f19047858637a236fc6df0ac14116883807aa08707ec1028de102ea377213ed0111bca0784103820903fa37746f5827d1bc1410628e8df1207f1324956503d81ca40e60cb8ce2a04307e40fb8ddd222e377a805c1fb040a08046f0900b1bb940561da8dea844f06dc11346b3a04e37dc02f90391bc207e40fb81fd03f637746ef8df51bd640446f29021059a4054359503b857e379281cc1751bba07fc818c2070b7540b62c692770ad51ace199808703c2034c3c4887b108615b42bb86b31bde18c48b050278a46149428c851f1bde37d46f98df109923cb2810c0d3017e1b141668de90d8e37cc80fc4df239940760ba9017857a338a80ac0e51bd1404e07282baa0230afc6fb500d864e0aea805d1411bbd401e0448de6a00b463c801c03b1f6940060b7815703ca06646f04ffd81f6437a15dcdf7057637a2269c4d31bed3fd61668de89fe711742544ff18b0a124a7f3c3e90349128e6fc86c70a3203b4318831f01aa15b42518fe71bba01840f882a91bca0cf46f3931f10721aca154c1f100c20e9c7f7914722b21f0400882a89fdf002c00693949fd71b1c076831f06860cfc6f28de71efe378c69f90c106b13f9e252913c9fb70224127937c8d731b1c35c4fd99bf2148c2928def1faf16146fa4fd5823a1c2a7e9c42b24213f460b781751f9f05946ee4fcb86420bb48d88ee49f2315b42bb8f909f8f0d0c016811f1f8e1c2c9ad872105693f1e01683430ca20ed415a4fc18c9237da7dfc5911be93ef62648df29f6f14646f94fb5856e378a7d9c2c51bc53dd698b8f751f0637c27d8c01105453e9631886c10db637da07bc06701ee035a7d1c4b70bc637ca7d0c1b1035d3e7e28a85130a3237bc6f88df91d663b3a79ec52d0bc6175a79bc1872311153622c92ce8a930eec6ee4197859e37da02ec3230a2a019407680c30a7214cc6fa8df10116065c6f081e90bba20944188df71e7a12cc6f6819b00b90f0e3bf80651bd203b401d80790ed6204c88a83c31bca0c8c1248f85054237e41d185390a6637d46f89311086607cc0f7856d1bba4b0c6ef43c38efe37a4076803b00f21dd441b876b102614442a686311ef637e429c85331bea37c404584330ada15dc6ee81871e6e02641e18ddf1bd607b42a445c585da379a2a6c51101da46ac6f885331bf21b1c2e2854c9f2703d49758ce30efe00ec7c74f9182da3772756c5211d5a37d20cbc1970ad53e3e0738078906b0b2c6f4477f896e12cc67181971bd90d6617683588b8b12dc2918861235612743bf8df10b8a20d46fa4f8da16a37ba6a2c0891a893e2e6f392bd1bbd3e1e0f081e903ca37d46ee852b0bc616242eb46e1854e42dc88a80010dc13dfe7bf8f8581da0cc425b83a49d5b146c28a8df11be6024c7564f8389e637b2123c32300c6447c8798247049e0bac1808de69eff0b146714f7d800200348824eb38c8e37da214c4291bd6) (q (ReplayFast.packedGroup 6 0x57c3df411d816604746f48335066e379c6f282af0f7e0cc43188d3e86630abc3df80b3023a37a419b8de5066a379c1278f77016604746f483371bca018c071811b1bbe021c26a82af1a1246140738df301aa00bc25484cb1bed0abe08d8ddf016604746f483391bd60cd46f383e901c6040c0afc7a9034904760af8def023a379405980d5005e0abc2c684ae82bf04746f2819719c6017c08d8ddf01660d0c6f5833d1bce0fa481e80c10206013c29185730362057c20e841f247637820afd03d0f963ed208ed03d01c602cc06a811b1bbe021c017811d1bea14940af8ce3093237bc198863109a612a2198d03d0661126681e8635066325147d9415f81c6018c08d8ddf010e13548a391450f0e43fc027815f1bde18d401290b7002a00141d1849f223a15b40b7816a82bf038c031811b1bbe021c26a91470ede02cc06a804f02be0cc4258858d24590cc68e08eb10c6200f46fb92451bd9057e017816f02be01ec25884a6823b00bc08e85190a4637cc6f7859104ba37da08ed03d2072038c08d8ddf010e135405980d5005e013c08e8def0c6a42dc1d18f78823b164425784a70c6212c48e040e381660354060811b1bbe047426a802f0046009c05581ef03c607b46fa8de11bd621040cb84bf068637e46718de91bca0cc46f783a51f0a12d46f98ded09e616f2059c11b1bbe047401780e30f6e37bc05981ef1bea0cc62c884af0c9637da059c0270046013c07180d70662378497584991bf23ff46f486c70a3203640598deb0cb6379408d8ddf010e131c1234331893237e42ac811b1bbe078c19884c78f6e37bc2638df10c62163476743318cb6379408d8ddf010e13540138023009e038c06b80d901660cc46f547b7893237e40138023009e038c06b80d9016637ac32d8de50236377c04384d50c6a148c3db8de103c60cc23dbc0d9032e4bac360c77f074a338a263c4e7023616f224cc0e3016637ac08e8d930c7e37da198d1b3216d038e32d8de501c60cc46f3851100c6046c6ef808709aa12646f785350a5e14dc6fa8df11bf207bc3448789105e131a24cc6c11be6196c6f280e30662379c28880630236377c04384d5093237e429c85331bea37c40f791be8933093c288811b1bbe135400e80250c6a1f1c6a2881d03de12646fa844f0a6237c2360c0e30662379c28880c3016637ac32d8de50236377c26a80270a5247d42958def1bf237d431a81ef1a89038e0598deb009e039c6f9819719c603940718de91bc210c489c44998a22030c24c88610962338c0c48080898f144427540b38236377c0f680b30f5a040c01682e91fce379a059c0b30432046c6ef81ed0cb637940318087023a13540178785098e37d436085150a2637bc6f885910c9e3b3a360c02f023a02cc08d8ddf03da021c26a865b1bca018c10c8785004e008c027851101ae131c6fa87df0f8600b46f992eb23a637846f4841f06b61b1436086311a7e0ea2263c5170a4237bc3278fbd26e908660118027009e036407380d70a5a37ca059c11b1bbe07b40818023004e00b40278df90166036407380d71be614a42938def1be20864415845307530ba46f3421981ce37cc2958df5015a1eb43db81a10b9606c42ec821907523782059cdf90236377c0f6865b1bca018c04384d512f234248a39145016615b42c68def0c6a3b2c24f40b38236377c04384d503da196c6f280631a121e24417802f106a18d46f78df71d9e12ac12e8df1098e37cc0598dec9a13047408d85250a46147c6fa8def1be2430c76749798c6237e441ac11b1bbe07b432d8de509aa00b41748de71a8a156608e811b005e008c013804f0a4a14642918df51be637bc2ac90c32441196e1dd865a8d670af44858ce28cb7047401682b50d6637bc329c6530cb61c2a359c11d005a0ad43288df90236377c26a8835057a338c80986b303de37d42958df312170ae47bd46b38ca20af46718df90a46019404386b3121520d680b80270046013c06b80d9023a00b415a86511bf2148c032811b1bbe021c26a86b3106a242e801911c906b009c011804f01ae07bc0f18df51bc24bac9818f7a8d67013c0b7816b0e421c2c3218df689ab0c7c3598df9005a135441a8fc1056921ae0278ea702ae05746fa856d0bae179c80e8de0906b135415c8de9064a4052359d00d09a9195e25b90388ca3194432b44d59bca0ca46f3831f066300b4174429f863e013c880427d83ea06141db8dea84bb132c91042278712242a102c5190a46147c6f98def1be2024c43541ff8a320ccc8a341fb8676458a0a4d22908b61154284922908aa116c2f18d09214d02be87f8222809f40e402784b1029237cc07382271bde40446f280d3097237b46fb924524ee0c0c31886470ada16346fa8df91bba02c4359833105521aec6f582011bbd013e0a48df301ce013c28b8df5015e09f467140af829237cc02785131be2145c6fa82271bde1344796404f83f6338c0cd81fb19c6089c6f784d1029237cc073829f015e40446f281e1017e013c6f18945106902be0a48df301ce089c6f790111bca034c0458087015e37c46ef845b03fe08046ee8deb055215b426884a683f707ec6f081491be6039c8088de5040a021c000800b1bbe07fc1008ddd1bd605d412e925e840b07ec6f081491be6039c14f90111bca07848e0832f1bd6081410090431bba) (ReplayFast.packedGroup 6 0x35c2958df281ef03dc0a4d0111bc903de07b8de9003a37bc0a48df90c6a055c0598ddd009e057c0cf83a30931055e00e8def0166377408183350672379c6f583a702ae3a9a0afc01d1bde05246fc8635016637740f9857709aa01da0a4c0f71bd202cc6ee81f3003a37bc2bb84d50206013c19d821902b245640a483a3074e378497f8dea82b300b404483a8829303dc6f4833b043202cc6ee81f3003a37bc2bb84d50206205c0ba82cb19c503de07b9038823b18d403b40f7a07a02cc6ee81f3003a37bc2bb84d5005a01dc31a8df901ee02247808de681ef02cc6ee84d503e600746f785770206013c40b915902ea0e8c1d381fb1bc101de93f8ecd093d009603b8deb004e00946f4811d0046013c81e815901ae40446f280b3003a37bc6ee80f70a2a3ab49758ce3242e378207bc0771bd6047402791b3010e40446f280b31bba07ac0128de9207a052431884d5216d01de0128de9202237940598ddd074e01da012c0251bf240446f280b31bba07ac043801d1bde13540818023004e013c19d821902b2035c07b80fb01fe338c6f08df302ea14546c78e551bea0e8c1d38fd31bd505660128df9016637740f58087003a37bc03084d50a2214cc29c852d0f1237c46fa8df3103a113c2bb8657092d05260598ddd202237940a483a71bd60e8c08e8158829337a408e90111bca00746f780b31bba008c013804f00ee37ac0a485110a2a3ab406b92eb19c6219c6f041499bd201dc6f5903d004a37e40598ddd03d6021c00e8def09aa040c011802722b215dc6fa9373108101de08e903d20223794016814900ee0ea20a4c01d1bde02cc6ee8023004e013c288851501ae37cc07c92eb19c622a46f0411d804a37e48088de5016637740f584d502060d1c1a08deb1bce0fa408e81a4804b40446f280b31bba07ac00e8def09aa18d4291802502be37a481e840f074e05246f5415f804a00746f790111bca02cc6ee81eb02060cd419c8de71bd60fa41d3815f03a1009600e8def2022379431a80b31bba013c2068025207a067c6f48499874e48dc6f54025803a37bc29190111bca18d40598ddd03d6021c03084d50f0e1e2487f881d081e131c6f48499004a338c00a8005093e054488e44c7816637748088de5003a37bc29181eb09aa021c030878721fe18d4160937b1bc5103e00e8def0a4602cc6ee81eb09aa021c8088de50c6a42da206c01d1bde148c8088de50c6a02cc6ee81eb010e13541d190b7033f00746f780b31bba040c0118027009e036407380d71be614ac2938df5081e37c203bc01d1bde02cc6ee808703d6040c26a91590aee37d472a816f00c21e1c3fe91850f52067c1f491f90362103420e91971bc1007600e80771bca01fe3268df680ef065c671801d0c6201dc1d180b31bba00bc1d3807f1bd602ac0f981e503d605346fa8de11bbe14d421692bd1bce34fc88a876b00f612c490c44519efa470203fc4d500fe007431880b31bba01dc1d38deb029201dc1d18159809e106a0a4c339067e37a46f3903d1a8901fe0ac8ce300ee02cc6ee807f1bd60e9c15e8de480ff05646718511005e008c013804f00fe035c1a38fd91bf242a47db407f80fe03e40a48df30a2e37d20acc077074602cc6ee802d009e05640ba90271bc237e42288de5074e07ee0fd8dea82b3131c05680b50a22007431880b31bba1354081802f00f612c4253856d02b242e42a58de50cb2409c6fc44c7816a02cc6ee81030ed644840ac856d098e3e7c6f944c7805e144408180b5016637743b5912102b215b426484a6887f37ac96c8de684a702cc6ee8023004e013c91980ff1bd646f41d38de4803b00bc00e8831095107ee216919a803b01dc1d180b31bba1354081802f003a00b406a80c30a2214d42978529056a37d46f88df31bca07cc04580e7074e37ac0fd881702de20c4255808104a6338c0ba8de083f714a46f980e70166377403085110a6a37d40f984d50a5e37c404588250ed601dc017856d02a212ac26284d11bda390467140778166377426a8103005e01dc28885350a5e14a46fa8df11be607cc04580e722b215b40fd8831095507ee03b85351bea02cc6ee851103e614a46f980e709aa14bc6f8808b00c21e1c87f86311bee19341538de480ef40e403b8de9098e37cc0178831094e15b425480b31bba040c02785851bea07cc0ae90b903f605bc0ba8de125d617b489d8561086e10fc91841fba07a18c40598ddd09aa152c6f286530cb2047c6fc8ddf0a4a1aea03bc4c71be600bc41884a70046009c027807701fe07ec7ec44c7805e20c42538fd701ce00bc41884a90c62129c2b680b31bba135408181f30a2e45640438fef1bbe379408f8652897f3abc6fb42af855e01e2257cea3055f001415040778166377403084d5020600bc03b833706720cd46f28deb1bce07c404482af228e039c6f984c9094e12a42b6863126ce055e3cc822280ef02cc6ee84d5020600bc0118027009e035c07b80d901f6338c6f0817503ca055c72a90b9010e00043b88ddf00ee047c25888911bed0cc615c8de4855f1e5c3e0815d240a088a08ec7ab0f82093c071c3a7054102ce059811d1bf20d146f280e30682379c19d8de91bee0d1c6f591c70746046c6ef83e9207a0b1c6f1831305da3d9c3e540e3816604746fc811b1bbe0d1c6f583411bce0fa4071810302bf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x493a0c2c1f11bba0e8c0c2415f8112017c01d82ed049601e43b587730f921f8496382dd02b20d5c20386a310490576193913b083a0d6c35084ec82b30c841ac415784fa07cc6ee40ab815637a208fd1e30ac1040e25b8f8e81df12e407784491f1e1a843b5880b09d9039e7e88de081631eec3b9409382de059202ecdef1bca024c6f1805d1bf23e1481c40938646019407385110026013c7bf8df90a6614e46f88df50116113c32b80930f0e20948a390ff0ed645146fb84971f220e8c15782b48127004c02781e903e637846ee81970126338c219881b103a43fc3ba807b055e05bc058405d86460d242998df10a7237d432b808b01ce144406a804f00ba338c01d83c31d6203f60f48de081f320c496040f782ea1522059c5751be902c61d18164815f0c8c81e805f0c623df441285191bee191c6fc40259bee02ac6f480af057e379416380f919c6378c06080b11bc21b64296802501ee02cc6f740f78c8e1af2059c2c304920c8c81e8013009e0a8c88a876b232605bc0ba8fd11bba0edc0b38deb0ada079c03b4025802600946fa802324923772057cdf7207637dc0558de9059e0b1c6718de300760c8c0588de1207a1b64296801309be15842ec85e31bea00940f480af1bba22a4446830f1bd6021c0d893091bbd02be36c852d00c6004c027818b02ca02bc1d98de70c7e0902058c0fd0db214b480f40af8112004c027918902ca37d41d1802503d2457a055c2cd1bed024e009804f0ada00b60c38166804b14846f784cb0161008e6f08ce302ea02b405a80b7004a01ac0118de51bd200b46f58fd307464422016c0ad016a01ac015cea91bc90096015804f004a0cec8e9402b802600a400d802b012637c46fb851b1bde191c265825a80470074027806b00463792012cde119c637a40128de5005a37ac05785e30746378420f8ce3003a02d4288804f0bae02ac2b687251bbe3d9412f879b0ffa47e41d440af9bd6107c6718175015a02dc15b8df71bc61924772908f0b8902ae288804f0156175a016cde119c600940168de4815716dc6f8851b0b0a37ba016c04f003a446a012c01d009e008e43388a90746106c6f5401d868a0d1c6f288a91bd5004e00e8def004a377c00985210a3606946fa4013804a377c0598ddd09aa040c0118027009e03dc6fa802d015602bc6fc81590a72035c0098df325d6476407c8de11bd2338c0ba86e8802702ac07b8df502ae00b400e8def0166377408f80131bc1047e05580af1bf2056407b8df502ae00b408f8de5003a37bc0598ddd00c213540118027032e22743bf8ce31bd246e40ae881b103a43fc3ba84af029a01ea0aec01d1bde047c6f2877f004e008c0578df901ee37d444e8de9032e338c13c8df70c6202cc6ee84d500c200b4055815702b246e40f88deb23f61b4421984291be102be05580f71bea008c0128ddf015e37a48ec8df3003a37bc08f8de50c6a055c01680b31bba135403b81e51bc2065c36040af803a37bc08f8de50c6a03dc6fa80ab02ae00b40598ddd09aa008c013807703ca37840cb926f19c63e146f940ab805a047c6f2801d1bde02cc6ee84d50156057c6fc8635055237ac19c833f1bd2379c7f58d3f1be61f1c40e8f7481570354016811f1bca03dc6fa801d1bde02cc6ee81030156039c81e8df31bd2094c19d833502ba37e46f3879b0c6a02ba0afc02d023e37940598ddd09aa040c1a383411bd6379c0f883a7234100b608f8de501ee37d400e8def005a039c81e81571be637a406a825306760cd46fc8de70c6a088c755815e805b00746f780b31bba15b408f8de501ee37d40128ddf0206008c013802d03ca07c40aa8de11bd6065c2f3821919c616dc6fc8df10c6a113c0cf926f1be63e144308de910324c0c21890b9200235320cfc0d5092500b60fd80b31bba067c0a883a3066e37ac00e8def00c213548a3876f0472047c6f280251bbe02cc6ee806109aa00b46a2911f1bce092418092bd1bc60bf4175841d21ea37a211cc49100f640e20cfc3371bd615b407b8df50046009c027819f047237e40ac85391e7a086442082c91f4a065c0804337803a37bc0598ddd023e379403084d5074e067c0ac91470ede1f0416484911bee04b415782b51bc50b2626a811f216e379215ac2c919c508e608f8de5003a37bc26a863503f642da0cfc0f71bea00946ef81d1023e37940598ddd00c213548a387c1033e37e41a091c71bcd067e00e8def09aa18d4153411f81ee37d408f833d1bce0d146fc808909aa0cdc6f4903d0166377403083431bd607c43c4882f02bf00946ef801d1bde16dc2298df0823f03dc6fa80251bbe047c0598ddd09aa040c0118027005a013c0ab819f02be37e432881590a720ad406b83a322b207940f88de11bd63f1c2eb8239082d057e0af82bd19c600744858dee833f057c00e8def033e1acc6fc419f816637740cf814f02a203dc6fa8157003a37bc03084d50206056429c8785217221aa0cfd017003a37bc0598ddd0ada057c07b8df502ae1354081802d03f6067c0f281f11bc237ac10c8df924123dea10cc539092507ee07b8df5004a377c0e8c08b034b16dc6f8419f80c239543c4918f0746207400382b50c6221820afc0f71bea055c0128ddf003a37bc0598ddd00c2135401180271be649bc6f081e50b6e47146f841578046009c02780d901ce) (ReplayFast.packedGroup 6 0x1746f7806d20223794055819719c6013c00e8ddd03e207ac0f981e51bd6377c6fa8de125b2023c4208de71bf21b1c077816f029a13a42f3831681df01746f780ab20223794049801d1bba07c46f5804f03d6377c047806d03e637d44208df91bee00946f986c725b2379c191903d02ba1dcc3f08359058e378a00ec153004a37cc00e805d1bde01b405590111bca0c8c0cb8ce30026013c0b68167074605bc0ae876b222a471c15082a71bce001431880911d9e482c06b8df11bda0d040778df882bb054c0128df300ba37bc0cb8ce3015640f4057807b1bda12c422a84a682a7024c02e8def02a637740f98fd682a7017408ec58d1bdd024e0128df3003a01746f7806d015640446f28323032e338c81e8013009e054c6f380931bda00f425c80af1d623df43b5808b001a18c488a8df1255a3b3c150852f07464b646f583a71bba16940b2409382a6379c04880251be6007402e8def00da02ac8088de50646065c671903d00be013c22a8093228e022c6f8852f25b2035c6f58341023a18c42518f7d096242d208ec05d1bde022c6f8852f248a37da049c1531bce02440128df300ba37bc03680ab009e047404984a925b2035c2538deb0682128a049c11d004a37cc00e805d1bde02ac8088de5207a14dc2978df91be21b1c045815d095618c404982471bd505760cb8ce300be02ac81e90111bca0c8c02e8def0a5e37c429a8df526221f640128df30a6e37e4363835b083a054c6f3804f0ada057494b8dea82bb02ac8088de5064640f40cb8ce300be007402e8def0a5e37c40458789107e14d46fa93110fb200946f985371bf21b1c1ad841d091217346f085d9033235320a9c0251be6007402e8def015640446f28323032e338c81e805f0112351498f91470c6220e43b780af1bda115408e92ad26ea37c46fc86890d8e1ac208ec19719c600946f9876f015e37b402e84c51bdd02be01e84b91f1d0096012805d1bde14a4036819719c602ac8088de5207a013c0ae815325b2379c0c38631215a37b401e80af10521dbc3e08075029a471a057c11d00ba37bc29481870c6212a422280af1be237e4027806d02ba054c96c8de70d12007427641a583ca37820c3c0af1be237e402e8def0a52013c036815d02a64b646f386892022379400e8d3f0f7e209c275415d815e37c4045805d1bde14a400e806d015640446f28323207a013c0ae8d45012610fa0aec0ab20223794191903d015e37c4045819719c6017c00e8789105e37e493d87d900ba37bc294811d009e18c485684a91dfa37b4222803d0b1a44746ee816f02ea05746f04093803a02ac8088de50646065c671903d00be004c027911f216e00141d183a7223a024c6ee41539bd614a402781f103ea079c6ee8df51bc216442f485d6823b01742648dee815f01746f7903f202218c42c3901100ba37bc05580af1bd600746f28323207a42d42b682a90b1a3772057c05d1bde116c294801d00da02ac8088de5207a013c96c8de71bee132c12e92ad0c623f6c2c68f2d1bba07cc6fa401d823a3774288805d1bde01b4055819719c6013c8138df9015e37d428b851d1be637c4264912f255a007435b91cd1bc102be8138df900ba37bc18185851bda02bc6f984c91d664c02057c19719c600f405a805d1bde02ac8088de50a2612e47c78df10ed602bc767411d80ba37bc009804f031616340b3405d8026013c02e80b502a604742b681858316059a02ec013009e07ec0d283a300ba37740b681650b12061c07e8df480bb07ec0d281851bd6065c67180ab20223794191805d1be6067c81e8225009e07cc0f28df51bc23e8c0cc8dd8829b0e8c009804f02de05347e741a583f601746f9819719c602ac81e90111bca0c8c0cf80251bf2089425a8ded0446069472792d6834b05bc009804f0ada053c0d24223a022379402e8df3033e065c67180ab06460a9c88a876b0f8e20740fd903d0026013c03a80071f0e127c6f0856d005a37740f98df50a56124a0fdd0111bca01746f9819f01560c8c0cb8ce3207a004c0278153023a15b40b68167074605bc370419f8c6a067a08ec11d0a3607ec6f8411d80ba37cc05590111bca0c8c81e811d033d07ee02e8df3032e338c0fd84b51f0507ee02e8df3015640446f28323032e338c81e83a5033d054e02e8df302a6067e0128df882a702ac8088de51bba01746f98323207a013c291811d0ada15dc6fa85e31b95017624380ab20223794191819719c640f40278f8500ba12dc28a8df9044a18c46fb819f1bce02441a080d700d237740a981ef0116226c6f88683049907be02f8825228e3ac48dc876b0f82001403d81510541054e0f881531bd5067e8088de5032e338c05583230a2a40f425b82251bee18c47c28df9090e0174009819f1bd60d1c0fd81531bba49040478ddf03de078c6fa8f371bc1054e1a3804f03d607cc0f28ddf1bea378404791fb01ae1b5c36881530e7d07ee8088de5049e022428a819719c612dc0558323207a017c009804f104a451c8dc876b0f8215b403d82a102de05440d2419fa022379412780890a2a065c67184b701560c8c81e805f0026013c0cf8825228e46e43b587c10ada01ec150816f074e06960b38ddc833f14540cb8ce3096e02ac8088de5064640f4009804f03e237740c282a10f8e44543b58ea300f6001c0b781670ada)) (q (ReplayFast.packedGroup 6 0x23cc4d6400b9a2e00ca003c69d1aad001634d828b0ca9000e1fb84428003052400083230155000600e8001001637bc00192eb1f3e145c7eb40038002065c007801d020200146f88de1001637bc0038ddd19c600546f280030ed6448488a84c9216a4ab42b686311f6221a2002c0071bba065c28f851d0009000e6f080151bca001c6ee819719c605d4007801d0202004c000800b1bde036403a800d0992000c6f690ad01ba18c42b6854b217221a200acfb5000e37740cb8ce302ea003c6f48013003a0364060804f23261dcc3f080151bce09447e58dea802b004c000800b1bde01fc847400f8026000405a80071bba007406c80c1032e338c02780ff01f608146f98de11bf2145c00781751bea37947e98ea91bd5004e00083a30026379400a85171bea002c6f785851f3d00560038ddd003a065c6718df325d603fc6f088671bd1004e1d1800b1bde02d40038ddd003a03640cb8ce3056e378c0078df325d637840ba91930ed644840ad856d239637da007c00b1bde145c28c8df51bf2196407c400b800e377400e81970a2a148c2908df325d600166fc80231be900060008de50016001c6ee801d032e338c00281751bc20ed49734005800e377401a81a5006a00543b987e10ed6204c0038ddd03e637d400580011bca00ac0078de9003a4bac01e83c1078a01746f780131bc6001400e80d902b21b1436392651bf1004e00e92eb017a02ec0cb8ce3002600946f684b9088e125c2b68f7b043237e202ec0071bba07cc6fa865301f100f600e8035000e37740f58ddf001600046f2802b001e37a406c80c1032e338c009804f007a379c7e58fb4807b4c2411992bc806b00046f2802b003a03640cb900519c500ae0448005a2ea379a000c00b032e338c0038ddd000205d46f0842d0055000600580071bba007406c819719c600d420e80010ee210b43da8de103ca37f42df82288003007406c819719c601d400a8001000900d6005802b803a03040278416802b00740038ddd03ca378497581f31bea03640cb8ce31c8201ec6f6877f060637ba002c0151bd2001c6ee801d01b2030c0cb8ce300be20948a3911d1aba1dac3e080050ada01ec15184b1092218c42568dee802b002c0038ddd003a03640cb8ce301f637840f29109074610ac0078089010e3e2a007c0071bba007407d8de103ca03fc6f980d90186065c671805f104a44743b58003007a01ec40b8ded096e15b493b8dee8017001c6ee801d01b2065c6718deb03e2002c6f480fb1bc205d401582bb0017007406c819719c6017c0038ddd1bd607c400591470f821e5c41287af0ed6003c061800d1bda00546f283a71d5242dc25780e300ba18c4038801102064d9c6f7856d241500560cb8ce32006003c0038ddd1bd607c40cb8ce300be007406c800b104a1dac0068ded0026013c88e8fd11bc20adc01a8de2801b065c671803d0029002e0078deb000e377400e80bd002602240458001001a379c6f8800b1bc6095c75c8ded002a1dac88a80e3056e379200ac01d01b2065c6718013009e02bc03a92eb01cd002e0458df100160d240038ddd1bd607c400e80d9032e338c13480771bc24bac8088de5074e04b400a87c3222a0b446f690b90ed613649b38f930ada3e3203bc19719c6021c6ef8001000e3774009804f02ea3e84930400f801e052201ac01d018600d202ec0071bba07c400e819719c6004c0278df325d603fc6f08de92282107c6ef8fa11bf900d67c984bf1bdd009612a854c801f001c6ee8deb03e2007406c819719c63aa41d180071bba37ac0f8801d01b2030c0cb8ce302ea378497580fb1bd2003c00a8ded24ee37bc25b81ef000200349158ea2802b00f405784b91d621dac00691150541003e0cb8ce3003a001c6ee81751bc20a646f581f101b2030405e80bb0ada1c9443d82a9078e377c318800f0b0a16e49ab845b096213146b2803500b60a2475882e3200d003e0cb8ce3003a4bac0038ddd01b237bc95284b703a207ba003c01d01b2065c671805f0026013c012856d000e03fc07d8df31bc2003c409805d002a3f4407b8de5076e16346f58def03ce0cbc25b82e0802b007400383730029017600e800701fe37cc01285150a2e3efc6f7401580ba37940079115002a0e8c8e38de7003a001c17e8de3025a48746f5405d877600560038331004a04740078813003a001c07d8de101fe37cc012856d01b2065c6718013096e14540708433093a37e46f886311bee3c546f3832905fe07a4059400f800e0cc43b5801d000e03ec6f080ff1be600942b6858d0b1237bc6fa851503d20174197829f1bd5001e012811d1bd2024c6f28323004a15b4003876b102644540078077033e0a8c00a849a80ef00942b680070ed6204c0078de9012637941918197003a44540098df30202145424b801505420e8c8bf400f800e1dac6f480931bca0c8c012856d032e338c25b8df3033e16240078df4800f004c02793211bd2024c6f280250ada0e8c00385891be9001e191819719c60074290805d03d23784975877f020612bc003924f0f8d017600e80d9032e338c02f8077033e37cc25b805c8127004c027818b0776059202ed1b90002040a007c5211026007406c819719c6017c24e849f096e003c97580fd10490096009804f0309007602e8def0126007429a81571be9007604980251be6) (ReplayFast.packedGroup 6 0x259a269cf3902a2253a263c019098d132e11085e0898f19dc4ca40178226005a25fc4031ba24242251c70f094512be19e90d489471a8473b449f80323a5a24ec37b0e260cf4875449b87fa029c34e831c893306741a288b4892f165c49c446f8e8611ba249c7b312a912262cc8938890f14ec73a44798b4624e2237c6971c7111762d389ac889f1e74227896d0f3a15b449c845382863a1a227c8df0f3a08ce2d38e9e813b08cc04e4195832a374c74090808373080c8314195832a3d5c6e341b58d4614fc36441b3a0c641743449024800300040dc81b51d19000600081b31c4911168ba8314887f023c312418983123b4a195cfa71c8606d47b842ff8e220bfa0d1c1ed06560fa43fd87a9034510ce7e68fc30c6a3e52218c70f0d4243bc20f88a71cee22143e5876301da1b22216cda50d8e374a215c0e500be0c9c291911c85870b0c5564429a66a1caa20fd0ef250a271a207d07720521a24836440d80c2018c79143d38a321ae21e2c46b1b1103fe07f856081e71d0c2ad86f70a1603cc02a43c38e0e1c2432f40558a16015428343c190ba45ba1acc19d06b10eee1fe8aec876f100c3f98344876b100c87043b3800a2a021d8c52d0ac10d6674a8422867b048c95342fb953e04ac50d41eb85160dac57286ef1c160bec28081ea84ff09fc144803285870cf455e410f8b2a043a0dfc5bf1515043e1fa83f907fa1664087872506621c341618b9d15a630a462f8beb1766100c87581bf25e10b0e1fa83fd06b20fd41fc83fd0b32043c386872506620b0c2df833d15590ea66dd8b728587248c16183598b7e2af2161c56d0b7e2ab454d837d21da0d64978918d0ecd043e08785bb0b8616f42cc83f507fa0fe417583310b360b0c1a085bf1852292c1d2c12b26850b0e76484e715a62a1c55688f511f22af44f78ae70586048c2b592a708c624c456e42c386fa45bc1b690ed19ea1fa43f586f9080e2164425868b058617821a0c5bf173906b60908108821f0d041fe81ad0baa498c38585f50b6e043c1fa83f9074a15ac953846311ce2b721d2c56d0b7e2e742cd856b254e161411f8ec91496118c65b812b008e18cc744931d1d150d061fe8599066106b62cb81ac86632bb42df8cc2835b0ff41fc834307fa49a49ab83410b72164c22d806d264e0e9420083311aca0a240d643a587fa06740d6826922ae30a42df8aac835f309c2df8aaa835b0ff493493570682215c1a083fd24d24d5c11385b90b26116c297806d07ea4c9c0d78f11071606b42b5833109f645ec94b8312835f0ff439e81af006602fc05284831a8d0d6e7fb885320490d662df8a9b0e261cbc43f87f5155a3a7455e434588063b721a1c92317390d061fa859b0b320fe41f3433d88062a6a19bce8f02e63c12198c653078d0ca62bf831285530aa462d8acf042a291218bc67b05162b92187c58924d216ea180c7090e0e098c8ba8f010cbd0bfe3898be085fb04cc09e803285f71a4c44f42f389e23d3a178c3f713310b8e3878e0285c3146c9de41f381fe07ca127c69d049d040e3a2810283f314d47f8400f87f2003a016c1f90059036e34a8f0e806f00dc06d42dd8e42198a164c5330af9074e39481d2856b1a5c15a42c38a32342a15dc71111550ad61fa8d9e81bb42d406e850a8567015c87140ef8e0a1c2407742af828204d408442a98552085c1108ab685531f6c51742a1869a1aa4365429f8d3e265a14cc69721490a56201825c85271a642408e1f275a18242b587bd10290a460a88070807b07f401e427d8566099a12ec3810f4502ae33f80aa84b7048c6814255a16a4782129c60501bd09462598222849f11e4126c67f0c31091e33f815c84830adc4c3414f829e052c3a8423988063b740d992f08453008468b42258e862252111c5f70c710866387804708c643bc43f8e7110f9081613992a88407336467086a119bd07ee34c84f108e614320f9c52d0dbd07be2ea8d8283d73c04189415782ae0bc470041e981f6090a0f2ce0908b9069645192b4833f0e0443c419984e621443f2861a832f018402f817c8317097c1c64101868e082420d81a5032e0d1c104818b033e0fdc0ef8117011e14e40f290870e8e066439f872302020ec438541e5868e08240c5819f07ee077c08b81a5032e023c29c9265068e1d1439f83b10d8604049ad41d1828215a44ce41a5833e0fdc0ef83470a721afc0d28695103d0696104834707a6106a0cfc3471c35066629c8d9282030424932804d0da61b54080419784120d1c420808f03173ba420b41878b123b620c2c0210c1e433c00f814682bb11e4789415b8e1e453a0acc06d1af1055e04a82f11e160bcc792415388ba129a0a6c0c1113105262018c4881d303a420f83e90f95047616b89c682070fd44d140fda2ee0a5400e40f987f20a546ac40f7825605e43cf90d481df117425540e787ae2faa018c03105cd038e0c98f5881c3080c2de40b585f6185a059c695254102be201821525e102ae31388fb22ee11bc14840938e8a1a5c1b786f680ff0fe46ac407b890615aa03bc215046901d61fe81d880e31cc40bc8765110d00be2ad86f6804300bc010814680bb3a1c2da404f88ee143a01ed0bd0bad00d62c28535210d00ae2b58463116d00961bd8a0280471a84364401d8d3618b200ac3fb2519004e2318e2a801f0a4c0a283a0801b))) (q (q (ReplayFast.packedGroup 6 0x2b7230dcc570b7e2aca30cc4790bd311f494744c5898a15aa2eac137006517165d18a531c1e30ca2bcc7bd026a00ca1f9c8bd24050bee09a856a854b0a1c24d423380ea323a017c695005d01d65e9823300ea2afc1528abf0e2616ac51c92950fca4cf41ed8b86846701d40a48bd30466305a152c5bf18f908ce6248abf212e4bc443f87f5036e3b7203ac075046607661fb8e7880eb05245e98c17190a31241528c7d212e1ecc43f820b04421fd451c8edd027606740ec807507f62c9c44b8b86854b305c2d58a3907021d9c0a885d48467323c11983f3054a2f4c1c08713157e2e1c87585bf025631f42d58a38854b2ec45b3871306f643ac2bc85ab05f508ce1f982a5190a2e1c79086ff04662c9a152c3f302920a942e2887f0fea305c5e983811dba06743898b87189243ac79092f102462c9c2e6c20b00e90fce5e987130912305c2e68c85157e17142df887f18fa218c3a38e3b164e322c97d82d704d24a041f984e71db517562ca8c7a8b9b05245e987130912305c395887f0fea3b7455f8c49036e4bc2244c3db0b99004e2b58013091117365e98c1702860fec0a487130e5621fc3fa8edd033a076410587b31891171e3a3823700051716396871317a505262d28bbd0b4a052460445a5982e100c5e945a384c60b9a07bc21501ed167618186608b2316fc5bf458d87fe48c210cc5f70431161e91c82948aff085441d457d951a16fc5e64579953e16fc609457589ce15ce16b92808ab3048403d803286570d4419545518186034c11d454d86fa33e22a5c4710065152644090d504d2048c21f452d88c6148e4be87a08a4322241348123101210fa28ec2d70d42271c3be8ce48a3720ec28bc7e710091456201822121b60972288c7bd001510fe95b889309350dce6838ba882b70ff40ad42a5982a320c6408c45179e0a945c041539c12054a1b1c37306c50036006843e835b00340d642b3801a0aca13fc00d04fd0bf600682fc855f00341574293801a0a4a0e8c00d03a103e600680f880ff003403f40fd801a03f2116c00d04590426006810889db003468f44eb801a1532005c00d001513a60068d7c89a700348bb4363801a0d8a263c00d1c690d7e006835e815700340554457801a115a24fc00d1b9912660068d6e892f00346ad4493801a1542244c00d1ab111e60068d6488bb003468a410b801a042a228c00d2385113e006926e888f00344204371801a42ca06bc00d01ad00ce006803286c31084169834908fd08ce1348232821b0e041a284030ece3944211810d036e06843d385c0854f1a7c7a042a588061c4c1be90eb0ed222ec9788123033a0d441058075164504e609c92b684f309a4332423386ce126a0bec231256d056e34e80a7063504c605381dc822b161433040f18e4216d2066c87119c9032e41d880719c9001e00680a709360d841b892b703ba10fc2a984ef000d02f608a816680233f540b3400d801a0f8c0084067896a3ffa00cc5ff0d0d004603387b1001a00441b383db07a210d400c89050c4224fc44b84c6816f111c23440ad888e275a036c37d02b501ae134849a80230044033c49707b60032008c00d00321ec41e883db127e1884389837b1302006400683d1127e1c4c1f088b907b6188401288e10ad60044240849b131e225c4824011801a00641e8893f07b6262c310400d8466113c066849f0022230c387872f10fe1fd400684890196019c1fd83cb1166169c0a1849901e101a63508ce480cf125c24440118912169c0084039a22a1dac7514011935a113c1108069093e003401c8011019602f4121848900ce15ac26c81731d1d01a62cb84888073050c49c4011889e02b4119847900d601a403380111a4a01b478e849f0032032c05e80b7054a3bd4443824322761d942ec8f1f02f2145401c8578816f113c056c45d09110046227848908ba09e405680b702fa124c00681b100320a9443f88870fca1d940bc803900f21dac3b6911522060a9c15180110492220409842a5819a08cc24490990b2e266a13cc17d092608cc24f8019019602f4036806908a2134c1218eff04f23be41608ef3049213a484c9097054913a68c0844e89a7169c2444451889e08cc24480cd0032088410e820f135a11442ce832f0646266c3b0909882fb124c227848908ba08cc24480cd093e032c05e806900ce05f469087a5048622242ce90991335124e244844f09261176110845c892708cc23cc70f0e5e221c3b281790246122424f80cb017a01a42d3824308f108ce0068489093e113c06580bd00d208cc46585a70b2e125c0a189ad0486267c1e58221129a054423cce6d1e0908ce23c8488801b12242cb84890b4e16b40068489092e0f2c2d389ad11ae08cc22784890b4e26b424f88e3115a0544110932511b508ce1198489893e006422788b909120f2c1ef893f1326134c2e382150925135627a85b889a7006424483df019a26440a184d2898f1a644c74489819a00644c886210912131c091801913261c3c397887d10fe1f94428895506fa4a9c3878019131e17dc381929112f9134e00c89931cfe15aa263c019019a264424489930e1e1cbc43f87e50c4245bc4aa447987be11e220cc2870029033606680191342165c4ca40cd80322654263849f09aa233406683cb092d033606680cb00d2106426944d5889e1004732894f0806) (ReplayFast.packedGroup 6 0x8a24bc3f926a605a436a87290d0a125c6288c6b1a7612440238f4d08c612b42978efd23c11f16231885d0521125e52c8cab02a238ec2f78f05042a2b9a0f5c67b03d5001e1fe8006813b0fd404e444d892e46621e9c55b1a21053e030814e822304446d0406380c61f120afc32102bd0c9e19383d281f3113407c40258e260092149ce15052503f622680fc80331c5400c480b90a23c842fc935915fa2be423187111ce1201e762856a900b12fc61645fb8e6221f43f78f210bf62c723fec9f11bae28023fdc87f10c621442fc93590fcf4cc43efc46304d21f6a3b5c43f04d21daa3ccc0450fde0dec76387988fb7056c69a8e5c8fb312e484945fb93f62c145978295161d119623285fb0c291f2e55989e704422b2a3e4c6f9141a2a2c10b8bc08df31f242df86f88f932a4411089e08b43231444585a114f914b6398887f0fca21442fc852d26b11ede0078e4c8d7319bc5ac44979ad2125a007c3dd001d0da685a850681431a740508368890f0d24243435da0b636c425a9056801f0f6c007402f863a00bc18d407582b6126c017c35d05d1003e017807507f20a1c9a9869d1ea21e8c00787a080eb01d401783cb0d3a3d440028677050e0b343d191e509360fe41d082ff0e521cb443f886305a61a742da8569053a141c27387b725023dac35c47b794b22b9c6008c73015e30f23d7c7391e851336780866080eb00bc26680748f3f165414e85070edb42d40ca40758f6e1a747a883f9050e1db41e580050e5201d49a9879f0ad605141cd810909da16d43d78d3d053a141a3dbc28722ea0ae48f247afa4ca020414e864f03291e7e34e8f51050e11c4241856900fd1db634b836b0ecf1114025831c899b0f6c01783cb07f20a1c2cb80050e52104c17f84770ad6466409185a7047e38ec3a48f6f06d6133468e917505a21bc4273806f0d3e1cac43f888710c61d943b68ec91f5911763a48e3a805f00bc33788a0805f0f2c1ee83db0ece11742ca802f0ec30fec059402f8cea00ba079c1f70b7500be17f872b1112202443f88630e861a5431380f3005e1a7c273834901461d8423e40a3884a1e7c210405b8146016a3b3c7af0e521d9c0a1805c8ecf1ebc39485b508ba1a5499384770f8e155c28783650ebe0b943b3830b0ad61e8c0a281370baa194c3dac10904cd1ebe99387b68f3f1e7c6a9445d87ba0f2c1ed845c8a2315943a8445d88ba34e4396887f10a21b4c28881430ad6118c9ac8cdc8a2334e4396887f10a21ebc3da8cdd05e64bec3d382691a721cb443f87af10c60bcc66e88b708c615ac2ea8f270556139c4578266870b35a40a1801526a60e1428847c7873e15aa3e1cd690f77466423680148f5f23244bf88f1129602bc4b1445d879611723d0d32709d91ae65298c6900ee2b7222ec3dd0f761174318872904660f6c17f872b1112202423e86b9180228645848bcb116e0d442318421107646643cfc21505851ae63958889101221f43f7887f10c61e843cf88b725f617e4944846308ce466435c8a35130a30443d78c548d731ae441d8aad042a289a3dfc5bf18b51e7e6398889101221f43f7879f0f411eee99383db0f6f1cc443f88510f4611f447587b58bea182c30686150baa3a423d8cd170f4d1ebe1c0819f0aca0eba3d5c7130e5622143b186b92126150461147a994c616fc57f47a7870a175403d84988f4b250c5f347a3870a0e1c1cd807b00151e865908b1513fe0a54599479f86a235ec210470182a21c043d1445d88a619dc23b93270ad60bcc0a281370baa126422e81090556099c6da90a105a2134433041b78d720d1420187b3036e29a412e89dc8f3b1d2439f479b8c061d3a3ccc127075d195e32b8c908e9f29042df89e68c0705443a78acb15660884301474f8b7e315c416860399fe15aa2b1caa30b7e308a1d7c7ef02a21e8c1d78249065e0a8c3df874f0c06158c381479787023cba3c2c7390e760c520aec28f02b91dfe5f485bf15311df654c8ae314e22ae46eb8aa88eeb29fc2df8b948ee716fc53f8a930ad6048c37347718e221c4c5eb476f86f62ee23b6cf6b0586354c694817b02fe085469d46dd8b7e292a266c69706d60a1c7b7844522ea133433086dd1c711dae8b4888117691d9e2ab8766888b111416846df8e1e1b7a35dc6950aae165c23b8d1d0a1e3b3c4b8447d8d762fd2236c47d08da12623b4cba904e621248b48bb688f7028c23d476788d6128418547619a5231ca37cc215141d1bbe57d827317851ba62408f128dc30fe434b8f6f050e0dac847831d05a20f7402546df8e221c4c5ec46d990ee126a36bca950b7e2f920f5c69703d51b5639480748da7332c5f88b43185e1ae463246d180960b42362c5bf18ad1b0654985bf17c51af665985bf15ad106e432841a8d7731a46678b4718661ae616b8f5288e7181c23992de8d6f16fc5cc46b38b7e290a358c5ab122d093634d824c8d531d1c851468789ca3b3c28346638d36479a217c6070c121752213c427085d0ec693283b08cb715442f9453981a614e488c85f28aa72b3410a821b1485035e2af855301ad046686781188cb3189c34a80f30d3e4d7a32bc5bf158119562df8a7e8c9b326c5958c1b1e622e2a324c1851dd5191e05f8ce88c7f01342b54633821e0c6a2eac1450ba9038607085d68c4f1d0c34a888e8c4b1d0c01746218b7e)) (q (ReplayFast.packedGroup 6 0x2b0c51e8c99042a4cc441d8196815f1b7c395887d04da02bc24b852d0b7e169c5cb426d95862e340128a3c824b1edc36f872b10fe214443e87ef0166271403183f9050e32a41368ab5145a25dc630933126b201242048123024a0e841bc83ae88130a4410b83d38b4e3162136c7b70dbe1cac43f885110fa1fbc0598ca900c60b8c07ed35908c615ac09185a70aa60a4435989e8816709b4635406380c61ca405986d5051e0f9a059c0fd0e5202cc1f3428588c61f6a00ec69b051600742b582830c0e15e2059c0630f6e1b7c395888510aa21fc428872902860fec147856b08c616d4600935901661e7a07ec063050a122407e8b75188e1b9c2968123254e311207ec7290f6e018c204828509121b7c39583d308321b5431485ff110a1d8c07e8aef00d22e1220cc6df0e5621fc3f28b2517523c8486a833d18fd0f4e1e98c86850b018c3db86df050a31cc726872b10fe21440a1828f0ad60a56231935918d10a1639483e708320a1420480630f6e1b7c395887f10a22214394814307f60a3c2b584630b6a4d640598294885f2cac6eb8c1a852b1d8c42a82950032334a14acb2b00d23272142c4190812018c3db86df0e5610bc142872b10fe1f942578ba4850b1cac43e87ef10fe1fd414280af0a5a1ff414a8b6c815f271452680af173d10be43e87ef10fe21440a1828f0ad6118c9ac82e28833102403187b70dbe1cac444880910fa1fbc44288210e520f9c394814307f615ac2318d310b6a09b414780b308310a3e147844c88331ca43428047149e326c6658b41092220ec25e81771da90f4e4e28b83146e0f4c63c440980c61ca415383e6850b2e342968c9880eb0a2c142807487a721fc3f2887d11021e6486a42e3949a326414a8c2a857715245d442a79ad20a863d1841884db328c52a82951869018e394806307cd091624081b78cf63c4a07ec48101f9052e33d866881fb21fc3f2887d12fa2292057c8490f321b9a031c06300ef0a3c06f8e15085e4a9a031c7290b6a03f43db86df0e5621fc43180af1802018c3a18077177a2f0c5e28bbf0bf222ac34f855b0d2a244432c40778dbe1cac600814b1112202443f886310a201dc36a85ff0e8606dc5088bd70ab61a5410a8783057506de9ac8463036e27cc06d8575141506de3a18215084a0d242ad869501b60a9c379407794263db403b414b8dbe1cac43f886314c62a5454980470ab61a542318a890aea141a031c6df0e5622143b1885510fe214439486850daa1e7c9ac81b700c62f141288bc880c71b7c395888510aa1d8c43f885126b2119c231846510c64a249988889101209141288bdd142e124403b85d10ad60b8c2568ec500c6052c7a642459606284c2bf8bf8836f2a645478019152902be07e87b7054209b4057824518d102be36f872b10fe06dc3fa8245015e27e46eb8a1e815f02bc61942458dbe1cac43f885126b2118c2b5839d0165065e10a8077084a065c2058409069e0bb49408e5919f506de55e86df0e5621fc1e986d50e5621fc3fa81b713ba375c4f141b78e5621f486887ef10fe17fc2ec87f5036e2a84248815105761c042c186ab0816172c12285c087a71fd45368dd7154909b62ec86df0e5622143b1885510fe214436a83d3086231b440a935904da0944518426d8bfe1cac43e90d10fde22143b1885510fe218c428933126b24a24232846704a225ec6298b1f09220544455826d0e02160c2c086ab03ea172c2b28cf288631b5436f872b10fa1fbc442876310fe1fd40db84310a2214bc4fc806914a114be39588850ec6215443f885126b2094452e45118dbe1cac43f86d5111220244438765110a1d8c42a886310a2085403b8425032e102c204851119a62224404888510aa006441d8b2a8a234cc49ac928908ca0944588834f05da4a0467d851f0f0110c636f872b10fa1fbc43f87f5036e222440488870eca22143b18851144208542188b3f1076331a218d35908c62174148817f165a1f6465243d38dbe1cac43f886307a6299c5598ab51572047421843d38dbe1cac4428ae107a61d8c42a86a10032339453443d38e5621fc3fa877c854303f43db86df0e5621f486882a10a22311c6288c6b18c634ec24880470b06118c2e183d3044a448c2b545118dbe1cac2888889101221fc3fa852f14aa27ec52788a7097e288a297c0af042a30d46168c1d0f8a011a288c87d0fde2adc4f58ac5052a2a9a150c0fd0f6e1b7c395888910121b541508c7314b202bc10a8b0f107630e2150c72b1112202443e90d1110a1d8c43f8851156e2b8c4f588ed11de2b7c5628ad714de20ec15090cd0bee229c2488151057611941368275041e1604353851081fb1ca407e83e6892f2a042968ad481fb03f4394846f0b6911d6372850681fb1ca41f3849701f30a2c07e8475090a15a407c40fd87f24d4c07e81450ad5125e394849707cd148e42484630c26148a24bc6d50f6e1ca436f872b110a215424b879f0a5e16d23cfcbf117da2fbc00c8bd68a5f1b5439486850dbe1cac43f88510a5e300224bc729092e16d22e7c7cb105a173c62b44978daa1edc24b88130f3d205663280191899204e36f872b110a21546508cd3003233223cfcad7149e318c0578c2c892f0a1c36a87b70e521a1436f872b10fe214424b852fa6b2118c14383f90ad60514050869d01021e7a128c6a104a2) (q (ReplayFast.packedGroup 6 0x20ec3bf40af9c9a003c00980a3037e1cc443f888910a2218c3e488090d821ea434a93592662109423182ed0ad64a040a284e70a1a141c2af80a880c71b043d48f210421003e72680f9015e3934143800f00c6043c00980a30e5206fc398888910121be434e842506923d0c18e908f0b2e1a1436840af8e62004c05180631c9a003c057887f10c621447b782d3021e1a5c360859726b24a04370846309ce11d20dfc1bf1781028e0098e4d051e4664231873127822fd200bc59500c5004e0318595002e24bc05180170e261cac43f885100c6004c10f80a3002e1c4c3958889101221fc3fa87e500c62ea444090d502460a4a10fc0a3002e1c4c395887f0fea087c007828f028609b41a287b3033a173210fc0a3002e1c4c3958889101221fc3f282ba8147005c03182a1002e028c14a8c63043e1c4c395887f0fca0a962578ba8852b2c74389872b10fe1f9410f87688147028c00b8c6f0e260a54152828f18c50a960078c6b050e1cac43f88512772118c24d84870f210a5600b8ba9002e018c08787130e5621fc3f28c0d22d209a424d815b014207bc2e984508147018c2ca80a281fb16fc61240a3802e24bc03180170e261cac43f885101460a54009c28f0b2a004c5278cb301fa30b2009d1991ad2050c1fd87bd08e2004a14ac017052a018c150cab70b2a1efa14ac0a3002e087e0078c6b051e46643eb8c628147087c38980170e562224404887f0fea1f940318ba906f643541c8812301460a4e2ca8293110612fc9538c2c85272ce44fd83b5161d028e5d48a2f163a4cf44418ab70146318a10fce4d043e005c237892e84db46642318c2d008e30d210fc36b054a393200bc01700ee3932057c24f015d02ce2a08022814719ec149401780c616540318e4d0166087c13682850e2615b445b84630b2e15ac38992fb116e012484b887f10c64a242fc88891012214436a80a308ca005c79384e7250230a417685bf14c9005e84b887d0fde21fc3fa871307020d147a982db033e3b1c00b426da12e21fc42880b32332118c9ac847c843f018c10f8595157a16fc62f421f8e261cac43f8851052a4662059c71300c61cac444880904da087c15380b30542165400787290d0a0a1c1fc85cf084a0d2434e91e5063a423c36842a188de0a1656e85bf196d087e03187290b2a1174389821f0e5509b6389806304da165430d8975054109b639580630e52165422e821f90fe21449ac84632332218c7b782d32502139c10ecf270ad5065e3d98b6a82bb1c4c10640b38b2e018a057c67b0dc1018e03180b3015e018c0ae8197152e16fc2d38be6832f02bc0ae8bef0f6e2fdc0cb80630dbe1cac444880910fe214410f8ba90b4e087210fc7d7233108765f38a1504422fbc2fd8425069201ac95a415d815e018c0ae821d0b4e1b0210ec15d1c9a065c05780630f6e169c36f872b10fe21449988889101222143b188630dae08743d486f900d21094176928109ce34743bf421d87f20bac36f872b10fe21449ac84632662012413484b111122024443876510c6221437c856b0d3a1094211812306920c948f28e6905a61a849408ec309ce05fc68e8a16842329dc2df8b5a841b1fec3954197815e018c3db86df0e5621fc4288a0d178a2f1c5e192ed26b2065c10685a7178108362319199037d065e395887f10a22f0c998826926b2218c5ab86ef050a2a2c7078bae815f02bc0aec0630e52114c1f34125900a2d0207ec40326c902be03180af016719fc394815d07cd02be03187b70dbe1cac4438765015e0494059826d01fa169c1d740fd8e56221442a82e3032e12c4443876510fe218c428933126b24a2402484630b4e03f410f872b110a21541718197110e1d9410640fd84222792059c125016602bc03187b70dbe1cac44387650552087407e83af88ee1e6a10ec6df0e56221442a82e3032e12c444387650ec621fc431885126624d64944804908c6169c10e89ef0b7e27dc0348213148d0aa639588850ec6169c15485bf165201a41098c94855329a40348ac704271a0c35d412580c6049456b85a70b7e32ca092c063024a2adc2d387be824b32ac05780fd05521ecc5538125024605a6748804681671ca43db8063015e02cc1f3816904da084c55985a70d89084e25886df0e5621fc431885126624d6494484630092169c10989e5043f16fc51442138e56221442a82e3032e221c3b28211041b21740a8829102f608341098eb084230544558856b02460a440bd821f04223ac2136caaf0b4e16fc6254169850e0fe436f826d075e05a42d3874e82d34d4c0b4872b110e1d940a885a7047e173c78284d90c050ebe36f872b110a215417181970962222440488870eca21fc43187f510a24cc49ac928908c601242d3821d13de16fc0868a1c843b21740a8829102f6083c10e8eb085c717fc35584950c7109b636f85a70e562224404887f0fea2b242df810d1831065e2ff86ad1d0902ce726806307f20a1c9a981690166065c5178d3b01fa08fc1548f051cde0a420cbc063050e02cc1fc80fd05521ecc5538197024604920cbc3a112be11b42b54125852216fc52240fd8b4e018a059cac50b7e169c64940af80c61edc36f872b10fa1fbc05980af024a03f455a85bf07a503f6395887f10a2218c4438765111220240cb887d0fde0b8c395887f10a203f20cbcb2d189e) (ReplayFast.packedGroup 6 0x375c603446789c2143a0dcc097001e104c0dc44538be649942ce44519b46061c2dd4409801e276a1adc40906b50cc60078330889b3af475f84b71a1d10c6422850c837335240dc442f9f763f1425a8d62885b499419d442b8bee18e49598616883730a462f840317d50cee19d8376883336c482f84b720b506e634281b8881f0f6c007440b842e085462e4409a04a40cc1778e4887a7292410d8a32876b003c6a440f18e3603c21d9c00f14bd0ebe06880bf06ed0eb638487071cd50eae3508cc88703277c2dd4345996a16fc56d43378a82178210fd085043e376a19ac4b51fc90cb62b483258f460e82171c6410b150b869c4833685770b8415d84b509724162170d0551b5212dc82942db897212dc81b42d98a0e4ab40ca417382e634da15dcdab096636b2149cd2d050a249c69742398eda08e2058c0b109b9019e0338292847b0304068823c855313d4108c26d081e12d410842a79ada35c42598d6a85270a4c6c24295868e106a149cd7f09663602033c067097212dc7fd406780ce4022147cd9b096636720c7c18f19190a1625c84b51e9109b66e78d970d12376a11cc9070a1108c62168dda843f12dc8464211a10a41f4344902a841b09240208f3e832f330c10b8aec82fb1a84570415d81aa454209fc933197504f6242928e82671ffc396412f90a2218c9ac8ce71a5104a6179847882134b3408484e880331a5c00c41258e22350a088c49b02b60cd47304107a50233ec224851f101d03f63878711189d01ae0d5803280c71c4447b402b85b2354200cc36b056219d4368831c801f0a5400c802b0f4a001e14a80190056003c003859b17b5001e0158019000e2ffc5f38bc7001e1c44395887f110a21443b1813b0b5e2f442b5854108c61204367909317de0d24582806b0c39001e007859b003200ac0078bdb0e221cac43f8851027615ac231848117de18741348007160a09cc0ae402b852a00ac007813f00560064007848104da011413480fd00c62d6a07ec5bf14ee018e42e87ec808b385495380df026604f4269402b801e0f740158019001e1cc443f887d00c606c40b7859b027601143fa87e501fa2d745808bb510663cc413882d7020e488c0978407051d03f642880f99d224d62022cbc310162d5a015c019001e0bac398887f10fa21443f2886300561b0410885f91a324d6494480f904de09dc23189411522166c4be812917aa269473985af0afa119407e402b80561cc4444880910fe1f9409d8111008903e62df802b0e62222440480f90e2204442cd8a8e82231c442cd813b087e270c5eb82690dfd03e62df802b0e622224404887f10c61f94428887d05d603e4360821111aa23642fc8d1926b209bc2d7827708c615f42cd897d1ce21194547870306fe03f6051875309ce20a42dc82e10b8615c207cc13b008b08343b58b5c80571cc443f886310a22f045e185bf0bf234649ac87df15150066015800f027e00645d4871306f643ac09192a7005700ac007816f003203e407e8ba910921c4c3968889101221fc3fa81250e261cb443f87f510fa1fbc1bd90eb109201147638f2104de24545878403068a42441d588bb075a394419082df10a61f342fb81111ce503f600c800f18c60f7400c80f9163a3c845d440f98056006407c800f02fa2b9c2d58ba906f61c4c396887f0fea43ac11c80fc82fb2adc2d587be81f30064389800f01f21cb443f88890fca20242a4815d87ba2ea207cc0190e26003c0ae8c5b046203e410f92b682bb00640ae8c6f0e261cac43f87e5001e16bc1ee8c471752150473a83490db1057600c800f02760f74003898b17510556048808d063504e62fc87e7116d006600c859b001d03e6118813881474a246949281065a2dda00cc01900570f740074019801e16ac0aa80f90e2600ac39688850ec62154007815d1c2a12040be80a30b5e15ac1508133027a134c96f8197171200643378b96832f16fc2a0909300460ecc530417d89021ca42d7891682bb03e40078e15090215ac099813d09a621d20aac49d01f1043609d817c81f30a54086802b050a03e4389872d10fa1fbc442876310aa21fc3fa800f0da610bc2d786d5036a1eac00c890d166a2bc4585854106f621243d983ab04f6055445f410d801e14b41a185af054d03e6015800f02ba03e45ca865502764adc105819681f300ac007828502ba05bc07c85af0daa1c4c396887f0fca4354424804506f62224404887d0fde22143b188210fea195c0aa8293021a158a149c5bf0ee62b6447484630a8209ec25d86c9085613020aac40b02aa0eb20aec7130e5a21fc3f288b70a4605741a14285801e16ac149802b050a14b4389872d1112202443f87f5124604345b442a18b2229ea149c00f05260a8423e82a78e261ca445b84630d610a8609d82a104d2001a150c71310924bec5d1402b80560a562d5800e80570a54015800f027f04fc953402b8e260a54015800f027e15ac23188b70c350a560158295093a231214ac02b118a14b430d42938b5e003a147d2250f1500ae007802b04db04ec953402b801e04ec63487130055087e5d481230d9906fe134824681f31c4c3968889101221fc3f28548815f085c58b40a38d6e2a0a00bc141026a134a009d2a701be050409a8e1509a5003e0098c01002e393403b80130146003c0df8731111220243e480af0f52))))) (q (q (q (ReplayFast.packedGroup 6 0x14b4584417b86762d942bd8a870e5a22dc44384630eca16542b585d11726169c09185ab170e2824762802102a20a44253817b038212d41428e070aba25221c2c69f025d0cee19d869d15ce479c494433b870a0cec5d4438597523c845848a750e261b341aec12b06b716ac4ff43479e422d3a19dcf21167a16fc53a43319e422c22196c37d0edd0cae158860e864b3c8459e431f84ba2dba13ec0811dae18fa0e8c60d04f9057e09a81d081cb03940af4303a6b24ee466b406d961e01b45a44301a67e4ed2171ce0926d50b6e99384e885ab115c2dc42a397524d0c61e428f975629747078c40851b15ac92d8380802f005c2b5427d871209f2143cc21029212447b64281a6d6397213ac45904b249520d6c7090359099e1338bdf0e2a2fea133c7170e32329a12acf891e2e05d46ba42439b0e0b6c14740d781ae1bda11dca730b7e2cea0dcc4f10b7a16e46a781c91b96142a0d9cdff191d069e0bb883a82e30d1c09b416b817602020b2c491085501060208ae880c7333c6648063194105162fa9290826f1e3c70d85ba80ff088403f40f58e221c3c64c40b1804610543bb40078796001a050c55b1222189a03fc21514d5001e1ed800707be0ed2003c07f000e11bc20780a1000e01fc3b083df07ba297c1ed8aed042a1fcc236407f87b60f7c0078d49000e0f740508cc300fe0b4c7b78d7681430f6c1ef800f18ed01fe6218a5f180e08843f9909080f316fc54d4055881601541108ad080ef4ab42dc8d910b1e4afa02aca3308162aea00ac6950aae013a003c07707b60f7c0078ce107b60f7c0078d49082600541018097000e12c41ee838f00aa0bac1438fdf18ee418c16682bf059e40d47fc8db306aa00ec058807880ab003c258805514b631d46018c3f0b4e32fc2cb8515195901566a48c4319b2276466a8b5513aa31dc60385f706a21c5c777842105aa200c42887f5033e4ad49dc8edd089609d408990c6802b001c2d383db07be117400a4051a2ea133200ac015073e3a1c003401587b60f7c00384090f760f6c1ef8409000e19dc1ee801505560af42d385970e9201741ce85d50ad21cfc250860b1d06118200ac3db07be1024003805100aa0e8439e80150ebe01f626d8466802b0f6c33b82d1085a005202ac0070cee0154268866110ca4a6c2d38597070101561ed83df0812014433b82d11b6a10b433084a1026e05143da85d480a319dc1ed83c3075a4994250833b093201f416840418b7e32fa00ac4c50cc1002e0ba8f38800f0f7c1ed81b907ba0f7c1ed863100160b3c02582cb058a0af400a83fb000e050c1d084131a920f0c14d85370d7e0c7c7fb90331fba0104724401580160b1416583dd00960b3c02a801507f201fc9a5401587b60f7c1ee800b059e0b2c16282bd001e01546a48413009600541d08387078621949329263047605940508242802b0f7400a800b059e0af439d816b00a242ac04080f508a505ae02a856a81433b0479c81711f5901561ed83df07ba005400582cf05960b1415e804b009a0e7404080c11a6649940508661001e18c46a482e50b2a42d40d9400b80aa0fec005828705c60e8438381108017095400a805507f60f741ef83db05460b8c99d8595000e104c1198d4904ce0c94140828d05820adc1cc8da7267611c400581a702d6156420c86310c9e42d452f847d26da06ca171c14300a90a8e02a83fb058e0e12133c50109fe17c40ef4255a332015203fc3010741015602a807f09e600542f185b880ff01fc2b54239a16a16e203fc3df081e00542ca83db191e01fc2098d4906ba42d4793405587b60f7c1ee840f191e005403f8055050e0fe411c85690b2a0e8438387090602095414d865d13760ae493287af0a71095622a8267130e1ce415c84448473015400a859500fe09540ca4055802a103c03f83dd07be0f6c64782390b2a104c6a48419216a49dc13380c30e720152133c3030cb649da11cc56b002a165403f83df081e323c0ca87c707360514329823905a1090e4f68a5b14660cac4fe407f802a0f741ef83db058e0afc151840f0ad608cc03f85e304d501fe23184131a92345c20484830f4e01fc325844d19aa114412185f50c2a213c8aa846c8487297c03f8595048604840ce8aed188631dc6038215076d090e6a484130066099c1728243029a3bec0bb8d2a85c31a7401742a3802a0f6c1ef839b073a15a4119864b0826003c6a4824905750a7694d85ba84930a742f184d4848732bc52f8151180d01061248041054500561ef801507b606e20acc3d313d9005612182cf058a0af41708015233235a414d805102b10b861ed83df0661090e1ef83db05c6104c1cb80071a920f7c1ed874907f61cfc1ee80f11ad246640a186310f7a0cb43d88e3b09f2141408582c1056e369c0ef81a7048649940d9c1b306b505ce17081731a350e5e1ed83df08260b8c1ee823f072e0e7400783b31a92114423ecdb127123eb21cbc3dd07be16d41ed823308260b8c3a4800f1a921cfc242856b09fe13e42dc830308310b8e1ef83db07ba0b1c17183fb090e4662171c7491c76104c31885b50ada12142b58487072e0b8c0078d4908fa14ec66185bf14e62ba467b8aba88fb08fc764847c890f10241964485873604dc0a2840909d911f66aa8fab1f02150c7d4447580a20202236c00f16aa003c66f8c4318ee) (ReplayFast.packedGroup 6 0x17d4145807503d6001434d8045254e001c39888850ec621fc431812303a605f415180ff031905f60e982a3031a05940be8a57186e0e945d2425b84b6048c8b787e30fca455440183612445096e05383fd256e0774105835884af0cf48b742518e8a0a62121c6b9012d090600f8eec846f1814335871b048108be2cc8c7a82d70b5c702916e819b0664066401b803605aa115c3231d31036e036872301b5044e37f837281b701b430887290d2a036c0898e3303e70abc2b5411388c61ca4308806d01b617d447340db8cea0ac406d865f08ee120c2388e230b3613a4003869501764ccc8e48cf1010207cc16840db8f7a19d41588e190d2a38cc38584e90226116c06d847108c2129448b421184e60842112c55b0e861a541c286f281ff1b2407f868a82a7054c2534211800e2d8a0efc5e71d6e16ea0ecc1df03b207720fccd4d0eb900069db8001096e33ba02dc14100b507de26d856a83df4a5c8bc831883db3f247e686c71f4d00060008f610002385c73e41d983ee07a20cfc27f062506361478aea83170da41214181a57e3b3c2dc41679d9e3bf4698850682cb1cac44287630161057e0af86090fe1057e23982fd254d057605e81de81e700448678166807b00f407941139a261862080c27302c903fe29d84e723c1026604c9031070103e65938273170d037685a80dd0a1903c67f08fe3096e0a9a077c1b319b1016e241805a81db015c14b40d38122023418c40b781a2034c361409f8e9238b203cc2fb04fd01b60078009800e002201ac667099e197a004c07900121a7403691e7006901b6053836f056a089423f822b066100d6398887f006a01b4231885126b201e4004869d12b610e424d826925f101b603c80350456002472e87910a4e1d742cb828c806b01e4004873110fe214495b8123006a118c9ac869d014e2ea413c8db6806b01e400487290f22397429380350b2e03fc2b0847f0936030488840358f224adc72e81351cf6245c19284c91c5a00d4393843d08fe126c12b8050806b044412c82b3071a4daa004c07907ee39e407c800880631ca42da40098ad6002403c81cf046e08ac14685970062143c28685270eb900c603c8009045608dc117873110fe048c1468597031a06040e18135264e00c407882af006a062c03681f90b7501b630886d510460ec414982bb00ce0e9c142403180f2002411b872904561cc443f8123051a165c30886d510a2272404b868500da0e1c1348031255a03b4294875c806306340ca843b09ea0b4404d8210801301e4004809f006215a470e85050d5100c62b580b70012165417f807907ee169c1288e7b020203bc85a811300623824004874700f216ac091861107ee169c36a82510e5621fc42887e5070e4cc49ac82690ca6193c0ae815f01020b2c43982f082bf0b441368349097209ea0aecd2715e5044e25392210a6a396a077ce7b055e04d409183f704a21cac43f8851070e4cc413480ef05560a6c33090a111a504062ca85a7057e0b3416385c721f2057414a81010c9638242534101855e04d4333870711a603be01984f102bd02de004859500f216ac2d386110daa1ca434286a9016e345c70e84ab0096140c0ca40b78e52002403c812301de18442d38685012e165439382ff0daa1cac2d1870b10fe38244288387095602dc99840ef8c221ca4004874700f2169c34280970b2a1c9c17f86d50bea03bc851856b0b46048c395887f10a20e1c30b80b7816e10042e382cb0552065205bc07900120fdc17f872b10fe214418185ab083a02dc12d400980f2076400480f98e62118c43f885126b20c7a004c0791cf607bc07c856b055e04d409185970c221b541fb825103621cc443f88850fea218c3b18035050a0a4415187130dce17e43d08bab15ee2dcc1bc81010a8206d416b819f0f2e1a9413d928107d6044c0f68353001100d6390818b0fea100414a8823006a0a1437385bb1d362dca0f7c1ef08c615bc18141ef80f20fdc73c80f900f2165c30886d50b360fdc12887290d0a07bc0ae8873064202042b081950b16382425441ef939201e407c872b110a1d8c2b5812310fe0e1c73d83f7050a07bc2e9833b0dce1ce45d280b117550cee1b1844286431c14384815d10e615840408ff3032909460a08d0481f31cc443f885104a203e418fc34717510946394873110fe218c3f2885105fe01e4091838726624d642318049050a435457b8b73122e0b5c25881068317062c38540ed8a12073c2b540b7809217dc36f88850ec6215443f8387063e1a84251841f04a2008c1bd8639064203b405b83570fc2204218fc87d0fde21fc3f28af303320cec5b0831f171d096e43e87ef10fe096c5028b5f171a09745b6425b8fea1f940cc825b16190e1e5d4819921da2c3a1bdc86303320bb467d8ba88677218c0cc8ba91402281c08e8a0486630b1c04984c71ccd0c9626c84df0f2108960538ee906de3aec8b3847e820321fc428935908c622143b188631a521b2436584e70a760d242838739088501b69988ba91e4201b204fc237044a156c34a932f06ea033c2e38447013e040212dd16f04b63a4a148c32517390a161988b648383416c31a8ff682f721fc3984079801e001c0bd81c10e2601e20e0c17b067607042fc88b708c61cb443f87e512fa21e41bd807980f22faa0e0c34302f7478c0bd833b1e42)) (q (ReplayFast.packedGroup 6 0x16c43de81ab0066009c0ec8123028625a4069893a8207076c2dd81fd07010366003892081ab38dc72f86351ca5034e94c830681730f8c4ec40a58b5a166411b409d8b7e237203cc06d07a201e2047d359175101e603c806d1e42023c0b783cd027616bc0928b9d16fa2e1c39688850ec626cc5d580db02d22e92047cf2100f20bac0038b9d14122df449b893b04424d94398887f111221444318809145620ec1a7834b1756036c5d2804716e62ea46e0808f080e1aac224878080f301e47908007150d023e5d48d0d064101e679085bf05dd01ae19d8b9c805f043c017806b026101de1af802680d701ac34e85970b2a09442b4802f013a029c03c406b8b36166400c831e805f16642cd8019063e0d9c23f859b00320c7c01781c90bfa0d9c0358143038604d4047810f22ce110c39c8665004e09fc15b82c5058e0b7403b407988621e4203bc59700320e3417482330182035408f80770ad20652035c69702060064852859b0e820c7a017cd17005e0d9c3de80a70d3a023c087802700d500be2cd8595021e1a7405392b703b21abc300847e804f461c18e401f8052009c06c40198b2e0f4400f8019028e02943928275004200640528725021e1654706828100f1008600f859b0032051c052872526b609d400381850ad5007e00c82890562007c0108725014a05841e3869d084e00641638f1102e20452010c0a526b61c94087909b003e0ac40b083c70d3a109c01385990b2a15ac0d682010e921a740f784170a020d9200fc10f0d3a029427691c901a61b8c2ca89ce8033166c2cb83d10d3a043c00c8767021e1cfc2ca85990171006634e810f00320b3418a4019821e055400f80a526b6190c1138019004201ec27640218e4a05846ca83c6803f00642ca81470b320294392810f0d3a345c9ad909b0c1e098c18a84350171006634e8019003e043c029802e8033051c052872526b6008400c825f06550066010801902b2043c0aa8033022e16142dd4159803202949ad80210ad21834718401982b21c9405283c726b600840878595028e16642c982090e7e109c3a4801904c645e43c240198032183a010c0a50e4a4dac2b480071cba00820acc30f0b1205040b18161028e0294392870b0f4216e42dd845f26d2098c31940f181e20a9c25c8334828f4a9c2ca810f051616642b493a107a206dc3a440a587060e241c5815903be1a7471980a50b3615ac019814708b639720efc15907160e24384869d1c660294784803282b305641c4838b03be02342a541df8b2a0e240ac8383021e165c2b482e10d3a4a9c68b8479139e359c069415987120296087869d014a01ec02b802e829b0e445d540fb87222e7206cc033136e051a05cc36b0e91015602a8158805b0c04441400d801a0b1c39d873d214a0fd411f81df001a38e42f385bb022e15442dc810f055249dc99385a90b4e159c2f68309029a1bdc3a682b7005a1984101821f191d003639d873d214a0fd40a68551047e003495d4073862645d4168400d801a3ad407d8328805b043c68b873b0e7a429421b85510b4e129c394831f029a0cf471c85d904d20a2416282c705820adc13f84790c4a01cc0fc80d90bce16ec09b802d0d7e10340898c850832087c6b981f50a4a0ccc15d89c101710cf639d800485233404148433ba2de30a2177c0071739086e7a28dbf02ea3eea090c6bb0aae1f72057c1210ad501fe03f89dd13ea086c4fb407f80fe02bc5334295852a3a941778f971f3215dc77b43318e821a5c340886c864b45a46144321a6622ea218fc00707cd0c0e2df8c2885b31c4c9414291873e0a42121c1b70485028634a80a0850b1c3c142415f9c2a057a133c6df04cd08ae25882d881431d0c050403b990a0c0c5e94039807600e4115430387ae323c17fc73110fe1f9412b8c1685f7097463d42378ce208dc43742f58e8200120fcc5ed03f10bc61ea85b485a7106c2098f388577172c2e4848d0a4a42120abcb1302ae307c512815117750ad67e18fb9096a3582155c67f04f108461088b0680bb01742d785ad14bd017600382ab0b4e165c2d685af1412289c750812300b90aae2cb85af147d0aa62dd856b117a1ee2151c67904f108de239823685330f44004429782e20f1a14ace271c4215dc6fd429180ae051a147c00707fd0a1638a8cae842308445f942798fe2120470a801684db0dd431241eb80a6045c0e4814682b70ff405381eb02b504ce38781330c75096e6028bfd0d423002005cdb100163eb2127cda31db216ea01bd201006d046e80c908d0c6a4202016c11b0059064e0c98e3e840f0bd499b87d283d70774169878c83a70df439893430a421d5a0d9d16f0fc645541be83fd02b6126c169834907e20db40ce820b20f50636201825a82fb081c6e5412189f616f2039c551029a003486f8120800b0a2c374869b217e0a2c022867d000a05f466c824f23e6043c0d981eb02fa3d1c33e80050d36181c30f828b049e47cc71881d30406043c6578cd90bea18440c687150c72216c42f87e5107a01ca0e9c1eb1e8e187c145824280e7001c8358fe9059e0afc16683e700923724807904b07460c8c433807312fa16020c6c69b1e8e181c30f818d03d6093c33e817d000a38c495381d30406025c7e241d38bce496c2dd418d8cfa093c9d0810f0b6905f634d817d021e1cfa0becf470c3e) (q (ReplayFast.packedGroup 6 0x63424e8bb8804b094c4e4872b10fe1f94953812309021a64042802502ca2e9486a825a810b094c4e4872b10fe218c06f85f5254e3c9c273868b004b2ea40c6849d176d003e00780090e52052c00384d704d23c6c95389c902461cac43f87e501aa0e542df80848013003c00481b31e1a21fc3f2802522de1b9c5da402580123c3443f81b303ea002409183e10fea00941fb8b471866333c798819d015e0772012cbf515ba009452941f58012478c65b81f5001218820fac1b306ce126c134800910922fd20f7c7471c5906ce1ed8009174506b684382010b7502a68b4916f04d202a207cc0f90365063679492a68293169c01d413d996201e459b4139999e1a84669410f998a0eac66340958d3a029c278846b0a1900ee04a85a903de00ea07cc123021d00ee04a83e31892001c5c38bd318fa025401d88810fca200c2d88a390b4a438201dcc7d170e16fc55f803b190a2f4c07c818d182d00ee01d8637012900ee644813d007602542d48139012a31f42df8abf0e6a429201dc149182e2c9c0038b8706fa0e8c102803a829302545e98c49164e052463e85b1182e28e428a822e8293001c5c38c49012a06b464280a50b6632342cf8a3906a231ec0a48587182d06b604a88830fc616c43f7859f1472052417d8c16827304e40d6869d164e04f462481ef17a607d4646814912b107d639e92b1012907be1eb8094835b1a64642413d87c602560038b87191e04f404a8c850e6221fc4288c8b26b2118c2ca856b18f6048c7508c16827b323c17f8139800e2e1a04ac139190a0254003813d00ea0a8209ec139190a025403a8c8f0272321424e80950afa4a9c00c8123035a1fb204ac13903de0e8c01d8c8f03de1cc443f87d1000e04e4642892515de2ea4150848116ce005c09e82d701be245c134849f05f202540fd41ef82723214647800f07b62f4c24e8b86835b09a40224139991e06b4036801918f61c44398887f10c6214463e8c8b0b7e04e455f41df8e8616320edc493045a17cc299830d0a1507665ef8b3119da327a0e6c7710eea4534419400380064c9c1b140d381a62eaa064c0c91d262d7412e8b8a819330bc61593511859029600380c90e8219e40a58693014a166406286471b960dc2052c0a50cf21a4c0e680b72545073617a874123e60a8c1ff41c18382418a064c3e50cf2001c04340c5818a03242eb41c5864a2e72022c0450b6906de1038c28835b01e4593418f996e05c603c8b3c829f1a646ea40838106053a0b7c08303fd05b6041832682d3020c781416381061d420b0c0830ea9056e041874a82b3020c3c44155810646120a6c083228d051e04187868277020c3ac413181061d4a092c08322b1047e041888c80ff01fc03c85ce822b3c6c240814b0cf60c5c0af82790d7616d2080c7150201035e34a80d6821f056c400843e81f70a2c02240d983ee16d206acb9d176603ea069c32d029902a6091815a813b4d542f281eb0b75022e11e844e80af0e7c2d3814b0516015c91f82c5058e0b0434c8f1b0902021c045850f0bce08ac054818f191a28e493281ed046205d47aa408b84920e7c2f185eb011638b42b482a881170b1c1cf85e3010e244c1484089891e125463d408789021a643178279055102163148a868107021404189cd0dfa4a22042c9cd01061bf40418085083a003c04389c50d1e0a7c4e04087811602242ff8690810b02143988082810b021c042809d10fe001c43187f501a64a2406c409d90fe1fd406a89610e8a1a4c0a58c292146027206ac007060e24ea042c08701aa020c00489c1010a0454331810e822b001c49d410f90fe1fd41838c2900ea0272042c083001221fc08a89c110c602244e389c50d320f6c6c687e50fa2021408788fe810b021404482f8822b020c004887f0fca251c4da80070549043e44088fc81ab021c43f80d50792218c94487f501b3043c5d440d5800e21fc06a80d9175221fc3fa810f860e257206cc8630106022420f868f053e271206ac7f5000e034e220892a810f021c4818953000e043a043c0d30106021c3968711003225ba043c0d9071e24f404182d90fee021a069c87f0fea001c04340b987fe1cfa043c921060e254a041c08311f227642df85a9135d020e04189650172020c4c18007126a035448c808701120c1c06982610fea048c1348803087d035604180b91306021c04580850112001c49a8965060e09843fc826904e61f5442c89bd05ee274431192af1395020e05c85a907ae25a404180d51312104c043808b010a022448e895108063b747b98e470ff207343ea885905ee274c3a0934713824a244e6410f9242021c04480d304c209cc09192a712e5035604180d50b6e26bc1eb8969123a262404380850112104c4a884031dba384c3fc84fd0faa0bdc4e98741061a3d6c11083e5119d03564d7808901aa04542dd80851c7a07147cc80831312043c1109023119e0f642094115822a021c04489af131225a41f787f51006176a08ac3d7023d043e0e68087010a02244c4891d12d2100c4a883cf12760c1c13087f904e61f544e082f7131a274a06ac5bb0106021404d90a10f260b9406881ab0b461c7438f871b02da3b3c4e2810f01aa045408f8e2f0c6a391208fc98912d2100c4a841159c96395c70885771841043e0e484fb0ad5020e05383fd01061a742cc8f4b0206) (ReplayFast.packedGroup 6 0x11dc2b585af264e08a402a801f049a1a7408c827f0cca0c7a00fc59708ee16bc0078727000e15ac120801f023206141c6870a803f165c23b85af0b4e003c3938055002a001c02e824f264e19fc1238699029e021c03e808b1b960214068877b003d0156003856b00a607ac3248381049a435a026c21117e606945b1403983b22e4201bc4770ad616bc27b85bd000e07aa01ac10309ee16f2012c0a707ea1a7423b8e330aaa153c2cb856b012a17a40818135035201dc01940239d9e16e429a80e0803f025c1018d771b323e740ba8f2a801f16bc2d3800700463a1c01c805d03d600dc00f80350b2e003c1e8823f02461cc44448809110e212c3b2887f0fca16b41d184b10b761d241c085c30e7e07844328025060a01ac02f85bf009a01541108235084a05b47b181a31f3901565578a9d1d4229e2026cec90bc100e601b8e87024600d40038023045211dc0078e33003e0f443988889101221fc3f2807d009e14ec02e84df007209fc003806b00e616fc1a4827b14562ae201cc00f009e017429d80070046007c743812307a21cc4443884b10fe1f94788806b0b8616fc2658abc806f003c0038023006a0f442d68749017100d623b856b08ee1a0c0038023002a155c2cb824100a61e5401a848b06d61bc4780853d0f0a0b1418540358d06165c2d68115002a001c35d875f121203b415882d08047008c34185a708ee155c2cb800f1c66001c23d8d1d002a15ac09a81eb037213bc1c0861901a20424361803680470aac2d38477003e0f44398887f0fca008c003885d00d5008e2d38597003e1cc4443884b110a1d8c23b800f1c6616b400384b10ad617a40dc805d026a1d2430c81090e7e42940ea81cb009e16ec026853b0b86132c011401f8b5e001c00f85a70b5a11dc007856b07a2090402a823f00721c8c5d6805b042600d202dc59708ee15ac79384ef00b601a408b838101a202dc174806f0d060482037c74904061cfc7b18faf1f3a0eec1f4830280d3001c3ca8053002a013c04b820309be3f3202dd0d9035a0a7201cc007003e169c2cb8477001e38cc1e8823f0b5a01542b58241013208a401c824d00b601a402784c909be01fc03790d91b2a04dc7888339033d01fe158917502320ae40cf406f9cc6336404b843280d3001c1e8809903d6014c2dd81290c924364472405b88ee09340038597001e38cc1e885a7013215ac2ab80150d060dac02986f10252192432882968073001c00f85a70b2e11dc1e885ad00aa15ac01c8015129207ac32385ba807316b40038038803f003c2cb84771c66169c1e8801f0aae11ec34180150ad60f1409a81c90c320e0408480b7006f1044343401f8b5a169c52f8477001e38cc00385970e9215ac2f4873f1c5a048c09a81b903aa072c0558033009e0e0400f822709be0344432803704060b945d3902e808300543a44039918e00d62d685a708ee15ac091823b008216b401c8035100620ec48040358b5a1f941ca81bf0689003e00385ad0d321a7434a85a7001e3a1c09185af14be4c9c1e8801f00b62bd45ce8ba917562dec2fc85bf044220ec542880310c62e9c5b8811d0d1a336434f872305620abc01a405b87a200dc52f403984e6146c4804037824600dc8b787e5100600e466d8cbb169a33f463840398a9a2d5201bcc3f1852303c589835104e6145c515401f97422d146688cb518ce0d44110836d1861003e23b856b02460f4401c82b11a261c8c39888870eca007c34e85a70d2a1a6400383a309624c9c2d783f300ba089c00782d100b60ebc4d381e900fe24240bf8f9b1f2a00dc714405b80b60abc274400f8d2a11dc00740398d3a001c34c806907a200e2034c69d0b4e1a5434c800708ee165c1e8804c803f0f4400f86950d3a169c2cb8677000e1a6423b804d007300e45d48b491682086458740398962165c34c869d0d2a169c39888850ec6008c5a58b47031e17fc68c804700921cc44448809110e1d9443f8863074611dc25881070ad60174091822114564d940bf803901ca04ca011cb1b01fa2c7458c8b1f0bee22dc68c87770a8a008a026c73110fa21fc03c80f5009a31845bc8c630bfe39c4605404d80f203d43988889101222143b1887d10fe0134034813d109a331a034c5ff00d22eac7388c2e809b01e43988889101222143b18ccb109a32ca00fc6770d2a1a642d6800719b201bc1e8804d003e02b45d4851d175502b61be80ad040a3332056c37d0a3a33e4668401f8d2a30ec61f86a1003d0136633804d18e101be34e85ad16a901365bd8cf906fa303a00fc6990b4e01a40658871003e08842d78a5e803f32d40cc8b9c801f165c1e880ad001e15ac2d38865012e064402680bd000e0af4689801f08f2475479a400f816201f434e85a70d320f440378731110e1d9443f87e50962138426884e3033601742b5812302fe01fc3e1806b057a177c00740b1815a1ca41e8859700de1cc4443876510fe1f9425880b10d3a140c2d3875f0f8616bc16782bd09a2017400780d302460362069cdaf00d502c62d3879c815b1ca41e8859700de1cc444387650e7a169c03e819b00ba0364012c12303aa3b240bf400fa1024064838908d015a3fb2004c025001e001c0048085a54e048c240869904d23c6c4e4872b10fe22143f2876301a60e545d480b11749009600480130012003c00380251756)))) (q (q (ReplayFast.packedGroup 6 0x2048b788c11372069c675403980aa120c02f8015000600242388479004f1c2c08582af0356008a00ac049003230cc02f8063002a000c004873100aa120c238932708f21c2c2fa887f10c61fd416b869109ce16f40ce928b009d005601e80490032001c00a8c57173a2cd40e98c28802b00540248019168e012401c4015809200f400c8b0b07fa383403180150b86015423884830092000c0048731110e212c4428763007600640138c2f01660cdc615820b05b60abc95b4027814e1a741fe802f0006002402a848308e211e402f836b0936009c08181ab09d5018e0248019199d0056031805f00aa120c024873110fe1fd400380190b7600540ce8259022219340248019186616e499380030012166c02f8055090611c423c870b0bea005412c811109ce16ec0ce804900321cc443f886300d200f402480190e622224404887f0fea1f940038c63175232cc5a08a4f22d24a2c1768a2a80d31a4416b8b4680cb3b8c17b4063800615b4032405f80d2017c05080190092000c00487230e4a00ec34f806280d3000c004872500c1019600480618e520bc202fc00300121c9402a8471037a1c8c0248731111220241d1803b007a00643948685012e017402f9085077a0ee41df85692036418c7aa8ee7065e04140f88061011212446268c9d1476433409240618006002439180490032332202fc139021d017600183d5001101562b581230092006402793431865013e024800700322e8a026c049003230ca024c013008f0b1c13c40438032334a020c0070fea1f9400c85bf173a30a4035825703761af47988b34807b0f4401b40398e6221fc3fa87e5000e00640548ba2804b07cc3854019800600ec01e806d0e6221f4868887f10c61f94428803905d6119437f826904ee00942fc935908c61f6c02080190ad608744be812309ce0e4c37d837f01460184032858112ad0106012873110fe00f4428935908c61f941e0402580da1cc443f87e5007a30f48b7812310a20864012872319ad00f614c800700da1cc443f8851064209a44318ba9007217e49ac84630fb601244448809110a1d8c01e8bab16fa2a1c4918b7300b603fc5ce8019000608742b586a3172600ec27381230b5611949408a090496433410a808300e100f60038ba90e6221fc428832104d2218c01c85f926b2118c3ed836b044a0d0a01cc299000e013401e8079007206c4020806d07461cc4790887f110a22245d588510fa221543b18809212633944d4883b03ce03ac19985191e4201e42ec8b73126e05340aa814702b21f043bc8839106e151c02186b50e1e17dc02392b5096604b431e4043a6b20b5c02182f6809b01340038b7c809b3c8401ecb21000e2bdc3988889101222143b1804116a600f41aa842501d61b3a01ec0410e6221fc3fa888910122c541be805d009a1f948b7804f10a2015437f827704de246c5a9805b026222143b1886302c6017c034803d0d92144c6948b4e807b01042ec803d0e6221fc3f28b1522de013c48d86ff04ee09bc428805502761f3c0b087ad16a61fd40d886a3258e068494540698d9605bc367405f80b6246c1be805d02c604ec3e7815b101a0fac16f9359036a11a202ec4070846078c1f6405b869a101202ac4650291013e093835a804b4c9c2b58d1700f6118c23c80250c29013658a806d0e6221fc3f28851000e2cf448f8af70b7e45bc10c8a7502462d2c68b856b0f7a05142744041808200f42ec807914ea01042df803c808305ec34a8007008201e40cc855b175204bc34f80a08083001c06d817b15ee214402084630ad6048c9a18b1480834d644b5403d82e200e6398803d007209cc53a8b1510fe1f941ae916e807b001c398887f10a2023c003873110fe218c2318ba9043a139c5b9857315ed00e60038112806f000c0044035800616d2011d2bb004500962fa870a804702bc0eb40159b720b52001c5ad0005003e5d6837d1885000e00185a708ee15ac2d7800f0b2e008c0128557002a19cc01b90d701260c7a012c023000619b42d3800f004a00d411d8007118e06bc1a2854d027d00d60368621031d009600785a70046000c33684770b2e0094036856b0246001c0e640258b2e11dc2d785a7004600d402e8197004900de94d8380806b00f41464025801e16bc34e831f07ea426c001843d004a013c01383190992137c0284025801e16bc2d3831f07ea426c21e800308ee15ac2cb8037000e07ac1c0867710ca07b467040238b4e11dc01180a70f2200940208e2c804711dc2b58143000619b4091800f003e01b401c8730803f310c5d68cd516aa153466f400388ee15ac09185a700ba003c2cb85af049e001c3938023003e0aac001803703d6029c0e781d50b7616f41c083f30a62421c27e80b70b461cfc01a8411061500d6133831f009a10f401a404d8e5e01b401cc87f0fca20cc5d1403599b2080c01c804d02a23c1c79d8f2b1de23c640748f328007007c1558597001e1c9c02e800704ce11dc2b581230b4e16bc1279327002a01541f985a3063e0fdc01a81030eb614240ce81c30352139c27783630006100402d81570c8a2eb202dc72f00da21fc43e87f510c61fbc064403587ee11dc2b581350bd2169c99385970a9e138426f80350352372c1b185b905a213c412f803280ab007c2d384770f22009404f401f8b2e003c39380070b4e) (ReplayFast.packedGroup 6 0x32015c3a9005900360069070802300440154001806e000202bc011050d0156198800080a70044610404f80220b0a024c0111ed5011e0088f6c808b00446a9404380223da201fc0111d9100f60088d4c80771ccc00040358022104a018c011047d00b60088b7c804f1cdc00040218e6a000200ec00107ae0f94228401980021cdc0264017800216c40008011002e00642318013192e292c1eb868117d6201c0a882d2803300040038b9d002e00bc07380010022292c0098c97014a32dc3a08c5f005a054459e80f70d2e42945694017800e00440008cc1002e32dc62f8b9d135616c45258019167a09cc06683510332200c43890cd10761084849820f066600840b4815510861de400e88d1007e02d200ec5f70bf21ad200cc001004e0ff434e87350e7d005e0138b9d198226c42408017003a01d459e80190c5632f413481b6803b004462f89b106a2007459e402795a600bc0088001004e004c76486dd025616fc64b80310fd61d940bc815101cd00c6095806a805f16c400040298b520002013c0010b520d0200fc3d70001006633e800080230f8c0004009801236f40148dc6801b420400c8dd28013004400a9068800b004c0044001800a0124002803d00020e3c00f4001804e00bc000837d01f209a4006402f806200ec1f08035002716640028599000e004c017801e801b4d3c00640138086011c2cc80130009010e2cc80048077001c2d4874700760fdc0f791f3003d01067e48fc3002a358201dc5a9000900e627980e0806f16c4855402b995231b452b8cb90a2a30da014c4b30075008629f803a803312d401d4015896e00ea008c4b90075003e2a0803a8013029408a40058022001401b80070032002434a92a1000a19d4136862506d60ffa004c029003200e40228003007600540108007004e1844006800f001204ac8b7934f003e1fa43f187eb0fca09dc13791e3108e1d8c8aa8765100600c423281b5042a00ac866808302f100e62d58018806f3c6c00040158b2a0062002c0190b2a000c01d804f008600640028001002a1a542ad92a1006e008401c869f020200f600380088073033c1474015800600140c08041007a025c0294005809e010c00c814b000a120401c80150ad600f400681230bfe001c0b58baa809f010c00c8595050a000c0c085d10082013c014803d012e0014029c6852109013e006869d0086052c3a1855b0dd60004376869f0db6088c112885a800b1a6400c80030902165478d804302ce16ac0228007009e0b1c31692a70bea003435082bf059a0b3c002824300a614ec2f18edf0de9014e34c84810c5a17d495380030076165428790c9031603c403380531162139c1918ee1085e1bd4149821b0a7e047c2598dc8800b12040038019013a0012027c4810d3218bc02b92a6809b0ad401d4019803216fc00840018002335200fc001003d003e000800e808b000452f404380023362020c00101dd00f60008202807300045a8403780022d52018c00118ed00a60008ce0804f00046214021800232ba00cc001198500560008c3e80230004576400d8002337a004cbad0003004400082450019000600a800700020044004803d03bd005600c801504d2000400480070e6221fc3f283f3038a158c38685bf085229fa00ac73110fe1f9400886930cf6387c1348009007a001c0018f1b0902057c9538e31007608fc09182c5056a0e542d04011801200f4000800707fe1ca40068e150d32120414191f305e615ac17e87490ad6001c04e400d801a0064398887f001200040208adc801b00642ca85ab1a46009a000c003001200dc0108015006200042f282390006002401b802100220a2c00a80310002179439d869d00720b1c1608625058a00ec0ca800d0b7213ec1648318801b0b1c15b80190cc200a2000c0370022002400a869d0072000c010828b00620b1484d831101ba143c2858569001a17cc001803b003200242db800115b900e60088003001200dc0108015000600c42f18009000e09ac15440158b560052014c0f5004f00640048007004d004601b800300ba001c0048011003200846508711004f171456e4023832615aa00ac0370012000c0108060802300dc00480030042001c39480fb000a1204953809d0089002600883fd0d3a029c004847f05820c6a004c01100be38b47308003001201542418471012211e400a8011021a029c1fe802f00be0344156833f078e17bc0ae4011802a017c02a84710906000c004802908f216ac01182e701360b9487c826501a20f1c9ad801080470134024873110fe1f9400380190046048c8b78ba28047000c00c8049002a01342d585950072034402a847100120ab4241802908f2017c398887f0fea001c013802301e606741e384011d262e8a01cc003001201542418471005211e4026801500be1cc443f87e50072013c8b4826900861c2c00a80030012012402a848308e200a423c805f004e183a021c7430d2a074405080b71b16076a01cc04900322d1c024804300520134024873110fe218c01e801900b2318c08e803918c10166024873111122024442876310fe1fd43f287d1000e006402d8ce5212620ec28c8ccf174626fc16b8f3104e20192014c04d002a0154241804900061cc4444880910fe1f9401e8007003200a4048808d0176031c4ba892d121e16ac999805906ee)) (q (ReplayFast.packedGroup 4 0x952005c013002e17640048029004e00ec003852b02a6191c011804d0ad603841718dcb018a05f401780350016004c00b85d9006a003409a81410066097c5cd80b703820044509400d8bb200fa004c02f002e1764009800d0c8e09f4009803b001a005c2ec8015005e061c3238027006a00240208569001e01142ef905e802b001c0f29226801f00542b5400d805e009c007802d001a011400d80090ad2007600e8172803700bc007802d001a01140098053004e00ec5cd801700420624165804b00360af4330829b00ae0094011926500a2013c02a8217052a010a006c631005e009c00b8035008e0b2c02582c5057a003202bc01b08ea030405f80c301ae1afa023c047008100b60098238802b11d40b9400f8076004c003800f03ca12aa007c02f004e005c01a8013005a15ac0078041008e015c02280151b8605dc76840158bba00540bb8dc4808f417c2ee9060801f004c0178027002e00d40c482cb001e11d2016c013005e009c00b8035030615a401682cb0046003e162804b057a03040618d5f0d7e003c0e0800c801f014c0238057008a046c7a68151001e301201cc52902a500de00984c320b600a48308577003a3ce2014c52b0071005e0148003002d00b62728008802b346c00a8ed4801b3fdc7248fdd041a40ca004c0270012) (q (ReplayFast.packedGroup 2 0xbc01380170bb200d40228037147d00160028009005e004c00380170bb2002c01f40078076001c01c8018801700842dd85b90ad6072c6a04005801200bc01d80270026001c00b85d9004205f40628647216214ac002815301c200a4171856b00460134005802b008a012410b804f026a38b4159804304e6) (ReplayFast.packedGroup 1 0xf8001002e17640178031002600f46a580210b7616e40e181c7260a15aa000c0030012001400080e30ad5001601380050ad2007400480050026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34227 : (runProg 6 (evenMask 217) (s34227,get4 s34227 0) p34227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4669 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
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
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h84 h92 h93 h102 h106 h108 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s34227 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3614,Z7609,(R u1 Z4 1)⟩,⟨(R u71 Z745 71),(R Z4785 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1553,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1553,Z1553⟩,⟨(R u57 Z2521 57),Z6905,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z189,Z3860,(R Z7825 u52 52),Z189⟩,⟨(R u84 Z892 84),Z4947,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5695,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u84 Z2710 84),Z7069,(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨Z386,(R Z4198 u93 93),Z386,Z386⟩,⟨Z1107,Z5216,Z1107,Z1107⟩,⟨(R u102 Z1963 102),Z6730,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u57 Z2947 57),Z7197,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z573,Z4462,Z573,Z573⟩,⟨(R u57 Z1248 57),Z5357,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2213 u44 44),Z6811,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3384,Z7402,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3656,Z7653,(R u65 Z23 65)⟩,⟨Z777,(R Z4821 u93 93),Z777,Z777⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5558 u63 63) u93 93) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2598,Z6939,Z2598,Z2598⟩⟩,⟨⟨(R u102 Z289 102),Z3951,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z938 u20 20),(R Z4970 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1794,(R (R Z5806 u63 63) u127 127),Z1794,Z1794⟩,⟨Z2826,Z7100,Z2826,Z2826⟩⟩,⟨⟨(R Z436 u105 105),Z4263,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u7 Z1132 7),(R (R Z5246 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1995 7),Z6749,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3058 121),Z7224,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4618 u63 63) u127 127),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1339 u122 122),Z5406,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u108 Z2275 108),Z6834,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3434,Z7437,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3750,Z7711,(R u1 Z41 1)⟩,⟨Z808,Z4883,Z808,Z808⟩,⟨Z1652,(R (R (R Z5585 u63 63) u93 93) u127 127),Z1652,Z1652⟩,⟨Z2642,Z6989,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z321 71),Z4028,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z5023,(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5851 u63 63) u127 127),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R Z2876 u127 127),(R Z7143 u52 52),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u106 Z484 106),Z4341,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R u71 Z1171 71),(R Z5299 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2047,Z6772,Z2047,Z2047⟩,⟨(R u126 Z3301 126),Z7269,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u46 Z667 46),(R (R Z4691 u63 63) u127 127),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1378,Z5436,Z1378,Z1378⟩,⟨(R u46 (R (R (R Z2370 u38 38) u42 42) u45 45) 46),Z6863,(R u46 (R (R (R Z2370 u38 38) u42 42) u45 45) 46),(R u46 (R (R (R Z2370 u38 38) u42 42) u45 45) 46)⟩,⟨Z3501,Z7471,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3801,(R Z7794 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z853 65),Z4921,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1706 u105 105),Z5638,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2662,Z7038,Z2662,Z2662⟩⟩,⟨⟨(R u7 Z338 7),Z4074,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1070 u93 93),(R (R Z5050 u63 63) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u108 Z1862 108),(R (R Z5872 u63 63) u127 127),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2916,(R Z7165 u52 52),Z2916,Z2916⟩⟩,⟨⟨Z535,(R Z4411 u93 93),Z535,Z535⟩,⟨Z1212,Z5324,Z1212,Z1212⟩,⟨Z2081,(R Z6791 u52 52),Z2081,Z2081⟩,⟨Z3333,Z7302,Z3333,Z3333⟩⟩,⟨⟨Z705,Z4736,Z705,Z705⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5480 u63 63) u127 127),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6886,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3550,Z7539,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3619,Z7613,(R u1 Z11 1)⟩,⟨(R u71 Z751 71),(R (R Z4798 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1558,(R Z5509 u93 93),Z1558,Z1558⟩,⟨(R u121 Z2542 121),Z6911,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3864,(R Z7835 u52 52),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z902 84),(R Z4952 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1767,(R (R Z5701 u63 63) u127 127),Z1767,Z1767⟩,⟨Z2735,Z7075,Z2735,Z2735⟩⟩,⟨⟨(R u1 Z395 1),Z4226,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1113,(R (R Z5221 u63 63) u127 127),Z1113,Z1113⟩,⟨(R (R u102 Z1972 102) u110 110),Z6734,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u121 Z2962 121),Z7202,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u108 Z581 108),(R (R Z4467 u63 63) u127 127),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u121 Z1276 121),Z5383,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2222 108),(R Z6816 u52 52),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3390,(R Z7409 u52 52),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3665,(R Z7665 u52 52),(R u65 Z29 65)⟩,⟨Z783,Z4831,Z783,Z783⟩,⟨Z1635,(R (R (R Z5571 u63 63) u93 93) u127 127),Z1635,Z1635⟩,⟨(R Z2608 u122 122),(R Z6944 u52 52),(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨Z294,Z3967,Z294,Z294⟩,⟨Z943,(R Z4976 u93 93),Z943,Z943⟩,⟨Z1814,(R (R Z5810 u63 63) u127 127),Z1814,Z1814⟩,⟨Z2832,Z7106,Z2832,Z2832⟩⟩,⟨⟨Z446,Z4286,Z446,Z446⟩,⟨(R u7 Z1141 7),Z5278,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2010 71),Z6753,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3071,Z7231,Z3071,Z3071⟩⟩,⟨⟨(R u109 Z629 109),Z4666,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1361,(R (R (R Z5414 u63 63) u117 117) u127 127),Z1361,Z1361⟩,⟨(R u108 (R u106 Z2280 106) 108),Z6848,(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨Z3443,Z7454,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R Z7716 u52 52),(R u1 Z45 1)⟩,⟨(R u1 Z814 1),Z4887,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),(R (R Z5597 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2646,(R Z7007 u52 52),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z326 71),Z4040,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1012 84),(R (R Z5028 u63 63) u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u108 Z1849 108),(R (R Z5856 u63 63) u127 127),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7149,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z496,Z4358,Z496,Z496⟩,⟨Z1182,(R Z5303 u117 117),Z1182,Z1182⟩,⟨(R Z2053 u38 38),(R Z6777 u52 52),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R Z3315 u127 127),Z7273,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z683,(R Z4714 u117 117),Z683,Z683⟩,⟨(R u92 Z1421 92),Z5440,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R (R Z2424 u45 45) u63 63),Z6868,(R (R Z2424 u45 45) u63 63),(R (R Z2424 u45 45) u63 63)⟩,⟨Z3517,(R Z7481 u52 52),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,(R Z7801 u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨Z864,Z4928,Z864,Z864⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5642 u63 63) u127 127),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2693,Z7042,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z342 7),Z4099,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5054,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R Z1893 u38 38) u45 45),Z6716,(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨Z2923,Z7173,Z2923,Z2923⟩⟩,⟨⟨Z543,(R (R (R Z4419 u63 63) u93 93) u127 127),Z543,Z543⟩,⟨(R u84 Z1220 84),(R Z5333 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6795,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3341,Z7325,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z714 7),Z4746,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1461,Z5491,Z1461,Z1461⟩,⟨Z2489,Z6890,Z2489,Z2489⟩,⟨Z3568,Z7551,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3639,Z7618,(R u1 Z15 1)⟩,⟨Z765,Z4807,Z765,Z765⟩,⟨(R Z1600 u93 93),(R (R (R Z5520 u63 63) u93 93) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2560,Z6916,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3881,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z906 84),Z4959,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1773,Z5796,Z1773,Z1773⟩,⟨(R (R Z2744 u54 54) u61 61),Z7081,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z402 1),Z4234,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1121,(R Z5232 u93 93),Z1121,Z1121⟩,⟨Z1977,Z6740,Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z7208,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u92 Z586 92),Z4494,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5388,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2233,Z6822,Z2233,Z2233⟩,⟨Z3417,Z7418,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3689,Z7698,(R u65 Z33 65)⟩,⟨Z797,Z4835,Z797,Z797⟩,⟨Z1640,(R Z5575 u93 93),Z1640,Z1640⟩,⟨Z2613,Z6963,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z310 7),Z3986,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z952 84),Z4984,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1818,Z5838,Z1818,Z1818⟩,⟨(R Z2849 u63 63),Z7120,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R Z465 u42 42),Z4302,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u7 Z1148 7),Z5283,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2018 71),Z6758,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7243,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z652,(R (R Z4672 u63 63) u127 127),Z652,Z652⟩,⟨(R u92 Z1368 92),(R Z5419 u93 93),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z6854 u52 52),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3470,Z7461,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3776,(R Z7725 u52 52),(R u65 Z65 65)⟩,⟨(R u1 Z825 1),Z4891,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1674 1),(R Z5621 u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2652,Z7017,Z2652,Z2652⟩⟩,⟨⟨(R u71 Z330 71),Z4054,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1019 84),Z5040,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u108 Z1853 108),Z5860,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2905,Z7153,Z2905,Z2905⟩⟩,⟨⟨Z503,(R (R Z4367 u63 63) u127 127),Z503,Z503⟩,⟨Z1197,Z5310,Z1197,Z1197⟩,⟨(R u102 Z2058 102),Z6781,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z3320,(R Z7285 u52 52),Z3320,Z3320⟩⟩,⟨⟨Z690,Z4723,Z690,Z690⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5450 u117 117),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u109 Z2429 109),Z6875,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3528,Z7494,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z156,Z3827,(R Z7810 u52 52),Z156⟩,⟨Z881,Z4934,Z881,Z881⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5648 u117 117),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2697,Z7048,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z362 71),Z4112,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1082,Z5202,Z1082,Z1082⟩,⟨(R u109 (R u102 Z1902 102) 109),Z6720,(R u109 (R u102 Z1902 102) 109),(R u109 (R u102 Z1902 102) 109)⟩,⟨Z2927,Z7187,Z2927,Z2927⟩⟩,⟨⟨Z547,Z4442,Z547,Z547⟩,⟨Z1224,(R Z5338 u93 93),Z1224,Z1224⟩,⟨Z2202,Z6801,Z2202,Z2202⟩,⟨Z3355,(R Z7351 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u7 Z722 7),Z4768,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5496,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2500,Z6895,Z2500,Z2500⟩,⟨Z3579,Z7580,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R Z7625 u52 52),(R u65 Z19 65)⟩,⟨Z773,(R (R Z4812 u63 63) u127 127),Z773,Z773⟩,⟨(R Z1604 u127 127),(R Z5552 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6932,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R Z269 u38 38),Z3923,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z917,Z4963,Z917,Z917⟩,⟨Z1788,Z5802,Z1788,Z1788⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7090,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4247,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1126,Z5241,Z1126,Z1126⟩,⟨(R u7 Z1987 7),Z6745,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3034 57),Z7214,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u108 (R u92 Z591 92) 108),Z4598,(R u108 (R u92 Z591 92) 108),(R u108 (R u92 Z591 92) 108)⟩,⟨(R u92 Z1316 92),Z5400,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u108 (R u106 Z2271 106) 108),Z6828,(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨Z3427,Z7431,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3706,Z7706,(R u1 Z37 1)⟩,⟨Z804,(R (R Z4848 u63 63) u127 127),Z804,Z804⟩,⟨Z1646,(R (R Z5581 u93 93) u117 117),Z1646,Z1646⟩,⟨(R Z2634 u52 52),(R Z6969 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z317 7),Z4002,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z4988,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1831,(R (R Z5846 u63 63) u127 127),Z1831,Z1831⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7126 u52 52),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z478,(R (R Z4310 u63 63) u127 127),Z478,Z478⟩,⟨(R u71 Z1163 71),(R Z5294 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2023 71),Z6763,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3201 126),(R Z7263 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z657,Z4684,Z657,Z657⟩,⟨(R u92 Z1374 92),(R Z5428 u93 93),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z6858,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,⟨Z3491,(R Z7466 u52 52),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3784,Z7777,(R u65 Z71 65)⟩,⟨(R u65 Z845 65),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1695 65),Z5633,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2658,Z7028,Z2658,Z2658⟩⟩,⟨⟨Z334,Z4063,Z334,Z334⟩,⟨Z1038,Z5044,Z1038,Z1038⟩,⟨(R u108 Z1858 108),(R (R Z5868 u63 63) u127 127),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2910,Z7158,Z2910,Z2910⟩⟩,⟨⟨Z515,(R Z4399 u93 93),Z515,Z515⟩,⟨(R Z1205 u20 20),Z5318,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u102 Z2069 102),Z6786,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨Z3325,Z7294,Z3325,Z3325⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z4731 u63 63) u127 127),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u92 Z1430 92),Z5476,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2454,Z6882,Z2454,Z2454⟩,⟨Z3545,Z7517,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3835,Z7818,(R Z164 u20 20)⟩,⟨(R Z885 u20 20),Z4939,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u102 Z1750 102),Z5675,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2703,Z7057,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4119 u63 63) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5208 u93 93),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u102 Z1956 102),Z6725,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u57 Z2939 57),Z7191,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4450,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1235,Z5346,Z1235,Z1235⟩,⟨Z2208,Z6806,Z2208,Z2208⟩,⟨Z3373,Z7378,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z736 71),Z4778,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1544 126),Z5500,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2512 57),Z6900,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,Z7604,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3615,(R Z7610 u52 52),(R u1 Z5 1)⟩,⟨(R u71 Z746 71),Z4792,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1554,Z5506,Z1554,Z1554⟩,⟨(R u57 Z2524 57),Z6906,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨Z194,Z3861,(R Z7830 u52 52),Z194⟩,⟨(R u84 Z894 84),Z4949,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5696,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u84 Z2711 84),Z7070,(R u84 Z2711 84),(R u84 Z2711 84)⟩⟩,⟨⟨Z387,Z4203,Z387,Z387⟩,⟨Z1109,Z5217,Z1109,Z1109⟩,⟨(R u102 Z1966 102),Z6731,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7199,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u92 Z575 92),Z4463,(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u121 Z1265 121),Z5358,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2214 u44 44),Z6812,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3385,Z7403,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3658,Z7657,(R u65 Z25 65)⟩,⟨Z779,(R (R Z4822 u93 93) u117 117),Z779,Z779⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5566 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2602,Z6940,Z2602,Z2602⟩⟩,⟨⟨(R u102 Z291 102),Z3955,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z940 u20 20),(R Z4973 u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1799,(R Z5807 u117 117),Z1799,Z1799⟩,⟨Z2828,Z7101,Z2828,Z2828⟩⟩,⟨⟨Z440,Z4266,Z440,Z440⟩,⟨(R u7 Z1135 7),Z5252,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1996 7),Z6750,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),(R Z7225 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z623 u45 45),Z4650,(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1341,(R (R Z5407 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u108 Z2276 108),Z6836,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3437,Z7439,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3754,Z7712,(R u1 Z42 1)⟩,⟨Z809,Z4884,Z809,Z809⟩,⟨Z1656,(R (R (R Z5586 u63 63) u93 93) u127 127),Z1656,Z1656⟩,⟨Z2643,(R Z6990 u52 52),Z2643,Z2643⟩⟩,⟨⟨(R u71 Z322 71),Z4030,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1009 84),Z5024,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1845,(R (R Z5852 u63 63) u127 127),Z1845,Z1845⟩,⟨(R (R Z2877 u117 117) u127 127),Z7145,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u106 Z485 106),Z4342,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u71 Z1172 71),Z5300,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2048,Z6773,Z2048,Z2048⟩,⟨(R u126 Z3304 126),(R Z7270 u52 52),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z679,Z4702,Z679,Z679⟩,⟨Z1384,Z5437,Z1384,Z1384⟩,⟨Z2401,Z6864,Z2401,Z2401⟩,⟨Z3503,(R Z7472 u52 52),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3803,(R Z7796 u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z854 65),Z4922,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,(R Z5639 u117 117),Z1712,Z1712⟩,⟨Z2663,Z7039,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z339 7),Z4086,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1072 u117 117),(R Z5051 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u108 Z1864 108),Z6713,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2920,Z7166,Z2920,Z2920⟩⟩,⟨⟨Z538,(R Z4412 u93 93),Z538,Z538⟩,⟨(R u84 Z1213 84),Z5325,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 Z2097 57),Z6792,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3335,Z7306,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z707 7),(R Z4737 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5488,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u108 Z2485 108),Z6887,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3563,Z7541,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z7615,(R u1 Z12 1)⟩,⟨Z758,(R Z4799 u93 93),Z758,Z758⟩,⟨Z1559,(R Z5515 u93 93),Z1559,Z1559⟩,⟨(R u121 Z2547 121),Z6912,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3866,(R Z7846 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z903 84),Z4953,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1768,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1768,Z1768⟩,⟨(R (R Z2740 u54 54) u61 61),Z7076,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z396 1),Z4230,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1116,(R Z5229 u93 93),Z1116,Z1116⟩,⟨(R (R u102 Z1974 102) u110 110),Z6735,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),Z7203,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u108 (R u92 Z582 92) 108),Z4478,(R u108 (R u92 Z582 92) 108),(R u108 (R u92 Z582 92) 108)⟩,⟨(R u121 Z1277 121),Z5384,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2223 108),Z6817,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3412,Z7412,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3666,(R Z7671 u52 52),(R u65 Z30 65)⟩,⟨Z787,Z4832,Z787,Z787⟩,⟨(R u92 Z1637 92),(R Z5572 u93 93),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R Z2610 u122 122),Z6954,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z3971 u63 63) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z947 84),(R Z4977 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1815,(R (R (R Z5813 u63 63) u117 117) u127 127),Z1815,Z1815⟩,⟨Z2837,Z7107,Z2837,Z2837⟩⟩,⟨⟨Z452,Z4291,Z452,Z452⟩,⟨(R u7 Z1143 7),Z5279,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2012 71),Z6755,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7237,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z4669 u63 63) u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1363 u28 28),(R (R Z5416 u63 63) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 (R u106 Z2281 106) 108),Z6849,(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3445,Z7456,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,Z7717,(R u65 Z62 65)⟩,⟨(R u1 Z817 1),(R (R Z4888 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1668 1),Z5618,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2647,Z7008,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z327 71),Z4042,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u92 (R u84 Z1013 84) 92),Z5036,(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1850,(R Z5857 u117 117),Z1850,Z1850⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7150 u52 52),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z497,Z4360,Z497,Z497⟩,⟨Z1184,(R (R Z5306 u63 63) u127 127),Z1184,Z1184⟩,⟨(R Z2054 u38 38),Z6778,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3317,Z7275,Z3317,Z3317⟩⟩,⟨⟨Z684,(R Z4715 u117 117),Z684,Z684⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5442 u63 63) u127 127),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R (R Z2425 u45 45) u63 63),Z6869,(R (R Z2425 u45 45) u63 63),(R (R Z2425 u45 45) u63 63)⟩,⟨Z3519,(R Z7486 u52 52),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,Z7802,(R u71 (R u65 Z126 65) 71)⟩,⟨Z869,Z4930,Z869,Z869⟩,⟨(R u102 Z1739 102),(R Z5643 u117 117),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2694,Z7045,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z343 7),Z4102,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1076,(R (R Z5055 u63 63) u127 127),Z1076,Z1076⟩,⟨(R (R Z1895 u38 38) u45 45),Z6717,(R (R Z1895 u38 38) u45 45),(R (R Z1895 u38 38) u45 45)⟩,⟨Z2924,Z7180,Z2924,Z2924⟩⟩,⟨⟨Z544,Z4422,Z544,Z544⟩,⟨(R u84 Z1221 84),(R Z5334 u93 93),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z6798,(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,⟨Z3351,Z7336,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z716 7),(R Z4747 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5493 u63 63) u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u108 Z2497 108),Z6892,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3569,Z7558,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3642,(R Z7621 u52 52),(R u1 Z16 1)⟩,⟨Z769,Z4808,Z769,Z769⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5525 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2570,Z6923,Z2570,Z2570⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3895,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z907,Z4960,Z907,Z907⟩,⟨Z1779,(R Z5798 u117 117),Z1779,Z1779⟩,⟨(R u126 Z2809 126),Z7082,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4238 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1123,(R Z5233 u93 93),Z1123,Z1123⟩,⟨(R u7 Z1981 7),Z6741,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),Z7210,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u108 Z587 108),Z4506,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5389 u63 63) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2241 u105 105),Z6824,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3422,Z7420,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3690,(R Z7703 u52 52),(R u65 Z34 65)⟩,⟨Z798,Z4836,Z798,Z798⟩,⟨Z1642,(R (R (R Z5576 u63 63) u93 93) u127 127),Z1642,Z1642⟩,⟨Z2629,Z6964,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z314 7),Z3990,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z958,Z4985,Z958,Z958⟩,⟨Z1819,(R Z5839 u117 117),Z1819,Z1819⟩,⟨(R Z2850 u63 63),Z7121,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u106 Z470 106),Z4306,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u7 Z1149 7),(R (R Z5284 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2019 71),Z6759,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u108 (R u92 Z3107 92) 108),Z7247,(R u108 (R u92 Z3107 92) 108),(R u108 (R u92 Z3107 92) 108)⟩⟩,⟨⟨Z653,Z4674,Z653,Z653⟩,⟨(R u92 Z1370 92),(R Z5424 u93 93),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u108 Z2287 108),Z6855,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3471,Z7462,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,Z7769,(R u65 Z66 65)⟩,⟨(R u1 Z827 1),(R (R Z4893 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u1 Z1675 1),Z5622,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2655,Z7019,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z331 71),Z4058,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1023,(R (R Z5041 u63 63) u127 127),Z1023,Z1023⟩,⟨Z1854,(R (R Z5861 u63 63) u127 127),Z1854,Z1854⟩,⟨Z2907,Z7155,Z2907,Z2907⟩⟩,⟨⟨Z509,(R Z4371 u93 93),Z509,Z509⟩,⟨Z1198,(R (R Z5311 u63 63) u127 127),Z1198,Z1198⟩,⟨(R u102 Z2059 102),Z6782,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z3321,(R Z7290 u52 52),Z3321,Z3321⟩⟩,⟨⟨Z692,(R (R Z4727 u63 63) u127 127),Z692,Z692⟩,⟨(R u92 Z1426 92),(R (R Z5453 u63 63) u127 127),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u109 Z2438 109),(R Z6876 u52 52),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3530,Z7505,Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z159,Z3829,Z7811,Z159⟩,⟨Z882,Z4935,Z882,Z882⟩,⟨(R u102 Z1744 102),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2698,Z7050,Z2698,Z2698⟩⟩,⟨⟨(R u71 Z363 71),Z4114,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1088,Z5205,Z1088,Z1088⟩,⟨(R u102 Z1951 102),Z6722,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2928,Z7188,Z2928,Z2928⟩⟩,⟨⟨Z548,Z4447,Z548,Z548⟩,⟨(R u84 Z1225 84),(R (R (R Z5339 u63 63) u93 93) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2204,Z6803,Z2204,Z2204⟩,⟨Z3357,Z7364,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z723 7),Z4769,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1539 126),Z5497,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2504 u110 110),Z6896,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3589,Z7581,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R Z7632 u52 52),(R u65 Z20 65)⟩,⟨Z774,(R Z4814 u93 93),Z774,Z774⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5553 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6933,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R Z270 u38 38),Z3927,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z928,(R (R Z4965 u63 63) u127 127),Z928,Z928⟩,⟨Z1789,(R Z5803 u117 117),Z1789,Z1789⟩,⟨(R u126 Z2816 126),Z7095,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4249 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1127,Z5242,Z1127,Z1127⟩,⟨(R u7 Z1990 7),(R Z6746 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),Z7219,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u108 (R u92 Z592 92) 108),Z4602,(R u108 (R u92 Z592 92) 108),(R u108 (R u92 Z592 92) 108)⟩,⟨(R u92 Z1317 92),Z5401,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u108 (R u106 Z2272 106) 108),Z6831,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3428,(R Z7432 u52 52),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,Z7707,(R u1 Z38 1)⟩,⟨Z805,Z4870,Z805,Z805⟩,⟨(R u92 Z1649 92),(R (R Z5582 u93 93) u117 117),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R Z2635 u52 52),Z6970,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 Z318 71),Z4014,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1003 84),Z4989,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5848 u117 117),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7127,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u106 Z479 106),(R (R Z4311 u63 63) u127 127),(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R u71 Z1165 71),Z5296,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2030,Z6764,Z2030,Z2030⟩,⟨(R u126 Z3203 126),Z7264,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u46 Z659 46),Z4686,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u92 Z1375 92),(R Z5429 u93 93),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z6860,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,⟨Z3495,Z7467,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z87,Z3786,(R Z7780 u52 52),Z87⟩,⟨(R u65 Z847 65),Z4901,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1698 65),(R Z5634 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2659,(R Z7029 u52 52),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z335 7),(R Z4066 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1041,Z5045,Z1041,Z1041⟩,⟨(R u108 Z1859 108),(R Z5869 u117 117),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2911,(R Z7161 u52 52),Z2911,Z2911⟩⟩,⟨⟨Z518,(R Z4402 u93 93),Z518,Z518⟩,⟨(R Z1207 u20 20),Z5320,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u102 Z2070 102),Z6787,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨Z3326,Z7298,Z3326,Z3326⟩⟩,⟨⟨(R Z702 u110 110),(R (R Z4732 u63 63) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5477 u117 117),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u46 Z2458 46),(R Z6883 u52 52),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3546,Z7532,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3854,Z7820,(R Z166 u20 20)⟩,⟨(R Z887 u20 20),Z4940,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1751 102),(R (R Z5679 u63 63) u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u84 Z2705 84),Z7061,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u71 Z368 71),Z4190,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5209,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u102 Z1957 102),Z6726,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z2941 57),Z7193,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4457,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u57 Z1239 57),Z5350,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2209,Z6807,Z2209,Z2209⟩,⟨Z3375,(R Z7381 u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z739 71),(R Z4780 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1545 126),Z5501,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u57 Z2515 57),Z6902,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3608,Z7605,Z3608,Z3608⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3616,Z7611,(R u1 Z6 1)⟩,⟨(R u71 Z748 71),Z4794,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1555,(R (R Z5507 u63 63) u127 127),Z1555,Z1555⟩,⟨(R u121 Z2535 121),Z6909,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3862,(R Z7832 u52 52),(R u7 (R u1 Z195 1) 7)⟩,⟨Z897,Z4950,Z897,Z897⟩,⟨(R u106 Z1758 106),(R (R Z5697 u63 63) u127 127),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2713,Z7071,Z2713,Z2713⟩⟩,⟨⟨(R u1 Z389 1),Z4206,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1110,(R Z5218 u117 117),Z1110,Z1110⟩,⟨(R u102 Z1969 102),Z6732,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u121 Z2955 121),(R Z7200 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u92 Z578 92),(R (R Z4465 u63 63) u127 127),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u121 Z1270 121),Z5360,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2220 108),Z6813,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3386,Z7404,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3661,(R Z7658 u52 52),(R u65 Z26 65)⟩,⟨Z780,(R Z4824 u93 93),Z780,Z780⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5568 u93 93) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2605,Z6941,Z2605,Z2605⟩⟩,⟨⟨(R u102 Z292 102),(R Z3959 u117 117),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z941 u20 20),(R Z4974 u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1805,Z5808,Z1805,Z1805⟩,⟨Z2829,Z7102,Z2829,Z2829⟩⟩,⟨⟨Z441,Z4268,Z441,Z441⟩,⟨(R u7 Z1137 7),(R Z5254 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1997 7),Z6751,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3060 121),Z7227,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z625 u45 45),Z4654,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1355,(R (R Z5411 u63 63) u127 127),Z1355,Z1355⟩,⟨(R u108 Z2277 108),(R Z6837 u52 52),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3439,Z7441,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3756,Z7713,(R u1 Z43 1)⟩,⟨Z810,(R Z4885 u117 117),Z810,Z810⟩,⟨Z1659,Z5592,Z1659,Z1659⟩,⟨Z2644,Z7002,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z324 71),(R Z4034 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z5025 u117 117),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u108 Z1846 108),(R Z5853 u117 117),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2878,Z7146,Z2878,Z2878⟩⟩,⟨⟨(R u106 Z486 106),Z4350,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u71 Z1174 71),Z5301,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2049,Z6774,Z2049,Z2049⟩,⟨(R u126 Z3305 126),Z7271,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z680,(R (R Z4707 u63 63) u127 127),Z680,Z680⟩,⟨Z1385,Z5438,Z1385,Z1385⟩,⟨Z2408,Z6866,Z2408,Z2408⟩,⟨Z3505,Z7473,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3805,Z7798,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z856 65),(R Z4923 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1715,Z5640,Z1715,Z1715⟩,⟨Z2664,Z7040,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z340 7),Z4094,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5052 u117 117),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1867,Z6714,Z1867,Z1867⟩,⟨Z2921,(R Z7170 u52 52),Z2921,Z2921⟩⟩,⟨⟨Z540,(R Z4415 u93 93),Z540,Z540⟩,⟨(R u84 Z1215 84),(R (R Z5326 u63 63) u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 Z2099 57),Z6793,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3337,Z7313,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z710 7),Z4738,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u92 (R u84 Z1440 84) 92),Z5489,(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u108 Z2486 108),Z6888,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3564,Z7547,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,(R Z7616 u52 52),(R u1 Z13 1)⟩,⟨Z759,Z4800,Z759,Z759⟩,⟨Z1574,(R (R Z5517 u93 93) u117 117),Z1574,Z1574⟩,⟨(R u121 Z2548 121),Z6914,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3868,(R Z7848 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z904 84),Z4954,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1770,(R (R Z5706 u63 63) u127 127),Z1770,Z1770⟩,⟨(R (R Z2741 u54 54) u61 61),Z7077,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z398 1),Z4231,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1118,(R Z5230 u93 93),Z1118,Z1118⟩,⟨(R (R u102 Z1975 102) u110 110),Z6737,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z3018,Z7204,Z3018,Z3018⟩⟩,⟨⟨Z583,Z4486,Z583,Z583⟩,⟨(R Z1282 u93 93),Z5385,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2224 108),Z6818,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3413,Z7415,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3668,Z7672,(R u65 Z31 65)⟩,⟨Z788,Z4833,Z788,Z788⟩,⟨(R u92 Z1638 92),(R (R Z5573 u93 93) u117 117),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R Z2611 u122 122),Z6960,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 Z306 7),Z3974,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z948 84),(R (R (R Z4978 u63 63) u93 93) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1816,Z5814,Z1816,Z1816⟩,⟨Z2838,Z7110,Z2838,Z2838⟩⟩,⟨⟨Z461,Z4292,Z461,Z461⟩,⟨(R u7 Z1145 7),Z5280,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2013 71),Z6756,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7240,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u109 Z638 109),(R (R Z4670 u63 63) u127 127),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R Z1364 u28 28),(R (R Z5417 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z6851,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3446,(R Z7459 u52 52),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,Z7718,(R u65 Z63 65)⟩,⟨(R u1 Z821 1),Z4889,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u1 Z1669 1),Z5619,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2649,Z7009,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4046 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z5037,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z1851,(R Z5858 u117 117),Z1851,Z1851⟩,⟨(R (R Z2901 u52 52) u54 54),Z7151,(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨Z499,Z4362,Z499,Z499⟩,⟨Z1191,(R Z5308 u117 117),Z1191,Z1191⟩,⟨Z2055,Z6779,Z2055,Z2055⟩,⟨Z3318,(R Z7276 u52 52),Z3318,Z3318⟩⟩,⟨⟨Z686,(R (R (R Z4719 u63 63) u117 117) u127 127),Z686,Z686⟩,⟨(R u92 Z1423 92),Z5447,(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨(R Z2426 u63 63),Z6871,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3521,(R Z7488 u52 52),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3825,(R Z7806 u52 52),(R u71 (R u65 Z127 65) 71)⟩,⟨Z871,Z4932,Z871,Z871⟩,⟨(R u106 Z1740 106),(R (R Z5646 u63 63) u127 127),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2695,Z7046,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z344 7),(R Z4105 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1077,(R (R Z5056 u63 63) u127 127),Z1077,Z1077⟩,⟨(R Z1897 u45 45),Z6718,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2925,Z7181,Z2925,Z2925⟩⟩,⟨⟨Z545,Z4434,Z545,Z545⟩,⟨Z1222,(R Z5335 u93 93),Z1222,Z1222⟩,⟨Z2189,Z6799,Z2189,Z2189⟩,⟨Z3352,Z7345,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z719 7),Z4749,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5494,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u108 Z2498 108),Z6893,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3570,(R Z7559 u52 52),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3644,Z7622,(R u1 Z17 1)⟩,⟨Z770,(R Z4809 u117 117),Z770,Z770⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5526 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6925,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z247,Z3899,Z247,Z247⟩,⟨Z908,Z4961,Z908,Z908⟩,⟨Z1782,Z5799,Z1782,Z1782⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7084,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4239 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1124,(R (R (R Z5234 u63 63) u93 93) u127 127),Z1124,Z1124⟩,⟨(R u7 Z1984 7),Z6742,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3032 57),Z7212,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u108 (R u92 Z588 92) 108),(R (R Z4510 u63 63) u127 127),(R u108 (R u92 Z588 92) 108),(R u108 (R u92 Z588 92) 108)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5397,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z6826,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3424,(R Z7421 u52 52),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z35,Z3691,Z7704,Z35⟩,⟨Z799,(R (R Z4837 u63 63) u127 127),Z799,Z799⟩,⟨(R u92 Z1643 92),(R (R Z5577 u93 93) u117 117),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2632,Z6965,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z315 7),(R Z3994 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z969,Z4986,Z969,Z969⟩,⟨Z1822,Z5841,Z1822,Z1822⟩,⟨(R Z2851 u63 63),Z7122,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u106 Z473 106),Z4307,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u71 Z1158 71),Z5292,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2021 71),Z6761,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u108 (R u92 Z3116 92) 108),Z7258,(R u108 (R u92 Z3116 92) 108),(R u108 (R u92 Z3116 92) 108)⟩⟩,⟨⟨Z654,(R Z4679 u117 117),Z654,Z654⟩,⟨(R u92 Z1372 92),(R Z5425 u93 93),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u108 Z2293 108),Z6856,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3472,Z7463,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,Z7771,(R u65 Z68 65)⟩,⟨(R u65 Z840 65),(R Z4894 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1689 65),(R (R Z5624 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2656,(R Z7020 u52 52),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z332 71),Z4061,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1028,Z5042,Z1028,Z1028⟩,⟨Z1856,(R (R Z5862 u63 63) u127 127),Z1856,Z1856⟩,⟨Z2908,(R Z7156 u52 52),Z2908,Z2908⟩⟩,⟨⟨Z512,(R Z4374 u93 93),Z512,Z512⟩,⟨Z1202,(R (R Z5312 u63 63) u127 127),Z1202,Z1202⟩,⟨(R u102 Z2067 102),Z6784,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨Z3323,(R Z7292 u52 52),Z3323,Z3323⟩⟩,⟨⟨Z695,(R (R Z4729 u63 63) u127 127),Z695,Z695⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5474,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u109 Z2440 109),Z6877,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3531,Z7514,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3830,(R Z7815 u52 52),(R Z162 u20 20)⟩,⟨Z883,(R (R Z4936 u63 63) u127 127),Z883,Z883⟩,⟨(R u106 Z1746 106),Z5650,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u84 Z2699 84),(R Z7051 u52 52),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4117 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5206,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u102 Z1953 102),Z6723,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2929,Z7189,Z2929,Z2929⟩⟩,⟨⟨Z551,Z4448,Z551,Z551⟩,⟨(R u84 Z1226 84),Z5340,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2206,(R Z6804 u52 52),Z2206,Z2206⟩,⟨Z3359,Z7370,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z725 7),Z4771,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1541 126),(R (R Z5498 u63 63) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2507,Z6898,Z2507,Z2507⟩,⟨Z3591,Z7598,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,Z7635,(R u65 Z21 65)⟩,⟨Z775,(R Z4819 u93 93),Z775,Z775⟩,⟨Z1606,(R (R Z5555 u93 93) u117 117),Z1606,Z1606⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6935,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z287,Z3939,Z287,Z287⟩,⟨Z932,(R Z4966 u93 93),Z932,Z932⟩,⟨Z1790,Z5804,Z1790,Z1790⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7096,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4251 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1128,(R Z5243 u117 117),Z1128,Z1128⟩,⟨(R u7 Z1992 7),Z6747,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3047 121),Z7220,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z599,Z4610,Z599,Z599⟩,⟨(R u92 Z1326 92),(R (R Z5402 u63 63) u127 127),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u108 Z2273 108),Z6832,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3430,Z7433,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3722,Z7709,(R u1 Z39 1)⟩,⟨Z806,Z4871,Z806,Z806⟩,⟨(R u92 Z1650 92),(R (R (R (R Z5583 u63 63) u93 93) u117 117) u127 127),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R Z2637 u52 52),Z6979,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 Z319 71),Z4022,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z4990 u63 63) u127 127),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R Z2874 u117 117),Z7138,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u106 Z481 106),Z4319,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u71 Z1167 71),(R (R Z5297 u63 63) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2035,Z6766,Z2035,Z2035⟩,⟨(R u126 Z3208 126),Z7265,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z663,Z4687,Z663,Z663⟩,⟨(R u92 Z1376 92),Z5431,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z6861 u52 52),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨Z3498,Z7468,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3789,(R Z7785 u52 52),Z88⟩,⟨(R u65 Z849 65),(R (R Z4902 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),Z5636,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2660,(R Z7034 u52 52),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z336 7),(R Z4067 u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1044,(R (R Z5046 u63 63) u127 127),Z1044,Z1044⟩,⟨Z1860,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1860,Z1860⟩,⟨Z2912,Z7162,Z2912,Z2912⟩⟩,⟨⟨Z519,(R (R Z4407 u93 93) u117 117),Z519,Z519⟩,⟨(R u84 Z1209 84),Z5321,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u102 Z2071 102),Z6788,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨Z3327,Z7299,Z3327,Z3327⟩⟩,⟨⟨(R Z703 u110 110),Z4734,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5478,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2463,Z6884,Z2463,Z2463⟩,⟨Z3547,(R Z7537 u52 52),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3858,(R Z7821 u52 52),(R u84 Z183 84)⟩,⟨(R Z888 u20 20),Z4945,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u106 Z1753 106),(R (R Z5692 u63 63) u127 127),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u84 Z2707 84),Z7063,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z369 71),Z4191,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1103,Z5213,Z1103,Z1103⟩,⟨(R u102 Z1960 102),Z6728,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u57 Z2945 57),Z7194,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4458,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u57 Z1242 57),(R (R Z5351 u63 63) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2210 u44 44),Z6809,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3378,Z7398,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z740 71),Z4782,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1546 126),(R (R Z5502 u63 63) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2516 57),Z6903,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3611,Z7606,Z3611,Z3611⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3617,Z7612,(R u1 Z7 1)⟩,⟨(R u71 Z749 71),Z4796,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1556,(R (R Z5508 u63 63) u127 127),Z1556,Z1556⟩,⟨(R u121 Z2541 121),Z6910,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3863,Z7834,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z901 84),(R (R Z4951 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1765,(R Z5698 u117 117),Z1765,Z1765⟩,⟨Z2731,Z7074,Z2731,Z2731⟩⟩,⟨⟨(R u1 Z392 1),Z4218,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1112,Z5220,Z1112,Z1112⟩,⟨(R (R u102 Z1971 102) u110 110),Z6733,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u121 Z2957 121),Z7201,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4466 u63 63) u127 127),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u121 Z1271 121),(R (R Z5362 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2221 108),Z6815,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3388,Z7406,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3663,Z7660,(R u65 Z28 65)⟩,⟨Z782,(R (R (R Z4825 u63 63) u93 93) u127 127),Z782,Z782⟩,⟨(R u92 Z1633 92),(R Z5570 u93 93),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R Z2607 u122 122),Z6943,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u102 Z293 102),Z3963,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z942 u20 20),(R (R Z4975 u93 93) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1813,Z5809,Z1813,Z1813⟩,⟨Z2831,(R Z7105 u52 52),Z2831,Z2831⟩⟩,⟨⟨Z443,Z4278,Z443,Z443⟩,⟨(R u7 Z1139 7),(R (R Z5257 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2007 71),Z6752,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z3069 u127 127),Z7230,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z626,Z4662,Z626,Z626⟩,⟨Z1358,(R Z5413 u117 117),Z1358,Z1358⟩,⟨(R u108 (R u106 Z2279 106) 108),Z6838,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,⟨Z3441,(R Z7442 u52 52),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3757,Z7715,(R u1 Z44 1)⟩,⟨Z811,Z4886,Z811,Z811⟩,⟨(R u1 Z1663 1),(R Z5594 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2645,Z7003,Z2645,Z2645⟩⟩,⟨⟨(R u71 Z325 71),Z4038,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z5026,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z1847,Z5854,Z1847,Z1847⟩,⟨Z2888,Z7147,Z2888,Z2888⟩⟩,⟨⟨Z487,(R Z4355 u117 117),Z487,Z487⟩,⟨(R u71 Z1175 71),(R (R Z5302 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2052 u38 38),Z6776,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 Z3306 126),Z7272,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z681,(R Z4710 u117 117),Z681,Z681⟩,⟨Z1393,(R Z5439 u117 117),Z1393,Z1393⟩,⟨(R Z2423 u45 45),(R Z6867 u52 52),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3506,Z7474,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3806,Z7800,(R u71 (R u65 Z115 65) 71)⟩,⟨Z859,Z4924,Z859,Z859⟩,⟨Z1728,Z5641,Z1728,Z1728⟩,⟨Z2665,Z7041,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z341 7),Z4098,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5053 u63 63) u117 117) u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1871,Z6715,Z1871,Z1871⟩,⟨Z2922,(R Z7172 u52 52),Z2922,Z2922⟩⟩,⟨⟨Z541,(R (R (R Z4418 u63 63) u93 93) u127 127),Z541,Z541⟩,⟨(R u84 Z1219 84),(R Z5328 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2105 u42 42) u45 45),Z6794,(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨Z3339,Z7324,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z713 7),Z4745,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u92 Z1443 92),(R Z5490 u117 117),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u108 Z2487 108),Z6889,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3566,(R Z7550 u52 52),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3635,Z7617,(R u1 Z14 1)⟩,⟨Z764,Z4806,Z764,Z764⟩,⟨(R Z1579 u63 63),(R Z5519 u93 93),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2556 u117 117),(R Z6915 u52 52),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3875,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z905 84),Z4957,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1771,(R (R Z5707 u63 63) u127 127),Z1771,Z1771⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7080 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u1 Z401 1),Z4232,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1119,(R (R Z5231 u93 93) u117 117),Z1119,Z1119⟩,⟨(R (R u102 Z1976 102) u110 110),Z6739,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u57 Z3020 57),Z7207,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u92 Z584 92),Z4490,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1288,Z5387,Z1288,Z1288⟩,⟨Z2232,Z6821,Z2232,Z2232⟩,⟨Z3415,Z7416,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3670,(R Z7687 u52 52),(R u65 Z32 65)⟩,⟨Z796,(R Z4834 u117 117),Z796,Z796⟩,⟨(R u92 Z1639 92),(R Z5574 u93 93),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R Z2612 u122 122),Z6962,(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u7 Z309 7),Z3982,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z950 84),Z4982,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1817,(R (R Z5816 u63 63) u127 127),Z1817,Z1817⟩,⟨Z2848,(R Z7116 u52 52),Z2848,Z2848⟩⟩,⟨⟨(R Z462 u42 42),Z4294,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u7 Z1146 7),(R Z5281 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2016 71),Z6757,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7241,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4671 u63 63) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1365 u28 28),(R Z5418 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u108 (R u106 Z2283 106) 108),Z6853,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3469,Z7460,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3775,Z7724,(R u65 Z64 65)⟩,⟨(R u1 Z823 1),(R Z4890 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),Z5620,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2651,Z7011,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4047 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z5038 u117 117),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u108 Z1852 108),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7152,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z500,(R (R Z4366 u63 63) u127 127),Z500,Z500⟩,⟨Z1196,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1196,Z1196⟩,⟨(R u102 Z2057 102),Z6780,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨Z3319,Z7278,Z3319,Z3319⟩⟩,⟨⟨Z689,Z4722,Z689,Z689⟩,⟨(R u92 Z1424 92),Z5448,(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨(R u109 Z2428 109),(R Z6872 u52 52),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3524,Z7493,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z141,Z3826,Z7809,Z141⟩,⟨Z873,(R Z4933 u117 117),Z873,Z873⟩,⟨Z1741,(R Z5647 u117 117),Z1741,Z1741⟩,⟨(R u84 Z2696 84),Z7047,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4107 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1079,Z5196,Z1079,Z1079⟩,⟨(R u109 (R u102 Z1899 102) 109),Z6719,(R u109 (R u102 Z1899 102) 109),(R u109 (R u102 Z1899 102) 109)⟩,⟨Z2926,Z7183,Z2926,Z2926⟩⟩,⟨⟨Z546,Z4435,Z546,Z546⟩,⟨Z1223,(R Z5337 u93 93),Z1223,Z1223⟩,⟨Z2200,Z6800,Z2200,Z2200⟩,⟨Z3353,Z7346,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4750 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5495 u117 117),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u108 Z2499 108),Z6894,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3572,Z7571,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,Z7624,(R u1 Z18 1)⟩,⟨Z771,Z4810,Z771,Z771⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5531 u63 63) u93 93) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6927,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z268,Z3907,Z268,Z268⟩,⟨Z915,(R Z4962 u117 117),Z915,Z915⟩,⟨Z1787,(R (R Z5801 u63 63) u127 127),Z1787,Z1787⟩,⟨(R u126 Z2813 126),Z7088,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4246,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1125,Z5240,Z1125,Z1125⟩,⟨(R u7 Z1986 7),Z6743,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3033 57),(R Z7213 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u108 Z590 108),Z4594,(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u92 Z1315 92),Z5398,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z6827 u52 52),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,⟨Z3425,Z7427,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,Z7705,(R u1 Z36 1)⟩,⟨Z800,Z4844,Z800,Z800⟩,⟨(R u92 Z1644 92),(R (R (R Z5580 u63 63) u93 93) u127 127),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2633,Z6968,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z316 7),Z3998,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z4987 u117 117),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1825,(R (R Z5842 u63 63) u127 127),Z1825,Z1825⟩,⟨Z2858,Z7123,Z2858,Z2858⟩⟩,⟨⟨(R u106 Z476 106),(R (R Z4309 u63 63) u127 127),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u71 Z1161 71),Z5293,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2022 71),(R Z6762 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u108 (R u92 Z3117 92) 108),Z7262,(R u108 (R u92 Z3117 92) 108),(R u108 (R u92 Z3117 92) 108)⟩⟩,⟨⟨(R u46 Z656 46),Z4682,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u92 Z1373 92),(R (R Z5427 u93 93) u117 117),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u109 Z2336 109),Z6857,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3489,Z7465,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3783,(R Z7774 u52 52),(R u65 Z69 65)⟩,⟨(R u65 Z843 65),(R (R Z4897 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1692 65),Z5632,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2657,Z7021,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z333 71),Z4062,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1032,(R Z5043 u117 117),Z1032,Z1032⟩,⟨Z1857,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1857,Z1857⟩,⟨Z2909,Z7157,Z2909,Z2909⟩⟩,⟨⟨Z514,(R Z4385 u93 93),Z514,Z514⟩,⟨(R Z1203 u20 20),Z5314,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u102 Z2068 102),Z6785,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨Z3324,Z7293,Z3324,Z3324⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z4730 u63 63) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5475,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R Z2452 u127 127),(R Z6881 u52 52),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3534,Z7515,Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z163,Z3833,(R Z7817 u52 52),Z163⟩,⟨Z884,Z4937,Z884,Z884⟩,⟨(R u106 (R u102 Z1749 102) 106),(R (R Z5652 u63 63) u127 127),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨(R u84 Z2702 84),Z7052,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4118 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5207 u63 63) u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u102 Z1954 102),Z6724,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2930,Z7190,Z2930,Z2930⟩⟩,⟨⟨Z557,Z4449,Z557,Z557⟩,⟨Z1232,Z5345,Z1232,Z1232⟩,⟨Z2207,Z6805,Z2207,Z2207⟩,⟨Z3372,Z7377,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z733 71),Z4777,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1542 126),(R Z5499 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2509 57),(R Z6899 u52 52),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,(R Z7603 u52 52),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3654,Z7636,(R u65 Z22 65)⟩,⟨Z776,(R Z4820 u93 93),Z776,Z776⟩,⟨Z1614,(R Z5557 u93 93),Z1614,Z1614⟩,⟨Z2589,Z6938,Z2589,Z2589⟩⟩,⟨⟨(R u102 Z288 102),Z3947,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z935,(R Z4967 u93 93),Z935,Z935⟩,⟨Z1791,Z5805,Z1791,Z1791⟩,⟨Z2825,Z7099,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4252 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1129,Z5244,Z1129,Z1129⟩,⟨(R u7 Z1993 7),Z6748,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3048 121),Z7222,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z620,Z4614,Z620,Z620⟩,⟨(R u92 Z1328 92),Z5403,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u108 Z2274 108),Z6833,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3433,Z7436,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3742,(R Z7710 u52 52),(R u1 Z40 1)⟩,⟨Z807,(R (R Z4875 u63 63) u127 127),Z807,Z807⟩,⟨(R u92 Z1651 92),(R Z5584 u93 93),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2640,Z6985,Z2640,Z2640⟩⟩,⟨⟨(R u71 Z320 71),Z4026,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R Z5001 u63 63) u127 127),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5850,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7140,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u106 Z482 106),Z4322,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u71 Z1169 71),Z5298,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2036,Z6771,Z2036,Z2036⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7267,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z4689 u63 63) u127 127),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u92 Z1377 92),Z5434,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6862,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3500,Z7469,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3791,(R Z7789 u52 52),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z851 65),(R (R Z4903 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),(R (R Z5637 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2661,Z7035,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z337 7),Z4070,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1046,(R Z5047 u117 117),Z1046,Z1046⟩,⟨(R u108 Z1861 108),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z2914,Z7164,Z2914,Z2914⟩⟩,⟨⟨Z523,(R (R Z4408 u93 93) u117 117),Z523,Z523⟩,⟨Z1210,Z5322,Z1210,Z1210⟩,⟨(R u102 Z2072 102),Z6790,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3328,Z7300,Z3328,Z3328⟩⟩,⟨⟨(R Z704 u110 110),Z4735,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5479,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u46 Z2469 46),Z6885,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3548,Z7538,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3859,Z7824,(R u84 Z186 84)⟩,⟨(R u84 Z891 84),Z4946,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1754,(R Z5694 u117 117),Z1754,Z1754⟩,⟨(R u84 Z2708 84),Z7068,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u71 Z370 71),Z4195,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1105,Z5215,Z1105,Z1105⟩,⟨(R u102 Z1962 102),(R Z6729 u52 52),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u57 Z2946 57),Z7195,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4460,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u57 Z1245 57),Z5356,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2212 u44 44),Z6810,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3382,Z7400,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4783 u63 63) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1547 u93 93),(R Z5503 u117 117),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u57 Z2518 57),Z6904,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,Z7607,Z3613,Z3613⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34227 ok34227)
