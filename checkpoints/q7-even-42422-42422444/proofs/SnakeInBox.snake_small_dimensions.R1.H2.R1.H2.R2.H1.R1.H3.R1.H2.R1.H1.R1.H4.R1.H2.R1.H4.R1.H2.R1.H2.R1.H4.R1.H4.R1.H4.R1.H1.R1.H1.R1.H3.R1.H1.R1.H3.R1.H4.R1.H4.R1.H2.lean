import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s18471 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 864791189650931766) (lf 90117) (lf 90117)) (node (lf 1450149) (lf 107762072190996) (lf 1450149) (lf 1450149)) (lf 14027423888) (lf 3375461)) (node (node (lf 614411) (lf 918839882737614912) (lf 614411) (lf 614411)) (node (lf 3557187603) (lf 114361021104176) (lf 3557187603) (lf 3557187603)) (lf 55531981545509) (lf 100064618414134)) (node (node (lf 14161191059) (lf 1053954470105104460) (lf 14161191059) (lf 14161191059)) (lf 140200551833775) (lf 2089087) (lf 139646433034264)) (node (node (lf 6375858207) (lf 90169080578056) (lf 6375858207) (lf 6375858207)) (lf 99739700883462732043010058) (lf 3178801) (lf 981879284283686956))) (node (node (node (lf 1597575) (lf 100062269800502) (lf 1597575) (lf 1597575)) (node (lf 26941055131661) (lf 7231844337501482516506) (lf 26941055131661) (lf 26941055131661)) (lf 1827027) (lf 3375473)) (node (node (lf 385041) (lf 105560633278528) (lf 385041) (lf 385041)) (node (lf 11363716796102272647188) (lf 114362765934666) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 129207851638955) (lf 9060614228)) (node (node (lf 98966046916740) (lf 128650377510996) (lf 98966046916740) (lf 98966046916740)) (lf 12953460897) (lf 3449251) (lf 6845890584)) (node (node (lf 6509830169) (lf 6051198665889813790732) (lf 6509830169) (lf 6509830169)) (lf 44535388872717) (lf 3506491) (lf 7527136372163099492404))) (node (node (node (lf 4630814725) (lf 102261292859450) (lf 4630814725) (lf 4630814725)) (node (lf 4228259887) (lf 7305793446681575456800) (lf 4228259887) (lf 4228259887)) (lf 120410684874907) (lf 3441021)) (node (node (lf 1433759) (lf 119853210615880) (lf 1433759) (lf 1433759)) (lf 104465887019158) (lf 140203773485263) (lf 98962892029976)) (node (node (lf 18143619768329) (lf 7517028452) (lf 18143619768329) (lf 18143619768329)) (lf 55530505150531) (lf 3211535) (lf 8043600165833586163756)) (node (node (lf 11476967587) (lf 7305631306099873546252) (lf 11476967587) (lf 11476967587)) (lf 5302214727) (lf 3260743) (lf 918833287546896436))) (node (node (node (lf 581639) (lf 102261293056058) (lf 581639) (lf 581639)) (node (lf 16040583343) (lf 96768163708966) (lf 16040583343) (lf 16040583343)) (lf 17114587343) (lf 6442647563)) (node (node (lf 10805715085) (lf 128650377510984) (lf 10805715085) (lf 10805715085)) (lf 1532085) (lf 974899) (lf 1144016568389681176)) (node (node (lf 2214764557) (lf 5903588682303826657288) (lf 2214764557) (lf 2214764557)) (lf 12027628456416746422278) (lf 3490077) (lf 981879282807144492)) (node (node (lf 11611185285) (lf 6051225691885624573972) (lf 11611185285) (lf 11611185285)) (lf 1712209) (lf 3424597) (lf 98963563479092)))) (node (node (node (node (lf 155659) (lf 100061195862070) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 122055723565076) (lf 1400875) (lf 1400875)) (lf 6107586627) (lf 3506533)) (node (node (lf 1663115) (lf 105559827841088) (lf 1663115) (lf 1663115)) (node (lf 12550840499) (lf 7674737344151785357360) (lf 12550840499) (lf 12550840499)) (lf 1603345245796859940) (lf 105558753935371)) (node (node (lf 14161240211) (lf 119854284357716) (lf 14161240211) (lf 14161240211)) (lf 9371810785588751548574) (lf 1720444884563509310) (lf 112157702848536)) (node (node (lf 14966595743) (lf 7674638242969750470664) (lf 14966595743) (lf 14966595743)) (lf 120410282221763) (lf 3309873) (lf 94565517000748))) (node (node (node (lf 1597587) (lf 1144014369366769718) (lf 1597587) (lf 1597587)) (node (lf 1351106279510409228) (lf 108861986488346) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 1826967) (lf 3482023)) (node (node (lf 81605370723245044590002182) (lf 981896874993221704) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 99517816152213) (lf 7674728344649111994430) (lf 99517816152213) (lf 99517816152213)) (lf 129207784521898) (lf 9060614244)) (node (node (lf 30238650343447) (lf 119854284406874) (lf 30238650343447) (lf 30238650343447)) (lf 5033730115) (lf 3178761) (lf 128649974808600)) (node (node (lf 87046201075363972919787536) (lf 7305577262904345001996) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 114912724082829) (lf 3408193) (lf 864790091213045812))) (node (node (node (lf 13221568645) (lf 1144016568389795898) (lf 13221568645) (lf 13221568645)) (node (lf 7449468971) (lf 91270471270436) (lf 7449468971) (lf 7449468971)) (lf 120410617757850) (lf 3359103)) (node (node (lf 1187857) (lf 119854284357704) (lf 1187857) (lf 1187857)) (lf 34638576050203) (lf 131407344681134) (lf 837769590141796376)) (node (node (lf 1269787) (lf 139646433362020) (lf 1269787) (lf 1269787)) (lf 55531042054213) (lf 3326223) (lf 8043618180232095678508)) (node (node (lf 12013854883) (lf 91268860657676) (lf 12013854883) (lf 12013854883)) (lf 7449731143) (lf 3490121) (lf 98962758074420))) (node (node (node (lf 1630343) (lf 102262098411578) (lf 1630343) (lf 1630343)) (node (lf 62126769446957) (lf 111061815083046) (lf 62126769446957) (lf 62126769446957)) (lf 193520556818512) (lf 810742494416699403)) (node (node (lf 11879456905) (lf 112156897607756) (lf 11879456905) (lf 11879456905)) (lf 1482925) (lf 13651122103079349665842) (lf 105559559241752)) (node (node (lf 156132396138508) (lf 5682263782215928414216) (lf 156132396138508) (lf 156132396138508)) (lf 13893165251) (lf 3277089) (lf 1144008871808401452)) (node (node (lf 56628540137507) (lf 7231817312605183361044) (lf 56628540137507) (lf 56628540137507)) (lf 62127843418185) (lf 3359067) (lf 98963563511860)))) (node (node (node (node (lf 548899) (lf 1144014369366540342) (lf 548899) (lf 548899)) (node (lf 90068884478223274941366282) (lf 104463671476246) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1728659) (lf 3424615)) (node (node (lf 112711552868493) (lf 981890278326222912) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388643) (lf 111063828348996) (lf 12282388643) (lf 12282388643)) (lf 13208400242012121219110) (lf 9060384840)) (node (node (lf 3556974613) (lf 7516979284) (lf 3556974613) (lf 3556974613)) (lf 1581121) (lf 17114579134) (lf 6845792280)) (node (node (lf 12819095703) (lf 111059801817096) (lf 12819095703) (lf 12819095703)) (lf 8634004080183119200394) (lf 3473717) (lf 7084387492795500675124))) (node (node (node (lf 1409359877) (lf 8043645209526441345082) (lf 1409359877) (lf 1409359877)) (node (lf 95119232770189) (lf 7453277327278972731424) (lf 95119232770189) (lf 95119232770189)) (lf 52232909840411) (lf 3473779)) (node (node (lf 1433745) (lf 112157702848584) (lf 1433745) (lf 1433745)) (lf 34638307680279) (lf 69826572574823) (lf 94565516541976)) (node (node (lf 10256632915856673923078) (lf 1144034160576086106) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 14161584323) (lf 3293449) (lf 128650377510936)) (node (node (lf 105563922088080) (lf 7010456379322219577356) (lf 105563922088080) (lf 105563922088080)) (lf 936861435992506508) (lf 3522881) (lf 98961684234292))) (node (node (node (lf 11074183301) (lf 981886979388637242) (lf 11074183301) (lf 11074183301)) (node (lf 11879702699) (lf 7674638258362913259556) (lf 11879702699) (lf 11879702699)) (lf 69825498701855) (lf 3473791)) (node (node (lf 5435957261) (lf 7516979272) (lf 5435957261) (lf 5435957261)) (lf 1414162721943142426) (lf 202317723713616) (lf 100062269456408)) (node (node (lf 837756402512576650) (lf 11141029926) (lf 837756402512576650) (lf 837756402512576650)) (lf 97926681079912863791333380) (lf 3277079) (lf 7527136367765052981292)) (node (node (lf 8338730055520019054755) (lf 104463000387596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14966989007) (lf 3457357) (lf 981883681256456244))) (node (node (node (lf 9740205138888510980100) (lf 918839882200711232) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879702701) (lf 96768432144426) (lf 11879702701) (lf 11879702701)) (lf 1859683) (lf 837768490630152203)) (node (node (lf 14027202705) (lf 981896875395989580) (lf 14027202705) (lf 14027202705)) (lf 69823350956091) (lf 15168323762) (lf 1144019866924613656)) (node (node (lf 2214846487) (lf 5903651732698609958920) (lf 2214846487) (lf 2214846487)) (lf 44535120453641) (lf 3309863) (lf 94564443127852)) (node (node (lf 12282290339) (lf 87970862596116) (lf 12282290339) (lf 12282290339)) (lf 101553310987325458780586000) (lf 3244383) (lf 1053941276368257076)))) (node (node (node (node (lf 1204357) (lf 100063075008566) (lf 1204357) (lf 1204357)) (node (lf 8633913990596238000266) (lf 6051252716781923729434) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1531287650685304900) (lf 3441003)) (node (node (lf 7527046280383705464964) (lf 105559827939392) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 6863008549520194945170) (lf 111063962566726) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1630363545429098538) (lf 9060532296)) (node (node (lf 98966046916740) (lf 139646433263700) (lf 98966046916740) (lf 98966046916740)) (lf 1441187619047604256) (lf 3252619) (lf 119853210615832)) (node (node (lf 4362346527) (lf 7231979435594699227144) (lf 4362346527) (lf 4362346527)) (lf 1679437) (lf 3424567) (lf 8043618184630142189620))) (node (node (node (lf 2483134469) (lf 918836583665827898) (lf 2483134469) (lf 2483134469)) (node (lf 792728653582860428) (lf 108862389141536) (lf 792728653582860428) (lf 792728653582860428)) (lf 1558295504352788506) (lf 3219847)) (node (node (lf 1695883) (lf 6845792328) (lf 1695883) (lf 1695883)) (lf 105015642841255) (lf 61030076833839) (lf 98961684070424)) (node (node (lf 12282224791) (lf 139646433263712) (lf 12282224791) (lf 12282224791)) (lf 15235342531) (lf 3244301) (lf 8043591158634331406380)) (node (node (lf 2617548835) (lf 6125039685380314759180) (lf 2617548835) (lf 2617548835)) (lf 5436465227) (lf 3342661) (lf 98962892193844))) (node (node (node (lf 1105927) (lf 102262098264122) (lf 1105927) (lf 1105927)) (node (lf 12819226795) (lf 114360215797796) (lf 12819226795) (lf 12819226795)) (lf 14967070927) (lf 94560952975371)) (node (node (lf 3288604689) (lf 139646433263688) (lf 3288604689) (lf 3288604689)) (lf 105015911211163) (lf 974965) (lf 102260219002904)) (node (node (lf 8043618172539877081226) (lf 936853183950094398) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 13222035588) (lf 3424537) (lf 8633941012189639344172)) (node (node (lf 10773132750418740527108) (lf 114358605185036) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 16040714443) (lf 3244369) (lf 9371927873127721943092))) (node (node (node (lf 79174032212100) (lf 105559827742784) (lf 79174032212100) (lf 79174032212100)) (node (lf 864788446912544912) (lf 7674728333653995716650) (lf 864788446912544912) (lf 864788446912544912)) (lf 7181492323) (lf 98960878764043)) (node (node (lf 1812127763) (lf 112157031956556) (lf 1812127763) (lf 1812127763)) (lf 96111964126363120197550110) (lf 8523800679) (lf 6443040792)) (node (node (lf 4228112411) (lf 7305631303900850290696) (lf 4228112411) (lf 4228112411)) (lf 1477224663142137864) (lf 3309867) (lf 1144008871808499756)) (node (node (lf 1368229) (lf 90169885884436) (lf 1368229) (lf 1368229)) (lf 14027440332) (lf 3440993) (lf 837769592960401462))))) (node (node (node (node (node (lf 155653) (lf 8043645207327418089526) (lf 155653) (lf 155653)) (node (lf 1351817) (lf 108861583835156) (lf 1351817) (lf 1351817)) (lf 1728595) (lf 3391845)) (node (node (lf 1155211) (lf 918839883811356736) (lf 1155211) (lf 1155211)) (node (lf 3959873587) (lf 130853695766576) (lf 3959873587) (lf 3959873587)) (lf 1603345245797105732) (lf 102260219002891)) (node (node (lf 10403111059) (lf 119853210615892) (lf 10403111059) (lf 10403111059)) (lf 140200551833759) (lf 69826438225983) (lf 112155823800344)) (node (node (lf 10805829787) (lf 91268592222216) (lf 10805829787) (lf 10805829787)) (lf 99740291179273090748661770) (lf 3211569) (lf 94564711661612))) (node (node (node (lf 1204363) (lf 100062404018230) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 7305631313796454940698) (lf 24741897609229) (lf 24741897609229)) (lf 1728711) (lf 3408241)) (node (node (lf 385031) (lf 1144019866924908608) (lf 385031) (lf 385031)) (node (lf 1387172460461588500) (lf 122059750096976) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 130857656139978) (lf 7516880907)) (node (node (lf 12080816260) (lf 1144042956669141076) (lf 12080816260) (lf 12080816260)) (lf 106115624206496) (lf 3482023) (lf 128649974775832)) (node (node (lf 6510092321) (lf 6124985642184786214924) (lf 6510092321) (lf 6510092321)) (lf 1495239061920104516) (lf 3309887) (lf 864790090139303988))) (node (node (node (lf 9463472261) (lf 102261427077178) (lf 9463472261) (lf 9463472261)) (node (lf 7449485359) (lf 7674728328156437577760) (lf 7449485359) (lf 7449485359)) (lf 122060489244874) (lf 3473789)) (node (node (lf 1695903) (lf 119853479051336) (lf 1695903) (lf 1695903)) (lf 100617260679318) (lf 140203773485231) (lf 1053941275965161496)) (node (node (lf 18143619751945) (lf 139646433280100) (lf 18143619751945) (lf 18143619751945)) (lf 55531042021443) (lf 3244303) (lf 9371765739143089799212)) (node (node (lf 12013838499) (lf 7674566187574735667212) (lf 12013838499) (lf 12013838499)) (lf 6375989323) (lf 3293511) (lf 9371864822732938641460))) (node (node (node (lf 1122439) (lf 102261427273786) (lf 1122439) (lf 1122439)) (node (lf 8781505959783715651750) (lf 104464745218086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 17114587295) (lf 9060515864)) (node (node (lf 11879456909) (lf 1144042956669141064) (lf 11879456909) (lf 11879456909)) (lf 1532077) (lf 811091) (lf 105557948629016)) (node (node (lf 1279039888104259596) (lf 6051162634893771505672) (lf 1279039888104259596) (lf 1279039888104259596)) (lf 98531217785703672605851654) (lf 3522845) (lf 94564443029548)) (node (node (lf 12148056197) (lf 6125012668180596998164) (lf 12148056197) (lf 12148056197)) (lf 53331750412361) (lf 3473749) (lf 1144013269855109172)))) (node (node (node (node (lf 548875) (lf 100062269603894) (lf 548875) (lf 548875)) (node (lf 58827831877675) (lf 87970996813846) (lf 58827831877675) (lf 58827831877675)) (lf 6107586579) (lf 3539301)) (node (node (lf 1155085) (lf 105559962058816) (lf 1155085) (lf 1155085)) (node (lf 12148170915) (lf 114361960628286) (lf 12148170915) (lf 12148170915)) (lf 65428391780423) (lf 112155286896647)) (node (node (lf 7748434236364146507923) (lf 1144034160575987796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 9371810785588751483038) (lf 140203773386943) (lf 119852807913496)) (node (node (lf 10671579287) (lf 104462731952136) (lf 10671579287) (lf 10671579287)) (lf 129206375243971) (lf 3375413) (lf 8043600170231632674868))) (node (node (node (lf 1597603) (lf 1144014369366786102) (lf 1597603) (lf 1597603)) (node (lf 97318390292645) (lf 114359544709146) (lf 97318390292645) (lf 97318390292645)) (lf 1630359) (lf 3506545)) (node (node (lf 1187979) (lf 112156897542216) (lf 1187979) (lf 1187979)) (node (lf 12148056213) (lf 8781532989073698357310) (lf 12148056213) (lf 12148056213)) (lf 1957999) (lf 94562832187416)) (node (node (lf 84022336846697872777953286) (lf 119853613351002) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 5033746499) (lf 3211529) (lf 7517011992)) (node (node (lf 105563922088080) (lf 6051225687487578062860) (lf 105563922088080) (lf 105563922088080)) (lf 112713566560397) (lf 3440961) (lf 864790091347263540))) (node (node (node (lf 10000375941) (lf 918836584202731578) (lf 10000375941) (lf 10000375941)) (node (lf 4228243495) (lf 93469494558756) (lf 4228243495) (lf 4228243495)) (lf 999919527894007962) (lf 3383707)) (node (node (lf 1140957193) (lf 1144034160575987784) (lf 1140957193) (lf 1140957193)) (lf 1414164371814629418) (lf 139654017433774) (lf 864791188308672536)) (node (node (lf 6107389979) (lf 9933070356) (lf 6107389979) (lf 6107389979)) (lf 55531042086981) (lf 3162391) (lf 837764095133827116)) (node (node (lf 15235080355) (lf 7453232280287582666764) (lf 15235080355) (lf 15235080355)) (lf 7449862223) (lf 3162443) (lf 98962892292148))) (node (node (node (lf 1122313) (lf 1144016568390041658) (lf 1122313) (lf 1122313)) (node (lf 62126769446929) (lf 114360350015526) (lf 62126769446929) (lf 62126769446929)) (lf 193520556818464) (lf 94562832187399)) (node (node (lf 14026940553) (lf 112157031825484) (lf 14026940553) (lf 14026940553)) (lf 105565599989932) (lf 1859795) (lf 105559827677208)) (node (node (lf 156132798791692) (lf 5903624711100845686792) (lf 156132798791692) (lf 156132798791692)) (lf 113263053914246) (lf 3195173) (lf 918828887621337132)) (node (node (lf 56628540203047) (lf 7305604288900155785236) (lf 56628540203047) (lf 56628540203047)) (lf 62128917192781) (lf 3391835) (lf 1144013269855141940)))) (node (node (node (node (lf 77978150488493595035746308) (lf 918834385179476022) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6862972516324592599178) (lf 107762206408726) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 14698569923) (lf 3457383)) (node (node (lf 112711552835717) (lf 981890278594658368) (lf 112711552835717) (lf 112711552835717)) (node (lf 12282388627) (lf 114362363281476) (lf 12282388627) (lf 12282388627)) (lf 1925227) (lf 5637734411)) (node (node (lf 5704458261) (lf 6845923412) (lf 5704458261) (lf 5704458261)) (lf 35738356162593) (lf 3162371) (lf 128649974677528)) (node (node (lf 14966579351) (lf 114358336749576) (lf 14966579351) (lf 14966579351)) (lf 8634058124478226456714) (lf 3506485) (lf 837768491569725492))) (node (node (node (lf 2483101701) (lf 864793389747929146) (lf 2483101701) (lf 2483101701)) (node (lf 11611234445) (lf 8781442900588476366880) (lf 11611234445) (lf 11611234445)) (lf 50033349713947) (lf 3252619)) (node (node (lf 1695889) (lf 119852807913544) (lf 1695889) (lf 1695889)) (lf 34638307581975) (lf 62129856897071) (lf 864790088797028376)) (node (node (lf 10256632915856606773254) (lf 6845923424) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 15235326147) (lf 3326217) (lf 139646433361944)) (node (node (lf 105563922088080) (lf 7231817308207136849932) (lf 105563922088080) (lf 105563922088080)) (lf 114362968260748) (lf 3547567) (lf 981883680853655604))) (node (node (node (lf 13221666949) (lf 102261024522298) (lf 13221666949) (lf 13221666949)) (node (lf 12819243183) (lf 104464611000356) (lf 12819243183) (lf 12819243183)) (lf 12913153249393756454942) (lf 3506559)) (node (node (lf 2214731785) (lf 6845923400) (lf 2214731785) (lf 2214731785)) (lf 12819325099) (lf 202317723713584) (lf 1144014369366392856)) (node (node (lf 981871590588432522) (lf 855777395541000234) (lf 981871590588432522) (lf 981871590588432522)) (lf 13691822274) (lf 3293463) (lf 864785692092792876)) (node (node (lf 1351717) (lf 107761535320076) (lf 1351717) (lf 1351717)) (lf 16040730831) (lf 3490125) (lf 981883681524891700))) (node (node (node (lf 9740205143286557491204) (lf 105558754000960) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 12953460909) (lf 114360618450986) (lf 12953460909) (lf 12953460909)) (lf 6913040483) (lf 864790088797028363)) (node (node (lf 1204243) (lf 981896875664425036) (lf 1204243) (lf 1204243)) (lf 69823350956087) (lf 958565) (lf 112155286896664)) (node (node (lf 4228128799) (lf 84671522357256) (lf 4228128799) (lf 4228128799)) (lf 44535120437257) (lf 3162411) (lf 94564711563308)) (node (node (lf 12282355879) (lf 7010483405318030360596) (lf 12282355879) (lf 12282355879)) (lf 101553901283135817486237712) (lf 3318163) (lf 1144013269855240244)))) (node (node (node (node (lf 1335429) (lf 1144014369366638646) (lf 1335429) (lf 1335429)) (node (lf 8633913991695749628042) (lf 6125039693076896153626) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1531287650685304852) (lf 3457387)) (node (node (lf 918828891648401546) (lf 105559962157120) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1482805) (lf 114362497499206) (lf 1482805) (lf 1482805)) (lf 131407411962059) (lf 9060614216)) (node (node (lf 10000416900) (lf 128649974825044) (lf 10000416900) (lf 10000416900)) (lf 175926222913568) (lf 3260675) (lf 119853479051288)) (node (node (lf 53328528793625) (lf 7305766411889671651336) (lf 53328528793625) (lf 53328528793625)) (lf 44535388921925) (lf 3359035) (lf 837768493180338228))) (node (node (node (lf 4630618117) (lf 102260219117626) (lf 4630618117) (lf 4630618117)) (node (lf 1433647) (lf 114359947362336) (lf 1433647) (lf 1433647)) (lf 122610245066955) (lf 3375485)) (node (node (lf 1302663) (lf 128649974677576) (lf 1302663) (lf 1302663)) (lf 105015642841239) (lf 69826438291535) (lf 981883680853491736)) (node (node (lf 819742003734659206) (lf 128649974825056) (lf 819742003734659206) (lf 819742003734659206)) (lf 14161633475) (lf 3293453) (lf 810742497637990444)) (node (node (lf 2885984291) (lf 87970325725196) (lf 2885984291) (lf 2885984291)) (lf 5436465223) (lf 3162439) (lf 1053941275965325364))) (node (node (node (lf 73735) (lf 1144016568389894202) (lf 73735) (lf 73735)) (node (lf 16040452267) (lf 130852890460196) (lf 16040452267) (lf 16040452267)) (lf 17114587355) (lf 9060286488)) (node (node (lf 5436088337) (lf 128649974825032) (lf 5436088337) (lf 5436088337)) (lf 102816351084699) (lf 958563) (lf 102261024309272)) (node (node (lf 2214813717) (lf 936856482484977732) (lf 2214813717) (lf 2214813717)) (lf 13691822212) (lf 3490073) (lf 864785693971841068)) (node (node (lf 10773348923200854310916) (lf 130851279847436) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 14966972615) (lf 3293521) (lf 98962758172724))) (node (node (node (lf 106507) (lf 105559961960512) (lf 106507) (lf 106507)) (node (lf 1466419) (lf 7674737340853250474026) (lf 1466419) (lf 1466419)) (lf 15772442819) (lf 918833289358835764)) (node (node (lf 10134659219) (lf 1053954470105088076) (lf 10134659219) (lf 10134659219)) (lf 96114251527134608856825886) (lf 8523800631) (lf 6711476248)) (node (node (lf 6375596059) (lf 7674566185375712411656) (lf 6375596059) (lf 6375596059)) (lf 1663051) (lf 3457325) (lf 981879283209945132)) (node (node (lf 1450151) (lf 91269397528596) (lf 1450151) (lf 1450151)) (lf 114912791199888) (lf 3490145) (lf 837769593094619190))))) (node (node (node (node (node (lf 286725) (lf 864791190724673590) (lf 286725) (lf 286725)) (node (lf 1450121) (lf 111060607123476) (lf 1450121) (lf 1450121)) (lf 6107603027) (lf 3424613)) (node (node (lf 1269899) (lf 981890277923520576) (lf 1269899) (lf 1269899)) (node (lf 3691405331) (lf 7305793455477668479024) (lf 3691405331) (lf 3691405331)) (lf 1603345245797105700) (lf 102262098051083)) (node (node (lf 12013723795) (lf 119853479051348) (lf 12013723795) (lf 12013723795)) (lf 7084410014100092207262) (lf 1720444884563640414) (lf 112156629106712)) (node (node (lf 10805829783) (lf 6494019600652427411464) (lf 10805829783) (lf 10805829783)) (lf 120410416455883) (lf 3244337) (lf 94564845879340))) (node (node (node (lf 1597579) (lf 100062404050998) (lf 1597579) (lf 1597579)) (node (lf 26941055082509) (lf 91269800181786) (lf 26941055082509) (lf 26941055082509)) (lf 1728663) (lf 3441009)) (node (node (lf 385055) (lf 1144019866924924992) (lf 385055) (lf 385055)) (node (lf 12148170917) (lf 130855843250256) (lf 12148170917) (lf 12148170917)) (lf 130857656139946) (lf 9060515936)) (node (node (lf 1237015) (lf 139646433362004) (lf 1237015) (lf 1237015)) (lf 1597507) (lf 3514795) (lf 7516979224)) (node (node (lf 53330676293657) (lf 81373255860236) (lf 53330676293657) (lf 53330676293657)) (lf 1495239061920055308) (lf 3350935) (lf 8043645206227906461748))) (node (node (node (lf 10000343173) (lf 1053944574500208698) (lf 10000343173) (lf 10000343173)) (node (lf 3154468903) (lf 7674737335355692335136) (lf 3154468903) (lf 3154468903)) (lf 122060489244826) (lf 3506557)) (node (node (lf 1695919) (lf 119853613269064) (lf 1695919) (lf 1695919)) (lf 104465886920854) (lf 139654017663182) (lf 98963563118616)) (node (node (lf 1261025489527685140) (lf 128650377511012) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 46734412161093) (lf 3260687) (lf 837764093523214380)) (node (node (lf 15235063971) (lf 90169349013516) (lf 15235063971) (lf 15235063971)) (lf 7449731147) (lf 3342663) (lf 981883680853753908))) (node (node (node (lf 1237127) (lf 102262098395194) (lf 1237127) (lf 1237127)) (node (lf 1450033) (lf 107763280150566) (lf 1450033) (lf 1450033)) (lf 1144036915530023070) (lf 7516389383)) (node (node (lf 14026940557) (lf 139646433361992) (lf 14026940557) (lf 14026940557)) (lf 1581237) (lf 811059) (lf 105558753935384)) (node (node (lf 156132798840852) (lf 6272523563778688778248) (lf 156132798840852) (lf 156132798840852)) (lf 12027736546106405347334) (lf 3178785) (lf 94564711465004)) (node (node (lf 810742502000967812) (lf 84672327663636) (lf 810742502000967812) (lf 810742502000967812)) (lf 62128917192783) (lf 3490133) (lf 98962892423220)))) (node (node (node (node (lf 286739) (lf 100062403821622) (lf 286739) (lf 286739)) (node (lf 58827831861283) (lf 90170020102166) (lf 58827831861283) (lf 58827831861283)) (lf 1794259) (lf 3359079)) (node (node (lf 5167751181) (lf 105560633147456) (lf 5167751181) (lf 5167751181)) (node (lf 12148170899) (lf 130854635290686) (lf 12148170899) (lf 12148170899)) (lf 61029808136231) (lf 112155286896651)) (node (node (lf 1220629) (lf 6711672916) (lf 1220629) (lf 1220629)) (lf 9371810785588483047582) (lf 17114710238) (lf 6443139096)) (node (node (lf 12819095707) (lf 107761266884616) (lf 12819095707) (lf 12819095707)) (lf 129207314784459) (lf 3391797) (lf 819754095073476660))) (node (node (node (lf 7158066364012550996100) (lf 864793387868880954) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292621) (lf 91270202834976) (lf 97318390292621) (lf 97318390292621)) (lf 122059885166742) (lf 3359091)) (node (node (lf 1187975) (lf 112157031759944) (lf 1187975) (lf 1187975)) (node (lf 99517749035156) (lf 7674737351848366751806) (lf 99517749035156) (lf 99517749035156)) (lf 62129856929895) (lf 94563637493784)) (node (node (lf 10256524826167014998022) (lf 119854284439642) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 13356277955) (lf 3227913) (lf 139646433263640)) (node (node (lf 10805821584) (lf 6125012663782550487052) (lf 10805821584) (lf 10805821584)) (lf 114912724033677) (lf 3473729) (lf 864790092018352180))) (node (node (node (lf 11074117765) (lf 918836585276473402) (lf 11074117765) (lf 11074117765)) (node (lf 7449468967) (lf 7674611236765148987428) (lf 7449468967) (lf 7449468967)) (lf 1826911) (lf 3408255)) (node (node (lf 2214731789) (lf 6711672904) (lf 2214731789) (lf 2214731789)) (lf 1414164371814629402) (lf 1144045712696787118) (lf 100060390408216)) (node (node (lf 50031738740763) (lf 855771897982861344) (lf 50031738740763) (lf 50031738740763)) (lf 55531042021381) (lf 3211543) (lf 837764096207568940)) (node (node (lf 12013887651) (lf 93467883945996) (lf 12013887651) (lf 12013887651)) (lf 14027448523) (lf 3195211) (lf 98963563380788))) (node (node (node (lf 9739988966106397196292) (lf 1053944574903140410) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11215908654132681342992) (lf 122056931524646) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1585320401457250336) (lf 94567060275244)) (node (node (lf 11879587985) (lf 1053954470104957004) (lf 11879587985) (lf 11879587985)) (lf 1564735) (lf 1859763) (lf 105559961894936)) (node (node (lf 1302559) (lf 81372987424776) (lf 1302559) (lf 1302559)) (lf 44535120453701) (lf 3211559) (lf 918828888695078956)) (node (node (lf 10846928735012479320070) (lf 6051252713483388846100) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 62128917192777) (lf 3440987) (lf 98963563528244)))) (node (node (node (node (lf 1106053) (lf 918834386253217846) (lf 1106053) (lf 1106053)) (node (lf 8633859947400709554314) (lf 108861718052886) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 14698569875) (lf 3359083)) (node (node (lf 774698310208405636) (lf 981890278728876096) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550824099) (lf 122058944790596) (lf 12550824099) (lf 12550824099)) (lf 61030076604459) (lf 9060483144)) (node (node (lf 46732801155093) (lf 128649974808660) (lf 46732801155093) (lf 46732801155093)) (lf 175926223028272) (lf 3195139) (lf 7516880920)) (node (node (lf 14966841503) (lf 122054918258696) (lf 14966841503) (lf 14966841503)) (lf 8634058123378647646346) (lf 3522869) (lf 7527109350565335220276))) (node (node (node (lf 4630585349) (lf 864793389882146874) (lf 4630585349) (lf 4630585349)) (node (lf 97318390243469) (lf 104464342564896) (lf 97318390243469) (lf 97318390243469)) (lf 1558297154224275530) (lf 3449251)) (node (node (lf 1302667) (lf 6443139144) (lf 1302667) (lf 1302667)) (lf 11437512784544503578662) (lf 69826572574767) (lf 98960878764056)) (node (node (lf 100615985488019) (lf 128649974808672) (lf 100615985488019) (lf 100615985488019)) (lf 13624729795) (lf 3178765) (lf 810742495758942252)) (node (node (lf 12886220944) (lf 7305604284502109274124) (lf 12886220944) (lf 12886220944)) (lf 112713499443340) (lf 3178821) (lf 98962489540660))) (node (node (node (lf 13221798021) (lf 102261292957754) (lf 13221798021) (lf 13221798021)) (node (lf 16040468655) (lf 107763145932836) (lf 16040468655) (lf 16040468655)) (lf 105785658228184424664121374) (lf 3539327)) (node (node (lf 3288473609) (lf 128649974808648) (lf 3288473609) (lf 3288473609)) (lf 105015911276715) (lf 1657386792661942320) (lf 864793387331960856)) (node (node (lf 981886983952621706) (lf 13288513606) (lf 981886983952621706) (lf 981886983952621706)) (lf 112163408068740) (lf 3326231) (lf 8043645201829859950636)) (node (node (lf 55528894275619) (lf 108861046964236) (lf 55528894275619) (lf 55528894275619)) (lf 13893198023) (lf 3178833) (lf 981883681659109428))) (node (node (node (lf 9740205143287027277830) (lf 981890277923422272) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879686289) (lf 8781505956480817807402) (lf 11879686289) (lf 11879686289)) (lf 7181475939) (lf 98960878764039)) (node (node (lf 1543675923) (lf 112156897706060) (lf 1543675923) (lf 1543675923)) (lf 69823350956063) (lf 958549) (lf 5637734424)) (node (node (lf 6375612447) (lf 87970057289736) (lf 6375612447) (lf 6375612447)) (lf 1477224663142154308) (lf 3195179) (lf 94564845781036)) (node (node (lf 819750800901554310) (lf 7231844334202947633172) (lf 819750800901554310) (lf 819750800901554310)) (lf 101553901350691461298487312) (lf 3342687) (lf 837769591081353270)))) (node (node (node (node (lf 1597573) (lf 981884780768084022) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 87971265249306) (lf 1417261) (lf 1417261)) (lf 12544308434414017740820) (lf 3285391)) (node (node (lf 918828891447050372) (lf 105560633245760) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1387172460461703204) (lf 122059079008326) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 131407411962027) (lf 139647037456456)) (node (node (lf 12080816274) (lf 7517028436) (lf 12080816274) (lf 12080816274)) (lf 12953575585) (lf 3318163) (lf 1144034160575987736)) (node (node (lf 53330676293663) (lf 7674701293364533772296) (lf 53330676293663) (lf 53330676293663)) (lf 44535388921869) (lf 3391803) (lf 837768494254080052))) (node (node (node (lf 2483200005) (lf 981886979388538938) (lf 2483200005) (lf 2483200005)) (node (lf 3288719403) (lf 122056528871456) (lf 3288719403) (lf 3288719403)) (lf 122610245066907) (lf 3391869)) (node (node (lf 1433735) (lf 7516880968) (lf 1433735) (lf 1433735)) (lf 105015642742935) (lf 69826438291503) (lf 98962489376792)) (node (node (lf 18143619768341) (lf 139646433280096) (lf 18143619768341) (lf 18143619768341)) (lf 15235375299) (lf 3326221) (lf 810742498443296812)) (node (node (lf 3422855203) (lf 7010483400919983849484) (lf 3422855203) (lf 3422855203)) (lf 6376005711) (lf 3211591) (lf 98963563282484))) (node (node (node (lf 188423) (lf 981886979791339578) (lf 188423) (lf 188423)) (node (lf 12819226791) (lf 7305793448880598712356) (lf 12819226791) (lf 12819226791)) (lf 14967070879) (lf 9060384792)) (node (node (lf 5436219409) (lf 7517028424) (lf 5436219409) (lf 5436219409)) (lf 855786745484361882) (lf 958515) (lf 102261292744728)) (node (node (lf 2214813709) (lf 5460866824533992112136) (lf 2214813709) (lf 2214813709)) (lf 1630279) (lf 3391773) (lf 918828887084433452)) (node (node (lf 12148056227) (lf 82473304375316) (lf 12148056227) (lf 12148056227)) (lf 16040714439) (lf 3342673) (lf 98962892390452))) (node (node (node (lf 221195) (lf 105560633049152) (lf 221195) (lf 221195)) (node (lf 3691421747) (lf 104465416306736) (lf 3691421747) (lf 3691421747)) (lf 15772442787) (lf 98961684070411)) (node (node (lf 10403094675) (lf 112157703045196) (lf 10403094675) (lf 10403094675)) (lf 140200686117047) (lf 7986798647) (lf 6845693976)) (node (node (lf 4228112407) (lf 6272631650169745866760) (lf 4228112407) (lf 4228112407)) (lf 58829979623499) (lf 3506477) (lf 981879283478380588)) (node (node (lf 1368201) (lf 96766955749396) (lf 1368201) (lf 1368201)) (lf 114912791199888) (lf 3514795) (lf 837769593765707830))))) (node (node (node (node (node (lf 548869) (lf 864791190858891318) (lf 548869) (lf 548869)) (node (lf 96768164659336) (lf 114359142055956) (lf 96768164659336) (lf 96768164659336)) (lf 5704933395) (lf 3457381)) (node (node (lf 1400971) (lf 105559559405632) (lf 1400971) (lf 1400971)) (node (lf 12282405043) (lf 7674728336952530599984) (lf 12282405043) (lf 12282405043)) (lf 13134604253569890156580) (lf 105562176553024)) (node (node (lf 12013756563) (lf 119853613269076) (lf 12013756563) (lf 12013756563)) (lf 9371810785588751548590) (lf 1720444884563640382) (lf 112156897542168)) (node (node (lf 12819112095) (lf 7674611221371986198536) (lf 12819112095) (lf 12819112095)) (lf 129206509478091) (lf 3260721) (lf 94565516967980))) (node (node (node (lf 1335443) (lf 100063075139638) (lf 1335443) (lf 1335443)) (node (lf 1351106279510458380) (lf 107762474844186) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 1827015) (lf 3457393)) (node (node (lf 647199) (lf 112155823800392) (lf 647199) (lf 647199)) (node (lf 12148170901) (lf 7305793463174249873470) (lf 12148170901) (lf 12148170901)) (lf 130857655943338) (lf 7516979211)) (node (node (lf 30238247673875) (lf 119853479100506) (lf 30238247673875) (lf 30238247673875)) (lf 4765294659) (lf 3383707) (lf 6845923352)) (node (node (lf 53330676293649) (lf 7010429357724455305228) (lf 53330676293649) (lf 53330676293649)) (lf 114912724082885) (lf 3375425) (lf 864790090944610356))) (node (node (node (lf 11074084997) (lf 102262098165818) (lf 11074084997) (lf 11074084997)) (node (lf 4228243499) (lf 7674755349754201849888) (lf 4228243499) (lf 4228243499)) (lf 122060489179290) (lf 3539325)) (node (node (lf 7600842271574581133446) (lf 1053962166686400584) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 1531963) (lf 139654017663150) (lf 1144013269854748696)) (node (node (lf 1261025489527668744) (lf 1144042956669141092) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 55530505183301) (lf 3293455) (lf 837764094328520748)) (node (node (lf 11476983971) (lf 7674584201973245181964) (lf 11476983971) (lf 11476983971)) (lf 6375989319) (lf 3408201) (lf 98962489638964))) (node (node (node (lf 1368199) (lf 1144016568390025274) (lf 1368199) (lf 1368199)) (node (lf 62126769446959) (lf 108862791794726) (lf 62126769446959) (lf 62126769446959)) (lf 53332689952801) (lf 9060614168)) (node (node (lf 10805715081) (lf 112156629172300) (lf 10805715081) (lf 10805715081)) (lf 1581229) (lf 679987) (lf 981890277923356696)) (node (node (lf 156132798840844) (lf 6493884492663606050824) (lf 156132798840844) (lf 156132798840844)) (lf 12027736546106338197510) (lf 3244321) (lf 94565516771372)) (node (node (lf 1368103) (lf 7010456383720266088468) (lf 1368103) (lf 1368103)) (lf 53331750395977) (lf 3539285) (lf 1053941275965554740)))) (node (node (node (node (lf 548883) (lf 100063074910262) (lf 548883) (lf 548883)) (node (lf 90067113590792198824411146) (lf 91269531746326) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1728707) (lf 3408231)) (node (node (lf 81000834017446539126980612) (lf 1144019866924777536) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550856883) (lf 108864805060676) (lf 12550856883) (lf 12550856883)) (lf 13208400242012121219142) (lf 5637734407)) (node (node (lf 3556941843) (lf 6845890644) (lf 3556941843) (lf 3556941843)) (lf 9371806279240076607646) (lf 17114710206) (lf 6711574552)) (node (node (lf 14966579355) (lf 108860778528776) (lf 14966579355) (lf 14966579355)) (lf 8043708269824413548682) (lf 3424565) (lf 819754095744565300))) (node (node (node (lf 872488965) (lf 864793388674187322) (lf 872488965) (lf 872488965)) (node (lf 11611234469) (lf 6494019613846566944800) (lf 11611234469) (lf 11611234469)) (lf 1794139) (lf 3424627)) (node (node (lf 1302673) (lf 1053954470104891464) (lf 1302673) (lf 1302673)) (node (lf 1499191) (lf 8781587032269226901566) (lf 1499191) (lf 1499191)) (lf 69826572574827) (lf 94564442800152)) (node (node (lf 10256632912558071889926) (lf 1144034160576069722) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 13624713411) (lf 3260681) (lf 7517028376)) (node (node (lf 12886220958) (lf 84671790792716) (lf 12886220958) (lf 12886220958)) (lf 114362968260804) (lf 3506497) (lf 918833285130944564))) (node (node (node (lf 13221601413) (lf 918836586081779770) (lf 13221601413) (lf 13221601413)) (node (lf 7449600047) (lf 96768029491236) (lf 7449600047) (lf 7449600047)) (lf 69825498701915) (lf 3441023)) (node (node (lf 3288473613) (lf 6845890632) (lf 3288473613) (lf 3288473613)) (lf 1414164371814563866) (lf 62129856716849) (lf 100061195714584)) (node (node (lf 50031738707987) (lf 936836691275677728) (lf 50031738707987) (lf 50031738707987)) (lf 97926090784102505085681668) (lf 3227927) (lf 864785691287486508)) (node (node (lf 15235113123) (lf 96766418878476) (lf 15235113123) (lf 15235113123)) (lf 14027448519) (lf 3244363) (lf 1144013269855010868))) (node (node (node (lf 79791760533807327459983364) (lf 1144016568390123578) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11216124826914795126800) (lf 130853024677926) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 193520556703776) (lf 94564442800139)) (node (node (lf 14027071633) (lf 112157702914124) (lf 14027071633) (lf 14027071633)) (lf 35738356244535) (lf 1728691) (lf 105560632983576)) (node (node (lf 2214846491) (lf 82472499068936) (lf 2214846491) (lf 2214846491)) (lf 40136939708425) (lf 3260711) (lf 981879282807242796)) (node (node (lf 10847144907794593103878) (lf 6125039689778361270292) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 62128917192721) (lf 3162463) (lf 1144013269855158324)))) (node (node (node (node (lf 1138821) (lf 100062403919926) (lf 1138821) (lf 1138821)) (node (lf 8633913991695816810634) (lf 114359276273686) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 46734814781461) (lf 3391851)) (node (node (lf 918813498284261508) (lf 981890279399964736) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824083) (lf 130855037943876) (lf 12550824083) (lf 12550824083)) (lf 1630363545429098570) (lf 9060515912)) (node (node (lf 5704687637) (lf 7517012052) (lf 5704687637) (lf 5704687637)) (lf 175926223028256) (lf 3227907) (lf 139646433132568)) (node (node (lf 1318945) (lf 130851011411976) (lf 1318945) (lf 1318945)) (lf 8634058124478159274122) (lf 3408183) (lf 837768492375031860))) (node (node (node (lf 1409392645) (lf 864793390553235514) (lf 1409392645) (lf 1409392645)) (node (lf 11611185293) (lf 107762877497376) (lf 11611185293) (lf 11611185293)) (lf 1558297154224275482) (lf 3187075)) (node (node (lf 1433739) (lf 6711574600) (lf 1433739) (lf 1433739)) (lf 11437512784544503578646) (lf 69826438324327) (lf 918833285130780696)) (node (node (lf 12282159251) (lf 7517012064) (lf 12282159251) (lf 12282159251)) (lf 14161600707) (lf 3195149) (lf 810742496564248620)) (node (node (lf 1335331) (lf 6051252709085342334988) (lf 1335331) (lf 1335331)) (lf 114362968211596) (lf 3195205) (lf 98962757976116))) (node (node (node (lf 7231862348606289805445) (lf 102261427175482) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745452199) (lf 108862657576996) (lf 11745452199) (lf 11745452199)) (lf 12913288357932668928030) (lf 9060286475)) (node (node (lf 5435957257) (lf 7517012040) (lf 5435957257) (lf 5435957257)) (lf 105015911276699) (lf 202317723467824) (lf 102259413696536)) (node (node (lf 981886983751221386) (lf 13959602256) (lf 981886983751221386) (lf 981886983751221386)) (lf 112163408068740) (lf 3408153) (lf 864785693166534700)) (node (node (lf 55528894341157) (lf 111060070252556) (lf 55528894341157) (lf 55528894341157)) (lf 14966972619) (lf 3211601) (lf 981883682330198068))) (node (node (node (lf 9731907717) (lf 105559559307328) (lf 9731907717) (lf 9731907717)) (node (lf 12953460881) (lf 7305793452179133595690) (lf 12953460881) (lf 12953460881)) (lf 6778806339) (lf 98965106786356)) (node (node (lf 5570207763) (lf 112157031923788) (lf 5570207763) (lf 5570207763)) (lf 69823216705591) (lf 958517) (lf 119852807815192)) (node (node (lf 2080595991) (lf 7231844327605877866504) (lf 2080595991) (lf 2080595991)) (lf 1477224663142154248) (lf 3244331) (lf 94565516869676)) (node (node (lf 11879637157) (lf 7305631310497920057364) (lf 11879637157) (lf 11879637157)) (lf 101553901350691461298454544) (lf 3408225) (lf 837769591886659638)))) (node (node (node (node (lf 1204359) (lf 981884781841825846) (lf 1204359) (lf 1204359)) (node (lf 26941055131685) (lf 7010483408616565243930) (lf 26941055131685) (lf 26941055131685)) (lf 1531287650685190164) (lf 3309935)) (node (node (lf 253969) (lf 105559962189888) (lf 253969) (lf 253969)) (node (lf 1387172460461703188) (lf 130855172161606) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 131407411765419) (lf 9060483156)) (node (node (lf 98966046916740) (lf 139646433280084) (lf 98966046916740) (lf 98966046916740)) (lf 106115691323553) (lf 3416479) (lf 6711672856)) (node (node (lf 4362346521) (lf 8781505937789120135176) (lf 4362346521) (lf 4362346521)) (lf 42336231399437) (lf 3440955) (lf 864790089333997620))) (node (node (node (lf 4630683653) (lf 102261024423994) (lf 4630683653) (lf 4630683653)) (node (lf 3288719399) (lf 130852622024736) (lf 3288719399) (lf 3288719399)) (lf 122610245001371) (lf 3416479)) (node (node (lf 1695879) (lf 139646433132616) (lf 1695879) (lf 1695879)) (lf 104465887019174) (lf 110621361578709332567638062) (lf 98962757812248)) (node (node (lf 13745439023113) (lf 128649974825060) (lf 13745439023113) (lf 13745439023113)) (lf 1613893) (lf 3162383) (lf 819749695013699628)) (node (node (lf 2886000675) (lf 7231844329804901122060) (lf 2886000675) (lf 2886000675)) (lf 7449747535) (lf 3227975) (lf 1144013269854912564))) (node (node (node (lf 319495) (lf 981886980865081402) (lf 319495) (lf 319495)) (node (lf 16040452263) (lf 93469628776486) (lf 16040452263) (lf 16040452263)) (lf 140202699612367) (lf 9060483096)) (node (node (lf 9731940489) (lf 139646433280072) (lf 9731940489) (lf 9731940489)) (lf 1581243) (lf 974931) (lf 102262098051096)) (node (node (lf 1812111373) (lf 5682227753418909384712) (lf 1812111373) (lf 1812111373)) (lf 56630151028807) (lf 3440925) (lf 94563637723180)) (node (node (lf 12148121765) (lf 5903651739295679725588) (lf 12148121765) (lf 12148121765)) (lf 16040845519) (lf 3391829) (lf 1053941275965521972))) (node (node (node (lf 352267) (lf 1144019866924679232) (lf 352267) (lf 352267)) (node (lf 3959857203) (lf 108863462883376) (lf 3959857203) (lf 3959857203)) (lf 128658095751330) (lf 98963563118603)) (node (node (lf 12013707411) (lf 1144026463994675276) (lf 12013707411) (lf 12013707411)) (lf 140200551866551) (lf 3113076) (lf 7516782616)) (node (node (lf 6375596055) (lf 6493992579054663139336) (lf 6375596055) (lf 6375596055)) (lf 58829979639883) (lf 3522861) (lf 981879283612598316)) (node (node (lf 11879620745) (lf 104463537258516) (lf 11879620745) (lf 11879620745)) (lf 14027440272) (lf 3539297) (lf 864791188845625398))))))
set_option maxRecDepth 524288 in
private def p18471 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5dc07c812c8c8f0cb41ac46458baa0fc2321c04d16c918fe2858261061918e62f484348c6f01b4294854b0c3518d6590806c8c6716c418b433186660cc4278463182f6172a317c5fb08d115be07783fa826715bc57081328c53039404a440b80be2c72204c4090815187e06e8b5c841f01fc107461d81ae2d4a006c3bd0019186e0b88b4c8c2b01ec5a8407180b601c2036c05b00d901ce02d807280df016c037448789e6121a0f6c05f03d9023e03d808e842301fc108436380c20d8a1c1c08107050d86030836086cf01841b3436580c20d92099c05d026504b602e812c825f0174097413180ba04c2095c05d02550e060408380854313dc150429f89ee0a7a151c4f70545107e27a841e883b13d420e441b89ea106a20cc4f5083112262798488890713cc241448589e61212308c6350c5d181631a86108b3318d42cc45598c6a15622fec6350c09157631f855c8a2718cc28945cb8c6e2c8a164c637059116ce31b85ca8b6316cc2d845958b6616522bfc5b30afd158e2d985628bf717f42fd45e58bfa17922e9c5fd0ba517262fe85c88ac317f42b046138c52186a306c6290c25174631485d08c0f18a430345f58c9618522f9c64b0c1916962d285f48bbb16942ee45b98b4a16e22dbc5f30c3d15a630e856885f318e417c456b8c7216da28dc6390ad513fe32384fe8a2f191427f45158c8613fa274c63109d1004e28d80128a27145c00942f98a2a004a164c513002505e61648179048e0be20dfc05f037d2cfe27b8b3e8b6b021c2da422f810e08ba5b5c0eb158d0e3e044838e813b020c04e4099810602621c8c08907210e56044839483eb019c0fa421b810e086a109c087042508560438214842f021c10b4ab9810e2ae210cc08704310dae034836a8277019409d40978106025a04ac0830129026e041809a956702145594153810a054a0a8c08502a1055e042815696d301242f74b3784c22cda592c06516492d9e23d802c8af718a42bd4b6581c2020c11b809496c711945b0c40d0891168e2f985a29577021c55d4ac580922b125afc25b09991516219862c83df017c0f740a98a8a02a25aec37116b7133c1f942458b7614a20dfc245037d2d662de85cd8c7217321c9c08907252d5e07681ac96ab0af4187439781120e5a5a9c37307e10016159800496a300bc0474b4f8baa0fca2a4c549015114fe054853f0c6e14a40384b4d80b605040964acb88ce2b2a595c52d0bb12c8e29f80a8963b2c740f7457180b615c22c2c52d0b0901d6069805b00e915c6019806c8a63016c58a400d88ce0fda002c05b0a6217cc2b881ed001a0014591453180b614c42a98b2a9697016c0a081308acb02a42b281a8964f004c0548b270a2915e62f985789693064415f4b47818a0ffa2e2c5a50b8915062a080a8959702a41fb8acb0a7d2d162968538841f0b241074b4384a60c2a5a0c2f10629167631f859c965f17742d2853c8bd7020c0718235165d178631f85ea8b3717842cd45478a8e02a22efc63f0bbd2cfe13f829e967b09fc14ec4f705392cee0c6830e967303845894b3787a6031a596c0df165906ae07381aa8ae718dc2b9452d8c6614b259ac64b0b352c5e07781b28a6f18e429b4abd962e09ba316c4e909fe2af43164b33956a1802598cadb09092cbe02680948aeb18e42ba4b2d8106010c04a45438a8602a22dfc6330b7d2cae036800302552ca604483cd018d16262c480a88a9f18cc2a745898a8a2b84095451d8a3a1622589c0831625152e31b854a962b01b40548b150a5116ee31b85ba964f18e42a04565962a15920aac08502a9146605485430a32153c0964b2581f604ea2a8c5510c3a15ba591c12b00da2c862a586370a512c6e0438b1a963f14742b8452788ea125c29386148c2f193431f8616963b15c4054851d0a8d2c6e12c8216837f06fc0f64b1984da2c5e0548581162b18dc29f4b1380960252313c4d30a47148c313430989f20c1e324850682b302140ac41cb8612030418341c98392072c2784b11961611a2587c1a108d52c3616684e7086d2c060a581648b1b18fc2c6463d89fe11b4580863c8c931924293c5270c7718ec27f4b0b8a3e17da584c1c500592bfe27b8afe960f13ec2844b05834a0c5a2f0c5270b4e0c5a290c5e10a42190632084fe9607177c580c63f0bed2b6614f858f89fe2b642c74aff83462bf618b8afb8b52147e28f863d09fd18be31784e895f3157c2adc6350bc11496292855a8bd3192c2f44af795e213c257ac55f15e718d42c74af1804e00a423f45b584b2084a205c40508160d3c00985b50c6e144a577c38d075d100628284d10c92192c31043f987f202cc2004aed89f60bcc15a4aeb803200a41aa422f838208bc1094ac9866a2b22574c08907aa0cd41cb4ae781f60462572c0b3018606b2571c5c115c318742a84adf817202fc0164add89e6122456dc4ff0c0a2b6631a8640838b070c0e284f095af0f7c0634ad587720fd2569c0e715a306140d645ef81ce01e60318078836b18dc2f741af836a02bc0d743d187a20ffa567c0c103612b361f885bb159718dc2ea4ac981120f541c74ac7879e0ffa562c06301d601e2561c4ff062a18f431f85a8958310d455fc4ff0bd22af6325863a9577096c10b4ab9838e084a301c63f0c052ade1be8438956b192c3244ab38212054a558c26909ad) (ReplayFast.packedGroup 6 0x1a454d46a5844a023a2d2c407002a01a4547440786e2005405f80ad00d20ffc20345498a92169422946a1837207b2010c4b1091d0056010801506b11a7e21889e48d2b13bc216465f834611ba32ec1d70546305424445838a36160a32bca4106e2290a329c9eb13ee05744d440098b8216fc5708543001204b2002c24b0009102e5098141146d101e54d83ef86de2a4a1f2c3e51446057c4e043e582c2056c4da42c9871a128a142c1b9081507a619583808337066c4b5895d02ba25a20cdc19b12c2057c4b8419b82c2056c4af412983ae122202ccc63131d007e329801f00b1049e239848280b3197c32d401f803e005402c8c55023e1974032806313b901660318021002a317c0cd835900b21a5434f82c90d49016601080150ca60d64032806300b2101c32b86810d221a5c34c81eb03d21a6c1f783e512de263409481270509101e1f680630d421aa4164c34913190a161a68343164d066e32980d718be0194010801506b2319432b86950d021a4434b86990d3613f40f581e908e60f945fb84f500b200d41a180710a52172c164819b050a101c628846a98cf04a40938b2697ef284c5d8814117ed31960348c6386e20dcc5474c5f98be02ec056806700ca283c0a081ad1459318629485bb06c1317e03380631305199e08a841e8cbf197c1f6866697672ecc5e345858b0a09ba200c4f9096210024eec66313ba25b40328063141704f44b749dd80ca198c03189748cc7198c0a0814313b9198e4f8813f1415194e329865d817602b40d646538cba02fc05683ff0cc518be284862f0ca531761798b07062a316e2d8865498b303d428c4c57943e2cfa62ac06700ca314e14382c298a318442fc466380ca018c50b8993028228ea32ec65b0cbe198c32e8ba9985e2ea2627c0ad07fd313629785c106e20d84003806e881708fc2054c4b89d613bc0e8424d837209340f74b5187e22d442ec4c498086037c03c4c4787ba0daa5aac25d16a9311605980b10a161332621c32f071d310612180cf0a8510f621e8158987f01740bf8546970b103c19e84f0870b0e145c24c3d87b2126c19e8390987717d42c54487890e044408b870e890f1afc08987c886b70d241ad841d09c6139c2438c15053d0d6e2f185e70c0e16541ad4c3989ca0a8261bc4750905138626f84e1181130d617e8510986710342218bbd085930c61a38482985f0d245d8441789c6105c2434c2d871a0ed22e8c08d074b14542e883a48c3311d430c84969857113c21a4c29895a11e424b4c2785e60c5a4cbca97132e0dbc54f4c0f89ee303a612c98314ca0dbc5334c2394be29a424a8a6e984317f43124bb39766182a165c4f505060bdc16549cd844a273260fcb0b08d5307617b8a7498370d2c2414c1993e227940ae89a4982f121460ac6070b21304e13e829e9823075c4d549a193da05744d04bbb977613fa607c58f16793036202841a9817101408a8c098836301e14f8a1f8b2a179a4f9c5150a4613424dec5151363181c24146278c4e14524d3c9b1134e27cc0af89bc936326c450f4c05880a2afe55f843698070ffc1d94c0184fe2b625ffc089010a2d825fec4ab094d2fee2028ba5974a19024f3c5210831135626a851f0c4526c64f381611361269e0ad815d134d0f6e1ed836a861312dc18442cb841618ec59a82ca97f307340e784f097ef17dc2354bf5973e0e5a5f9c0810786172a04cc0e3045a02625f8c18d17df0b640a84bed89f2141a5f5c0ed17d3061c0634be781da2f960c480c6845709441158be38382084a5f0c18717a92f7e023807897bb09a45614b8997120d825edc3dd0a192f6619c836a97af061c18280b103652f56129830497a7021c12c80c697a303540364bcf820e056228cc05d0a312f3602a802c979708f40dd821f04212ef61ea8bbc9793063416c8259060916ae57985aa94eb082c2578a74978f11cc2424bc5892217cc3004bc388d62f062fd8652824703f40a8411d8246006408e4bbf8aba17da1fec0e507f92ef619a836a9777158c0b44619890617f430c4bb989ea148420f4bb7972e2e421adc2a109ca121a1a9c353003a0d6a5dac5150a46135a5d9c59505392ec62ef86030906138c20c42b784fa0bcc15b4baf850e0ab25d6c59f15e62cfa5d5c38d08852ea62fb8468974f10142f6c5ed174b156c20d4ba384b20c2a5d0c1a508dd2e7e2068444844f09a41134b9d8ac22e6e08b816897330cfc1d74b978ac613fa168c4f70c7609fc59a82d0972b09fc1684b93838208525c8c07d00f6068c0b34439880a10e259dc25905b22cea5c7c08301c2031a274c4910c1a13a204bc04f012d2e3612280709717033c1cf803b011d2e26122806e970f010c04b4b8588b22e0e20684429703062c081815096ff062c09d4b7d81a200ec1d0808e96cf05440aa8109088515460c2831f03650cde23e8b66837f0ce419b84f082570acc07a81bf0aa204aa5bdc3cf06d52de61de85ca9627038c5894b77898214325bac27316592dce239848696e3032c017806c95af065456b4b6f864e0d8259bc19100ca2cda5b6c33106b12d9615d84f095af098456b4013825a2b840094b4f80560d5a2dbc5cb169d0c3618782df061912fe2db84be96472c8c1824b5d8b1e0a725a9c1c503c92d462968070969b0cb41b54b2384c214321b1c32706c52c760c88b248c97)) (q (ReplayFast.packedGroup 6 0x9545f34d65889e2c1a6b1c085011211226b0cbbd16f60eba6afc1370585322e6a48c8a9abb13bc1604c3b89da0b02567c2c3058207cc18546c985e21b22538c1950615292e0588ace9417014c08f46638cc625d4505896c893330ec24c49cd94e227345254d55811235526adc2f1059935666a48b63881a13c2223cb63088d094612882550949294e128821293a329f44e8822514a5355e0c681589aab0cbc0164d5384b2086a6a8c33b071d133613084cc856f13ec15b4a8985e20c5a543c28709e126264c48a8706de2a223fac2f10fe9353e05880af06153536145828d005935261488d489a77019c05e8d3a9a9710942784d49852600b26a3c411052613c2370c2ef0dc1200641782f71001351609c842c9a8716643274d4181fe04042784d3f8166030c0d94d3d85e22fb269dc06501760c2c16247c18f820f9c3de466d802a19b2597c39b16a115fe59783f486b704541ad42298afe08a2324c2f30c922fb269cc34b069222a265ac4ad1969307e2798c1e9a6f07740f1802c9a5b11842864cb589e6147c31d8cb50c4617d4269821f1a5934560d28afc9a2334442c5463986960d2445846018c72180218ac60b0c0616c431183151a2a134a69ac5fd0bf12f0e5e185089a670fac4b54d31822a31e663c86409a5f13cc28f4d2d88ea12622bfc57f0c1534ae27b81d719e7190457985fd053a13942424c9789ea2c425eec26917ba147c176862319e6143a5d4c3ed175130be1f68c2f192d34a627983ed19ad349e2878d2587be1442691c01b004e047a690c1151a11347e2798cb487470fa41d14d1d8096047a68dc115180d3466255844d0a1918ae31584689a2f09a426a8ac31a2b12ac176850e9a27005434d440f881e13c2313c2690c4d135613484d49a2317a421b4cf787d633da687c8ef07da229a315c5fb0c5534361f583e71179188625785068be717cc3104d0b87ae0e42684c27d15b1341e22685108637069418d4d0584d22ed2601c083011202ac05c8c029a070fac1f687ae87270e4c680c3d707b2143267fc479095a126267ec295052e00b2657ccaf076933ee1da80e507fd33e61288214956f18ec2f48ab699ef0f9c3b345058c92141267ac1a319d605aa679c4ab09a533c62588cef84d2134a57dcafb063533b60d1846a99d713dc5cb4ad989ee2b62674c4f31995337e59683b68c2f0bcc5614497892e185c66f4ce789ea147a672c34b069222ba671c1150835338602a835899bf12dc27c850499bb10144f34c37869630dc2f1841899b7044c3634b5d84fa13dc5ae4c07980e107a661ccc30c11331627a8cc499b330541514cd7834a25aa4f3c4f513cd33561328ac2982f305c6674c378c0e30da668c4f719a1334e026809c99a3075c65a4ccf84fa0a72666c1490889125e23c84b7092d332e23a89bc999316541504cc7802a1a02662c5170b1e0a7c2f284e70839330e2f2841e99830cf423f4cbf82922e7a65ecb9702c932ee17f85109973068c1f3896a996f0cd41ea83908cab068c48646338c66195265ac47516612eee03e807b177532ce1e683fe9963068c0cf871e995f0e5c1e683b6995b06844b54cab81fa046234ec0150d391a1e00a8686972b052c5ca4ca9831a0c2a653c029003a047a652c27d0541328e207802c8a0f13ec17985069943045c600c4f71801327e2f28608993b0f6412d821b00560e5a64dc18b0206054a64cc0ef07fd30ae23989bc974f2e9c61545218a42107264bc62309a1325627c84b10a09324e49084b11235324625784b711b9323e25784b71239323625784b70fd930ae2028c2a991710442784c89882204dc21645b781ba16da18ccafb0631321e256891e978b2f144704c85822e2e925f6c4b117d9320e0c180c69903005433b4c7f83421baa63ec1a318f70fb44b54257834605920e3c1c704ae086a63ccaf30ab6106c273829e977713d408b8bba989b068c4b54b5181ae2d42010c4f90041310606b8c4c97d701ec620412b82fa04aa30fc3bf0c3d154607685508d4b00e43524b7f84a62faa107c247041d003606d800c87030ee41c049e5831e2792169c18f05a5270607189c096ab06445aa4ab985e62c1a31fc1950c7d29ee0818b7e8c2b032c30a443d831e10f2117c259045d29e612b8ab8930f29ec53c836f130d31de02681e498eb01f403f8b9498e702c4059821500560e42638c3df04b6031a637c28f057d31b617e850e98d7038404a4c6980160d82632c4ef0585317e1ec825b093e1322628c3df032a142c2324c4f88b62e7a5fbc051024117461a585d097a32f1446f84ad11c52f1625884af11b52e1e3db8117116d10f6084843c83db06e412581ec9483037c5c34a238e06068447349eb808a03ec08d4123831e048a1c0c32907360e024f2c3d7087e11924eec47b0716128a263c03117a1131626280c5098d272e2398bc709622f124e0c22d136b013c04a49a9864e0eec5be853912f716fc1b04979809201e24bbc27d0c5925c62ef85f708dd25be2b681ec92d72c2c23742d3887e054a117c2d3045d25860b8896092d301ec04089ca92c3036428c495f82e2257607a812c8d5305fc0964637889a007a203c269063500160be8004817f03d40a180d3006218da00ac0bf015a0ffc203801500d2018c4c7898d06da264a2d2c97712f60db44bc4407817e313c2d28373080e) (ReplayFast.packedGroup 6 0xa040878ad89c1f13cc27a88b69b1b0e3409184150236014c0258c2c804311cc64a8d8d0041383625484a304b6132a705c4b11841381e02983589b6b36d40df473f8e7e381a704c27f0541381e39a810d0ebe381c63c4d1599b22f1a679c4290a211cfe355873f05ca1d3a5c2ca2d141e05044c1476784ba07d239fc7670ebe381c39f828705c21d143b18dff034a2be43b0840d02462d8c5c2847f071a33cc626473f8e7e381c17087450ec60bbc68a4e0789e61d92698c47318352e9627a8ba48c0711cc3014b2188b6193e2068baa8c07193432786030c0a2c82679c3ed07d61d72586c4f719e523be27b8d308c7318e445e834711dd000e1dd80028bc319342ce85e1161938160a88157031e110a701c053194e0d62700c08b044227326ffc01b004e046a6fec7b70f5e0d2c3d84dfb80a62db23e5c7cb0226045c36047cb8e2204443e54b239646144243fc2ef05ee21fa6fccddf077631826fbc20b19fd328e0808ca2948f03f40a949c3948e0e7c4e14df581fa060c0a94df39a9a13c26f8c02b0426086412d89dc887b0b6421e42298452121261ccc390909137e26f8ba49bdf0edc1d9832f072d37b608981110f9937ae08981110f892f9604483d717c937a650b8a07027e264a399cd5d08591cbe0c189bc892f1ccc39784970e61315e014838e984311cc6104a3381e20f42518c117145f315c20f4495833e09a45188a33092a28ba6f3c3af0c520ed2602c4f518092fa61de81810b951b561308be88da7047433146c98d921b4c17982f70da92de606d8b789bcb013c6aa4de3898a132c1ec84a89bc3119c22b4dc3806a0dcc6e14ddf86e2370a1b1c3bb06da0d8a038c0c900e137760778ddb87a60ffa6ecc32d188d2fce0ba8bf29baf127c4f1407395c214bc0394dd58b7e360a6e9c49d09e12fd61ec849b17e92b2e0ba8aca9ba30efc12785429b9f0fc41cc8ac908a710bc229400980120d826e6c36d16dd07b615981ec9b970cd46234dc997f2086a6e3c0d70a7d2f361dc832907050f761308c4707ba009406345b7899e16da565c3bd159509be267826e975b05cc12085ca8b870cc45e6424d975a12342e18b1f0499371600c85ee9b87035c0384c1987920d925d6c48d064e0f241b348f3975a35ea433c8670e59228e38388f311d2220c6b8884c90d734bc24348679232219c57c892e9053004460c480791120bc442a4805900e21ac177882a8ff720a445182ef10cd1fe63fc880505ee20ca3fcc2f305e21fe2378c80705e60bc43fd46e1884613c2369c6c90dc21bc2364c6c90da537062f687169b7b269c6de8dbf802227c26dec313002227f26ddc18d0215336e19783588d971464004800f06c11b2636486ca8bdb045c66d4435880a17b421a444788ca111c0634db9820e05425cbc0eb1ad91fd617987f490b7206c42d82ef111d2bee172811c946b006c01583589433068c58049ff87d611ba4f6c19f197927862028113083526fe13f8c0a93732e5c58049b7937e2ae2223c0b9016a022404284468a4f13cc29349a1946a05045084985827e27fa4bfc9a113c1259e4db8a1902be27b24b2c1a315f5194e0af89b887cb0f94329496392ca25fc4b1821f12cd25fe110822312fd25f60448087095125964b2897d044a26126dbc40d089536d60158029053136760148413089311246ce84429b67116c2864db1968a1852097c12f00d92c865e3849103a6079c103412f81ea2c840974daf81ea04ba122c2451b0507be11f81ee9b5b0eb404b4dab83ea081a6d4c17d12b9186e06b861a9acf0e745a8431584d20c52692c4f315b5048e22481230885322e25589f2969f006c5a7457181aa15c262dc04b013926f607381ac935f322c01648a587be359a300c4630a21160e2068d5088ef035411e81bb0066087c136858303b102a602d80d5047a02a21a0c40508ea0d2c241837d0c01076e27a84f70d7100464528da9135d001e1128011000e15b429b851b0d4a076c23b8341137926b607e8101088922960b089ae906b05840ad89ac900f229441a82f7100d309e06580709443131469284c893c7096c10d49bf98b6309a4d9c9b302be056c4df49b39366058451049a393c6268a4f7c9e902ba27d24f1c9e302ba27ba4d7c9bb02b626ba6d4c15f1439161e2b485869b4f2fe41094da5885e054a6d1cbf90b69159612085649b4300bc0374d9f85060b326cec18f02a106ce073818503652b9e0228ae69b37011408f4d0b865e342a6ccc38d0891161606a858500e1365e02a81e49b2b044c20f4d9387ae0e3a6c8c3e9068e30862688c2109050e1e1ff83870769363e17681e7057d3636306865096672fb45998bc6963303741de8b189b1701546aa43fd87520ff25c1c45b170536260c181509b0f03745ad453f80b614fa6c2c17f12b9360e1e0832b06c1085e10b8213039e128a6c0c10305a535fe1768d0695eb2bd40b24d7d893e0e426bdc27f059935e608b8ad89aef045c20f4c9d881a116c21649cb89f2272a620c3bb1881257e09e895e98cf127c64e46a5819e1a924bbc4f712ed2e2602e8c668b1301742c4400980ba002230dc373006a01ba001c14118820dc4570861b001e000c5c44d7582262e926b9c05315d6046a6b8c19f15f135be28682610a2135b602280789ad7045c59f4d6995ea2cfa57cc4050226106c57c8b009acf))) (q (q (ReplayFast.packedGroup 6 0x96c53580c104762a2c552817d05660744263c15f1455074605f8a07142e03d4170815505ca07442c483c50796166a1edc9d9140e02fc0af8a2b03060b940e884c714e608845038037019e14e40478399017e057c51582e11b12060c0aa80290032285c02e83db153618cc24b817f154610fc5508b8b06ae2a4a319c3c70782166e551843f15410f6e0148bbd07b62d9a263c52d0b36131c4c9459b830606aa0e8c1ab1bd102fe5038a3b017e05844ec40bf85ca0ba451d82e105362cb44c9804d14b20ab45d7828b017e02c405780e304260c145408a7315160c4c23b40bf85d20134156828d175e28ec1728a07142e04f4170809b03a2056c5158db9031a0b4c54585110d910136026809501c228ec50382e1017e285c5c0815b145502fe07080df1476281c05f89928ac736e46ce80bb07123532036c03101a6050c03644dd8276061451d449780fe08f42a1447d81e20ffa22bc1e916b2360a21bc34b1986306a20ec63317d907461d989b5075d055e2398c30819b11f40e84091892e1acc04882e905c60b9c066841d034606bc08e8157022227c20abc1a309ee10dc22b811709ba1b5c366814b02ad137620281a30836179c2ef85630bee286423783ed0dbd115e37a8c7d0e2910de0d1827d086e166c36c4437880a045c604441d819a0ba424b809105ce068c0d7811d09ba27c20ccc1af13e1033604882e305d2125c35982e7043a0334481885d1182078449340cd819a214c08b81af023a1b6c0cf89f0819b052c066819904e30444386419984e21c32066c14b080a045c2428d6b0332162c2c985e9166a15842f28439086e37345cd841d07860e7c01d80cd08ae06d429a44978d66024417384971122226c4438405022e226423988770692146c20e449781220b9c35982e3092e20c4442889303c221d224bc2e705c6125c35984f7105e1b9408881a11371125e35984f7092d1e4650f8c0c8d67024417482e305ce1e5c3d187a50f4e1e44359879b83422be23cbc2e305d202443cb879d0fc21f5c3e681a315f21b122cdc14b0b351e5e3f1819f0fa21e6c3cc87970f260fb44b889e08fa31f8c0cf888f159e13cc28b8c7d0ac21f42567c7d315f21f22447c88f0f651f8e35a86bd03b631f23e8c7d10fc62c02544c4f3069230aa4efc18f02a9156e2ad8c0c911f1ed43d886b503462be22cdc2ef0b36095a196c32d10932f6c1b547c38fea21220abc9df0213055c08480290f851f8e3e381130d791f0e0aa80c3031e0dac6a247a1889a113c288888e8f2b17dc2d481a5160a35fc23545ed85e22bf22d3c5ed1b8204443e7459d89da13ac09b810a890b052c08b84848b0f052c6888b3e8a1303641368587035113766f5870b022e1aea24bc405190909c659f819f15e90336066808e84af0bbc6cf409185c62e7c17182e901220b9c13882570f2a1e5c3cd82750f25095e17382e9012209c424b84f705c6145c2fd84ff0ac60b9c41788531c22095a24bc117074b13dc63c425799da32fc12b427184e20e9424b8ce70b5213743e187bf04ea1f8a26eca89033e068c35e44978f9e1f1c17881a315122bf42d485a709b213742ce8ab50a1232fc6ad43a58f421e9c3d1879f04eb339c2fb84f5068a0f9c5dc846f02c20e92138c27f09ee35e460084ff0b6204446e086e50e1a068c544409389ea13dc3d1409185ce0b8c1748d3b035e04743fd838507121034619844d08ba007c6b4827116c2024c04886631892080c0fe823917f211fc70a84f100320a62048c2e305ce103417487fb1a7630cc22e8385089a007c1388d6916c2024c0e581af023a02440e3c6c9134d024e6b182e305ce071c567409185c634ec20687fb186611746b48b6106f6113424b801f098a08dc62482e3081a11746b48b61070a09c41c48d6305ce081c0e4827508fe024404983a9088e356412e86c914fb2a2c53e84cf151935a66dc8af702a134ee1c2840d05c62eac6cc845d1b72054400c8b6d185a2bbc04883fe83c30d2451841c785ce0b8c69d8389071a35240e3809303c208e25cfc40d08b636cc6278b9f08860f645c08bd9085912166b484849c23045c08886d8997f113465f4ba39c222e7a0e3cba3038e0b1270ac239040e086c058807884eb07ec0e38238848f092c1238a5e84e309c413a84469c271c940d186ee9c2330f42214b9f881a116c627851109e206346dc47fb88522e045cf47f98ff21fea6e6c2f11af537262778dc897b711845ed4d9d820e055a478c3ed07d223c24d0c0ef13412fd619e8bf4969705c45a5438987123672054c07f0151361e1df8d8683d30f040f44dad87362f326d0c3bb1b9935d60658da0984f00bc61343fd879a0ff264fc0e51b5926a61b689a8982b038404b4b0980a22c225e9c18d17a51fc612d849f1725016602c8a9a8fcf099c25984d289c714544f3860709c6120a3efc51f07da17dc4f98d1908d11eee25889f28d871b0c3f385f68d871f7c36181a10fe211bc1f687ba8fcf34bc3f34bfb89ea2fea58ac1f309912afe0a58abe95b713d46ba45038a0613424d0c3d30da915b6279847315b630c228dcc9f0905121608b81648503013c1d941d983ae2eca098c485182a3822087c9a11315017e065802f00da14a42a585bb00f6016c0bf83c70d522c54007813103d60d9a003c1b900be089401c807b0ada001c28d82f903b2) (ReplayFast.packedGroup 6 0x2f1c46e4131880a145431d86070bd22cd40a58abf087211341bd850d0a2212ac17689f3059a0f842728b990905048646b887917ba1d9205dc83d108e20b420280bb190a1e4a05dc2e917ba1d1204ec4fd0c21006e00d809d115220e445780bb10e222bc45688ab116232d409040bb914e383c45885170ac2145429186130c0e22ac346868b115a12b436d87e7196a2f1c6148cff13e6134c1a1834d0eba074c1bf8209041a099406e82390262022c60284dd02cd027600d8e0f013a05344598d390175053604e814f029a22f41be8527095a22e210fcd0d1169053e04e801b1176339436d88da813b006c0a78e0f013a22da0a7c845108220ec41e814d86960df41a08d190c3104c60a6814f164d02ee66588c6813b2354461840502962ada046c405186d006e707801b011a027445888a7115622b423980bb10e204c4090c2e70eb902ee45481490a2a18ec6028523166a1134286851109560bb46778d7b0eba0ba43d7409d8176027443988b71172383c048865b0ebd027605d88b7003622e445e88b3011a0524707863b01222cd43af83370c4e139c255809d0a1d02ee05d834b043e156c05dc01b0292383c46188d70c76301466e85e9089a10e4114850c813b0bb4166408d852e20e200dc0bb09be13ac00d88a9115a20e4707808d10e20b9c31b875c811b22c431d8b35094612a425582090c4e1d741748b950f5d006e14b80bb09be100c7078273024222cc45e88b7117202443af833710e614843af84c317c6084c172801b0f62027404643378db6345c1cd8414824304841a5855b043d048614b8e0f1186048419b8878824302ec26f827305ce0484290c4210a19048626182130036009c090429790820a5c41d44df9aa20f5c5bb433d83222c8a14bc34b052d0cde37d814b022627b210fc6db118902ee70780bb06f634041c7833d09e209ec10f88a9107222c445388ab115a101423983370eba1054438813185ca1ebc0eb8117026110563138d1915810cde45588ad08e622a445384051c1e0ba419b8dfd0c5a045c26f421f9a020e3c19e801d0056105410f88b3107622f4048875f116e383c25284ab0c4e21cc172809d0f620794046c08d0296304210fce0f043e230c4628d391855087e2ad821e866f0ba419b421f880a34041c7801d0052383c46b866d0eca148443c81218eca0b945c38121013a087a336c2e9170e2e9220acd01071e00ac24f850f012216d205dc0bb012209cc458875d115a105443886379156383c28a8607178e075c17287ae882b383c31b4273812209cc70784150ab622f43af863710e622e432dc5150c0e2f1c0eb82e50f6118de28f862317fa33ba2adc34b19b9105620a87648a43345c1f588cc882b22dc42084a70956105417287b7170e02340a58b9b0ab6157a20ac8d71c1e189c43c43378db61ee408b8520852f1b6c42140bb8176143c5fc84c30122084a139c8c31166231469c86da84530e6c64540bb84b202441098217039a374a056c25101c609e2034c6b503ae1bea033c06309e1019614b82890231018e00a833680bf00540ee8d3708f6105200fc2d902a9005605682e5003e02ec056806700c6081c1328273017601a4033806500c60054640866d0d2e1a640eb84731a2a08a45068a571492260409f805e817718dc05d81d300d2019400f844d085a100c00a865b0d221a0433b811519c6287c65240bb8176007a328cd25178d02ee22680ba8c6f0b94056460386de291218ac3bb06c1077e217838e813f027c03740bd88e626c205dc06900ce0194632842c815b1a1c0568c5500ca019c161827b002a0b1417680630d2e19dc34c84f31766074c66a8206815b331c3438063015a13ec00a869b0d2e02ec28386510a46134c13286030d3102ee2588698815b1a7434380bd015a019c03180151a261a0434c869703be081c13c82e3017618dc59141df83a62f1c3058595199e32040ef83150cd90b2616484eb17551b6e2798c2a8d9713c416d8da68d93128c254825b1b4d1ace12c8dc88c8b191441c83eb108d19161f383ed109d190e1ce8614887710ec4bf4633875e2902318c085190510ee4b3816102b626aa10fc08d1349002e10f89c480131b2c005800887af10ec1eb8d5089bb119c26e40b5816a0b8418545eb881e26ba20ac4f108271054209802c87ef0efc26783f6863f03b418f827887470d1c1d145b7930a262a2cdc3d91af916260438c708ae301f431844dd8772036c5f98644898f063416b8db887b722b4475834911f108ae05780c307fd083e52689c7044229420e8c1d7181d04ae15e8766817f37b408b86c4809b0efc2db4005940e0b840028b8114560ba405f8baf009a057c4ec40bf85d20b840028a07017e0414156804d13b22e0426340bf85c200145c08a2b140e056c26e400582562a040e880bf142e0b8417482e50c8631ac5968a59175e00644c98de91b1228ac0028bd7151500162b885290ae603540028a6b14f229cc0dd821f041d04ae0e880bf142e0b8450385eb055a2ebc17482e505162cb45298de914e62f84545812b03f629aa0fbc50f114a14420e8c0bf05c2281c4ec81d1055a0a346c484c683a3077c50380bf142e0b840e88a81045607dc5398a6b07b616240958a8a8b13061c18f825318a60c121edc1ff1bd1074650389d900f6285c17080cf07b6070453c8be30b6a)) (q (ReplayFast.packedGroup 6 0x13cc348894c8b13194c2328589018a20d2329c0c1015e20d2315c62b1519055e239848302ae0d24329881305de22020e3c1cb035e071a379ca3307a2081c05881f48ca31fe43288612886f0fe40e58521021e1bcc37a86f90df60d2c554428990f221c443d843710e5086e144821b1be220523c4c4f31661085e1b58c47177a031410b45d19c1e0fe433187890df21aac37d85d10de520ee06080af04f120e62d586ec906b09e46d5482f94f2081a416c4c11a591d36358874d0eee1e1c3cd8780902b13b41c5821a9023084c3d1480f89de0654207480592fa0dfa3ffc47b0f2e2b7c265438b871612a23fec4f309ea245a318c4ad0c611fd648b8c0d12591f8e5dc89108edb235446d88e11666238a165c84d102a23ec3b682cb11fd1f8620988e88b6f16dc5084789843e37a437a45e78bce1e223e8c82110c224d43c18c1d1271179e2f388268c7b24dc1a48910868f0d1c1a488e68bcf252448b85e7128902e60418089015602e431e47c3964a10b2345c0350d151c163e1870506de0dcc55647c3955226641b88aa688ef0f940cd836f1366269423b815d13d111de4fa836f13ed083e4b1820f06e60dc45428a7708ee2972107c9631312261c23b820e8f4f00a41ac46f98dfe1bcc1f586f88e0b266c1b6899c87cf0f9c39283e90e091c263d389828de304fc50a462b8c561bc21f3c3e707da1c223d9cdc70a7e032c4ec47a794ce0dc453547a39bc612923cec25b04251e5e25284a70112018a3c9c029003a046a3b1c0b1018206b23b0c3cf08f91d76018802f134918ae5e8875c89af034c0d443ef87da135a02cc0590c560fbc4c941ef8372001c0f7475f90aa082c3b9475d99222392315cc6306da263226bc62b09ad1d4e12a84c88e8b2b9464c4729985e34645d447219986049a37bc3ed1959138e1a484f509c51bc65e288e2886f044c2398436811b1d54046875284bb097436fc25f0a1d1886310872a8dab23a41f5890c8d67045c08886e48d3b090458c469b923623b40ab88ba8b3f167c08d40bf817e37b438a46998ea622344458df7105d1a5e202892a8d27006c45f4691996231fc44c43f797b62f6206ec0dd07ed19d61de86748007034c001401f831a007a18fc253063d1a3e00d88d88d1b0b54359404d84860132345c3711bf11a1e1328e0082471034091468181b22eb233bc17516f119d60ba8de08cdb012c657465b86920d1c381465386920d1c42540b5816e02d231ec3ff0761188639486eb0c421cb231bc1a108dd18c625789428c5b09f43fe461989d613b408581938326064428846138de22012308c9a3106a194c50d45eb80a200b22f4c117180d179e16588648bc3350408d45c3870a110a2d5c19f03461c822cfcaf11a8116465788d46842f085c2534589815e02cc232420d8602031a08cc20d1abe046213bc2770645156e59e85ab1681087e10f88a68a4f06844ff42f785ee3594227814b0bc1148629087ff0a4221fc41645218f860bbc3fa881089bf2fe410c4485837e0daa223ca210a1d10e60cf84068827104c20ac415073a0e6c4e9441595220e844eb441393b22a841cf8a9282b3355c3008158808314346b780411645103e0c8842c881303a403c40418186132200dc01b05be010200ac0150b110f7600a8630870b0054209437f802a17aa1bec015161107de00a81f6869b00544d04343802a2f4a1a0c01517c90cde00a8ca2863300546f942cf802a0f72166c01516510a8600a8de4852f00542e14283802a362a139c0150da9096600a844684af00544524239802a3552114c0151ab1086e00a8d4c841b00546a44209802a34da0eac01519f9074600a8be682d700545bf4165802a2e3a0a7c01515ad031e00a80c6805b00540164041808221cc00d8e0f0dea22f40cf851f0b52101c171875e8083383c020887910ee1b8c0d0811315b6145c60f8403080a15842268875199a0592020c14f0081059e31e8d1913e50106707864115e6006c0d7811d02ce1ad408b8c130d9a0a3c17f80411975059e70785170ac2067c0898cbd02d60524045819f1b7d053e170801a829b11ec207413186961bca05dccb70895006e00d80bb1642116c1c28db31ade1322090c26912c902ee00d845b003610345d1850c813b32dc21640698436278c12c850e8037006c034883b116e0b943d882e703a21d7a034c09d003602ec090813100d21ecc3b086f704fe04540eb82a10b22181c5e388c480d3006c04e80bb024204c4034879b13c2044c3da87630bce09fc0eb8cc880d31aac35a8069022e1e44704413191861edc4df86fa82430b9400d40bb908220f43a2840505ca1e4c36b81d7022a338c2f185e70c0e165461c409d85ce006a020c4290581006e00d83991c1e0274459883b117a22dc05d87b104fe1a3c349814b0c8218ec2fe8b35059a0bb4288844d11722afc36d8bc70082075420440bb9c1e0ba43af8bdd10e5027600d8e0f0176383c04e812119421eca090ce0f013a04c443e87bd02421bfa098ce0f013a0e64707814b080a145431d8abf0a4617a459a844d0872143428884ab05da27cc2698d7b059e08f43cf867509ba2bf2090c19f09090276174809d119221d43b082690c4e12ac28782ed0632067c37b409d880a0484098887d029a203c141814b04ae167c46e8473013905362028515174a181c0868baf03a6) (ReplayFast.packedGroup 6 0x122408082e5055a0a2c290814d00d6312400d800504ea13cc2fa4005803600142b186390b6d00160d783f9000a13cc27a8304800b0fe428f85170b8e179400283e706ee27cc1bc843b049a1842002c00507da23c41f489e111cd05362908653040e2c8c230875317aa143a080cb9f054a0a1c416814d06d604041a9801b07f220245d742a5905a0a943c9836b0b4a3274080c79306d60b941a9801b07f20e3c2b6827500b2011408d8079020202c46d384a7095616222d2cb1d19e515b6086835300360fe417284c3008a27ac08d85e100f2040423880b1085a369c22684a7095615b42da8639090618242f285fb083e33b4488456d835e228c34885630b4a0fa44a744c3835e09e434885ab0ada138c51142a5973e0a92182c5e70daa253a152c2e5091220b40d7801b054a31241028203055a13bc27686c909aa0e3c252801d0956130c03c80af060a36f42c48274854b20b41a9801b07f217f4152814d06d601622fec35300360fe415684ef09da1b2456480588beb18ec28a84e30bea181c34c869a8bcf13cc27a865504e9174648b890d0daa256c62645b789c61fda13ac889113209d4441458989c622342c484e3100116d627984e30c4e27cc3b58cf70ee1169628f86230b4a24dc65c88fc8b4b134431383ed0f0516262718d911101158e4328917125a35c4395418d88222bda05dc45b081a2c8c288842d031a02ea085c619021610a45914527936627bc4d2452183ea1d9c36f44df95762c6c2874447860a111a26acda318ce143a244c155031f06340c78510870b0f9c37c420f8066377a091cb631982048a05ac0b5070a1222046c20f0ea21d5c0468758898b07e423dc1e303ba0a1c172880505860afc23d8137016a08221d1c28705862d241d144a983e60e2e24487fb0581018e031838b00590d5e53c85b514a60d5c1624489995229c4222447781d6081a1d1c287057e0b945d782e116860e8a1edcb331b1e272a1d9c30103e60afa1d1c2c306af27ac103431988e6124217bc41b120e222c42b8a19121d0b363a387751a7a1de2165c3270d150a9e293888084f3169432b83730c05098e05580e300ae0c6212fc04919b60eca098c6f502621bea128c7931c0d086612882788397138c26a87110e2e12c438a410f813a0e1c103409b85ca0b84174809b03a6077408782190ca221140e5875f098a179c24487d10d2231ea087c10f01360a940f182ab05d20b841728b6d03a6097c70784890a2a181c1318c2d0c522bba131cbc71086203446288df05ee233a12fc1d30ca20ce40e584a9045618a40ab8c2d01de03ac0aa8476821f026c0ee81d305ca0b840e582e907f2043c10c84c50ca20d4c1d1879d0bce12243e8884f07da0b2c1a28aa8821f0ba404d83f903c607740e982e505c2072c0878521074619042fe8339095212241ed8692821f0d5c575823908f61ffa04dc25f054e0ab404d8c03098a13bc17082e909be0b940e58521021e2cb410281fd04c6071c0248b690ac6269a0e3c3b7076a08ac07582cc821f0a9c156809b04be131417282e103960ba429084ef09be1d7c146828b0c56043c290865302a2072c0d7813b0b6e071c5b083ab134d071e2c481c7085a013c323410f8a4218ec55a865302a2072c0d7813b021e16dc379842d038e358400e862884bf0a9c156828b09da026c60182e905c20b9410d807704be20442528251105d01de596804900ee055a1b4ccb307690a9e153809b05d20b841728dfb0f2637fc1b4847f09e21784206866c86d30e1c3c98d611bfe363419b8368870f2cb45cb83b686d3194c2c487c2866f300c27583371022012c0588157870e0eda04ecb1304f203c41db409b85ca0ba4170809b06d20ab4277828b051a072c1fc8157074618ec55a8353035e02743098653021e04ec2e84613835e072c59689a6813b2e0470289e50139043e26287050c2610ac3fc810f09c618843684369854e026c1b487931bfe11fc37043a389e60e8c3fe40b780c602dc043879681370ba417282e103960ce40d7852106d20ab4276828b051a204405880c1013605444d3436985ca0b840e58521035e0ba41fc810d1bfe0da459689eb040a011408d807902021274216844d0fc6274439f47e390261f8c1f38a8a8fc7147c2fb8a7d161e10de31e87e286d30d4c1fc81cb0e0a194c592843686732ef410b833906d2383212fc49d101620d412f82068d5b1c3421a871889ab205438a86ad09aa1b92427c8551232245453a87728ff31fe46478c92909b244c48c84b1122d212e47288c911a22e9c45e44178a2a2ee44f38607082d211e23d838b9be20e2a3ffce0d018a204224ec0b10166132a05bc4c500c6127405b87fe9017095413c4809840601623afc4f30ebd1fe64928c871245122646988d70d1e202c324887887b712245e3834b07b51a4e70788b9117a1a4c439864910111fde2798ce91856246a309c99f15560dcc55745218ff21fdc2908a890c25211668f8add0f121db41a48473123520f627986411a3e2b742fe8ce50d352006239888a8fef216c40082f105e61fda3afc4f512a61d7c48a479d88ea347c3b6447589e619042fe8789178e11d449d869b04ea24021d1c4f50daa25620abc5210ff2184c6928156868f0e8c1a3812711ed12a61018704894712a43ce84a28177109c05d481589e613d43874813835e)))) (q (q (q (ReplayFast.packedGroup 6 0x9b208dc11b14150a9e46681a510f10a962d581a111350a860d0819f11390a664c88995086225ca148c1c1000a0792146c11717710a2e0eb8b7285130e845668362819f033c24b427987720e6c30e427581d6037c1d8426385ae0a62130c2d7179d093600c87a68473094c2874219847e086208ccca7023108be0be853e84370f4c2654219800e1a82013c0270032079210bca67078e29b2106c0bf0b4e1eec3e54209817e169c25887ca840312741ff41f389ea13dc3d841e388d22f0464a41dd8962251a0e5c4f509ee1f220cac36907f106462128b6482b30a4c6af408d8f4602345f1820682af04e40c48732819b0a440f881c517f2033208dc11b175d014602881e4829b3234361413585fe31ba098c04906b104ae5a28c2682472d3c57582a0821f09fc316410b81220baa084c47303ae1e22080c4730962124205dc7070e1e0d1437d40b78cb604c205ac00516a502b606d8aca813b08e42e1409b9b622dc203bc24106261422034cb2d038d017e181820c80832fe4034400585c2001402080b500bd001602f804101360a1c12882e9032229e40f987931bfe0434172800502020e1c0918d610f460cdc05b804b076a0edc0ab837b09360f846a78077013a02b42798517162202ec2f284e3181a21d205dc7a1110902b634886eb112620cc57c8888813b22445fd888680ef094408680771c1e1cfc682884a80ef265c03b85630ffa10dc66b81ca80ef0a24348884d10ce2e94258869680bf010404d828705d2001402f8baf03ba078c2c88c0304e9010602082ab008237fc03b82e9050e0ecc1098005045e1e4c128810d00360b946b08387021e0274056804b0216167a056c287045e0ed41db837b07c202ec0568109089a04d417784f316210426288850d025612ac2168403032a0a9a05dc1af0212113421480ba8213079c0d785110a1a04ac255842d080605343fe874d12c604244b58cd71c25053626886230c4a15742ef851f0c0a0bdc26c84db0921042e08681af0236178409b8c891876113428584a706f6042c05682ef09e601641f08b11026b224421a8886821701641f08629017702ec3fe874d12c62c44084c7250c7a102a05dc0bb07de11a464b82690bee34bc3b940bb8d5a02ec279851f0c462ac43a587711ae21dea05dc861124e35c4486407780820aac03b40ad911a20dc37788970f36227203bc2e9008237fc1728077054a167a03bc0411bfe14843c9825105ca006c10b8077008a194c1038b231466016203bc00505ca09e4058810e808300141748041050e2ebc5cf810903ba078c601824d04e9010617482e5035e006c03b81d303c6080410180ad09be0104226845b08c610a42138489088e198c05883d1012a016419f8359065e0c1440a81af026a098405d8563082e1c5205dc1af15ba1a4463d82cc815b01dc0f182e9000a0b944238b210912300c104821b0822042c278407785d2001417282ad05162e7c03b8041029a11842318b2d088e37bc05883fe80ef0ba41728b9f000a300c156828d02b20a2c29084ed09de06bc00d884700c620b4364836b00ee135405d8207094a1134214863f043202b43318263067e04d4182c6e50dd21bac5d486ee85df226444483ed192d0b3649a871f092a1e0a153cba511110a262798bb509c618ec1348ab5059909e604a8156832b13cc27189f3111904d64d38815026a30ac2718710826b1b7417786d08247026c1438005175e0e8c0f881230b3e1e4c029866c816f046c07d82c10616065419c8d4480bf026c1438baf00be07740f1880509d602dc2ce8155026a36ec160427586fe00b40318cc10666379a126c59d06fd08be5908389081a11fc278421f815601e205dc511101e2c8a002c2e1000902d60fc8190800b001404d80bb016a0a1c20682e509520642080c40d071502d604d828716c610345d781dd00be1644660844880bf026c5ff8baf03c6077414382e508f6017c0f98137016a0b0205dc005013602ec6ff81010f2611fc1ca83f905ca0ba462d810d06a62a1c2018ba50ff21f843fb84f3107a1204117419181360aac1d14101800a026c26280bb000a026c3c98dff05ca0ba462d810d07460d5c0f9808d042e11c40fe824d094e0dec1c780c30616064427984f510260404403886683230fe408683530a3e145c28a85f70c46174c2f28607032209d431c827902620a2439f821f156109e632d8349068e130c15342758a2e17940d783f906a61a443fa88a304f234cc466424d88e20fe41a984ab187a08bc279824d1c1d08be1fc83530a3e145c28a85f70bca181c0c8822f0c7227cc10f85b50b11087e098821f13c234e2117c3f906a61a443fa88a3049a27fc46641919772120c2e8888881770d4c002809b05ca0a1c5d781d303c602ec0d783f903f2080c41e82c3057e1a4421582ed10ce09e43b68e0f0612234a080c5e71c1d02ee0fc82c3057e08bc0c8830b018a09843cb8c57094d02360f881f31021001617482e50536040400d835307f2137c0028287173e02ec62d859f1bfe1e4c155804508fe2a1c3708d4b18ca130c0fd808c817704040028b9f07260b941fc8353003609d45d7400582020b9405d80050556167c6ff82a5808a053205dc45b01760cf4288400585ca0fe41a9801b02020e4c002827583a6334c23a824d835e228c34882750ac60fa44e18a42800b) (ReplayFast.packedGroup 6 0x7e0708a2d00c200b453583bd01de17642ea85bf003e31a433b401f81c62984121823d14de297c24f801f046631ca00fc0df130600b40e78a6a800300b45358a6d077a000400f8a69066a02944e480df01c6260c5308243047a0b4c5378a5f0bb2166c29681cf87560aa2052ca6d0002007c534802d14d60ef405285390a7a14b42ee82d314c203b407481cf130502965368001003e29a419a80ab014a260c07480e714c228b4121823d14de297c2cd849f07322ba43528161149227ec4d681c10bd5029600f8a69005a29ac1de833d14c203b4052433d81de0b4c2ec83398a5a309a052c01f14d202940168a6b077a03bc06481cf0a5214cc0da85dd1b9d0cde0ae8a24839f01ac0778336803f00b453583bd01de073c2ec85d70a5a173400f8a6101c603b407489c913060cde1b48d74803f00b45358241047a298c52f801f066e299200fc381085e10c400f8a24866f02cc5a642a99b8629920e7c0ef005a29ac06483f1073a0e6c4e48a6501c6298412182a8800300b45358a6d077a03bc0e789c901be038c070898314c2000406e82d314de29a46ec827914c900064c18a2d005a29ac07780c906d20002169c0ef005a29ac06483f107320b4a000c05b0bb217542968677000201ba169cac901de00b453580dd14de30f45b141cf805a29ac53683bd01de032403d842b141e01740bf81ce85533764537426d930600bc0168a6b077a03bc6b341cf8b9615242ea842f07e20e641ce8ac914d103be077802d14d602cc0e78dd914ca10ac2138339177a283c53680e901be039c534841512d2017453089c9145a04b429a85b3036a19dc6d68675047a124c2808b5f14bd073e07780b314de0cdc0e78a6d005a29ac1df80c906e6260c07480df01ce29844e48a2d099e0e8409684670afd073e21380ef805a29ac064870914ce03a406f80e700c20eec1b68a61139228b4532807b04da14d429b807114de090c2a08677055101c60748a6100c200b453583bb01ce28b406f89c900f609b429a868114c616cc02481cf00e229b40778a6903d210bc62840ef81d229840738a2d01be272403d868114c60cbc19e8a5f05a603ba038c0e7145a05d4038433d893e3112169c57300f600b453580b3047a2f2c0ae867709262894536843f072d073e01681cf14d509b6024812d039f0e641ce8a6902df0cbc1aa412d8d4a03be1018a4880e300b453583bb00c201c453480df139201ec0738a2d01d229840648203149200e411280ef0a6a023c0b083991ae627ea077c0c90b9608f462f8a5e80e3037c4e480e914c200b453583bb016602c41ce832b0406292435285350b660e0c24984c8805b039407589c9130600b45b8816f14de03ac0778a2d01ca27240788a61019202cc05885290a5614b42d9853700e20d5c0b089fb025a29b40e78dd914ca311c5de84c9064a29a4249839f07860e0a0e7c98300b600bc03d8c25042e014c34080cf14c6297c0e78a490d4a0e640ae8aeb17e228920e7c35307320a4410e808e825b260c0178427184a014c1fc83990d4a023c524821d04420a4452f40fd9bb2299a038c0ef145a0d5c038812d14d203f41bc412d81de28b40b78a6f06ae372c03840fd81de28b406480f114c203944e480eb130605844fd852900b602bc5f98241047a298c52f815d144a03f45f7407194ce14a42a5802d02de29bc075898300b603944e480f114c201c41e0821714d210a4507864b025a289407982d280e314a42dd852d019e297c1b08b6f1b060c945328a69074e166a016c0eb1306016c07289c9005e01ec0778a2d01e2298405780ab170a050c18589fb01f610ac2148a67042e29b40ba826d00e214a429685bb0d02033c5b7836114c6297c53283250322073c029802c84db03ac4c180ef145a2e140a189fb085603ec6128005141505be075898301ca272401780ef019209b41bb8a6d067a30940b7806f06c710a45c2416f867a299c1e4837714da03c4530824301d6260c02d80e5139201ec0778a2d019214a41b185cb02de28921bcc42714d90dde13680f114c2090c25580eb1306016c07289c9005e01ec0778a2d01920f2c0ba8beb0b7e14b41758c250a6203ac077836988562e12175c9831aea2e1421582eb14cd0d8e29585370a5209b453280f114c2090c075898300b603944e4802f00f603bc51680c906c61a042e58a6302e2283c0818365073e36045344365811e08845f88a5e86c70f241e28a67177a29a2136c0ef145a09b41abc175055305c453682978852283a136c33d14ce0f240788a61048603ac4c1805b01ca2724017807b01de28b406480af01562fac2e5852d0b0214c40368b85061609b44fd8425026e29240e282970552282a1a3c16113f50cf60788a61048603ac4c180e5139200bc03d80ef145a0324213842b14da2e141e581750a610ce64c18a6b0e120dcc19bcb4d14c90c2e5168983170a050c59289fa8613068c38642a18542384a152c2a510710c161d383f8860710fc6c941cb89e6072a17bc7ab0d8206943ee42ef89720e0a175cb6f06ca2a5c2468a6485d3296c541822513b50b8645e86ff000a23bc3de42b589f60ad46a18b0685bb04543ca82d78b1a177c14f84e719c5082e1058499167d087e00b821e859b1d740374229845204ea0eac1d505b90ab603080810782150a155c23f0d4109b606c8225033e)) (q (ReplayFast.packedGroup 6 0x39c4c1802f01da29840168a6b001229b41de80ef184e1ecc2958241048608f429b8a6314de297c34682d50426127c10e864314d1029605780b1016605944e4807b01ce260c01780ed14c200b4535800914da0ef407780c91492309c3d982250a56090c11e853714de297c321808f036a29a2032c009000213bc222802d14d6002453683bd000202bc08384c702a2298c16d828f0302297c03289c901be038c070898314c228b40548467062615a418584d680cb000408380af02a20b6c52f807f098e298c123800914da0604052898301ce28b40b089fb008a0192052c02d14d6002453683bd01de00bc6e340718856283a029c0a514d1013600084ed09de02c410e8221009900260298009084e299a004c00914ca037c08d89c880a70024532802d14d6260c21382cb14cd00260168a6b00120efc1dd80fd14dd01363658a5e801300040168a6b009a109c2148a67141e014c004898318822b8432584c7144900260298a6701de032407480e714c228b40b88009048601c2029c00100a6039c0678a2c80a700044c1813f0159013653180ab016602c40268a2d03a2298412080531392039c4c1802f00f603bc0648429045e283a026ca63000203bc0648173009a260c0748a610482109c2148a67141e0024067c13d015b27ec00280ff14150136016804d14d5014e0168a6b01be03844c18a2d009b109c0298a668093291c51240018002013453380ad1392033c0248a65023700b453583a101d22984077811b14de361c2eb85370259046e030802d14d60eec1d0812b14c6046c628412b81ce28b40748a6100f61a0429a812c823700b453583a101de10bc08d8a25087e115c534411b81ce0574516407180e229ba024c0cf00922db2067c0ad139200b4535804d14ce000407780b3015e02c40558983019e28b40e8811b02de05dc532812b14d2006c232842f08ad05de0168a6b0776113407780c9064e309c017852b0a6615ac2ee8351183e0fc20b7ca611492073c5a286a482570cbc670411b815a260c4e480ef06720e6400080ad139200b4535839d14d20e84532832f0606289468583d7015602cc058804d14ce033c51681d114c20eec030842909e2283c24d817717d629ba067c983005a014c53540ad805a29ac000804d14ce037c4c180e1145a014e2148003141d013621380018166000400f848514cd007e05780b1016600b45358a6d08ce28b40b289c901ce260c01780ed14c203bc00f8a69009a0fac0568a6f0486161453583a114ca298410e82250442292452f80550521013600f8a69015e02c4059802d14d6119c5168165139201ec073898300b603b453083bd01de014c10e82250442292452f87f1172629bc2498243099e013430f8451097e176a029c0af016202cc0168a6b08ce28b40b289c901ce260c077812b0c29007e0168a6b08ce28b40768a61015e02c405981651392039c4c183bd01de0cac00f86431baa14e200fc02d14d60e7407780b1043a08941108a4914be2e4c24983830672173a000ca6d0002299c00f89c900a628b407380a504da29a2052c0e7130600bc052802d14d60ef40778b51015b03b453080e7130601ec030802d14d60ef407780c9016602bc0558399074206d461e8a6514be0cbc621823d0722124c05685770aea15e42968541187e073c0bd8a0f00aa28940818228815b088411e806104222f2c0db8a4905060ce4067817b02fe28940818a0e80a701ec030802d14d60ef407780c902ea02b433b85430baa014c1f8898307320e741d08a6914ca01240b740ad814a00b453583bd01de02b44c180e914c2090411e8a6314be046c2ec85d70b7e14dc0e28d8314d107160168a6b036a1a9452481c11bae0b6419b41b587320e842cd832f14c9046e077802d14d603241f8839d18be29a2056c175005a29ac1de80ef019202cc02985d90be20fc41cc839d074229a453284531885014e035819701de00b453580af015616fc2968d75170a050c18589fb01f610946d0831514ca0c94029837d02350296030802d14d60ef407780c914de029453080ed145a02b4534832b073a0fc426e85d90bae07142e682ee815b29bc0528a6101d203b4516806101de00b453580ad041e00342ec85d5038a06d425e8674841f029453080ed145a05d40168a6b077a03bc06480b3096612d41448a65038a17642f883f108aa0e642178c42838b03bc2df8c18815b260c516817500f600b453583bd01de032433b85430a5217542df8d7507e2050c1cc89fb05d6014c0b740a580f601840168a6b077a03bc06480b30486133c06e80ad0bb2175c2ea8a2d0a5a14dc2e58be90ae2039c0e7817f14c628944c1826d141e00bc534810306ca0e641d08a650b060714141401f8002299c536801f14d2037c4c1802d14d629b4077820f014a2992107c3bd006a2cba052ca6906560384516817501c62984030802d14d60ef407780c9014a297c4bd8496814b013c53480df005a29ac05281cf04620a420e7c983041e2922052c32b005a29ac1de80ef18c1007e0708a2d02ea038c5308061005a29ac1de80ef0192007c29485330a5a16ec2ee8497014a0fc406e8a5f064a0e642cd8a6e803f0384516817501c62984030802d14d60ef407780c9003e0fc406e839914de317c52f8497039e16fc05241cf864e048c53240a581de00b453583bd06c1) (ReplayFast.packedGroup 6 0xcac2df802d062a29aa01dc02d009227240068a65009e020c0078a6b08ce036c0ba844d000629a400f89fb001200042b385d903522b540ad8267012a2894530822d046a040c64d809d1896110a01ac02d009227240068a65001e29ac23380db02ea00244a8803514c200ec2a78567035227041238ac28077007c4af89fa806b007c4fd800f005a29ac23380db000629a41e1803507ea01d42ec4035803e27ec07a800f005a29ac23380db02ea002413381a90ace153c354400d805a01244e4800f14d6119c0018a69001200344c1833f0c6500b600f89fb006a01dc01d8a67005a3124612403b80022b1a016c02d001e05d40018a6900de3754156402d8142007c4fd807714ca00fc0018a69001200b45078043130610ac5338c250075010e0168a0f009a0004120823d0486298c52f8a6f010e2cda016c0a30476000c534807714ca0ca400f89fb007e003c1e181750102002407a895f002615342e6805b130601244e48043005a2982021c043036e000c53481ff149206ec52f822d013208541cc8493070500b6120823d0486298c52f802d14dd016e570852f00b501de00f89fb02c2327c4e4400f94da109c0078079009201dc384407994da019600083d0801f29b42138a67000629a400f89fb0852360c03c8a0e8007003c516800300922722001c065075229ac0018a6500120224294861b1892260a03ccae312bd01960328a6b000629940048a411306186c0448528801f003c4e48079079a0ea42b7407980f229aa045c42f072d01e60018a6500120224294861b00f2260a044c00314ca16ec2a58da114ce109c01b8a6c80f3003c03bcc491391003e00f89fb001e057c3978a24801f022c03d801f13f6002400089830196057c512800f07aa0cd4213842b07ba29b4507823b01ea05fc28c83cb188e29ba007c9830006299400f89fb0012299c61282cd0a5216ec2a58b6f014e085c4ae82968007003c00189c880df034c06c8983009b0814530403b848a01ba01bc01f13f60024215803a801f0eac0914003977a000c53583a700c9000e000800312f2260a001c01f13f601245168053065e299c02680d10012007c4fd803700de14cc2ee83bb0a5216ec1b0800f0006283c0c5842914da018403d8089000201dc1ec80c704e608ec5f48a6280ef299c1dd8009003e27ec01b80d100de14a4030807b14de01dc531824f17d101de004801f13f600dc068806f0a661774296855114c203745f5801b08a21c02001c00918822b841dd8089003e27ec00080030c9636a43548a2d144a298c53683410606053c129839914de2d6c530404d87c2007c4fd870918922da402689c880eb153c4af406d80f6007c4fd8009000203d40bf851904760f740264065879a00041fd405b803e01b44fd4049803e0d1a016c001010e007c4fd834d07a628b41a1802c80773614507400d8c362cac13c4009801229ac0068a2d000208ac0d640098076299c0308009001a28b400081ad035e05b40c18189030e0c445128a6d14c601f40248b2d16ea087434e8a60809300345168001035a061450781af0012260c09f89fb05ce2ce201dc009189200240068a2d007627ec0488b38807700ec4c1404781f6282a004c00914ca00044bc800914ca260c002800d145a000470189fb027e2b44507403b827e01c2004c9c901a200041d0800906da0dcc5338983040601e41028a49003a298411286a5188e14ec537851d048609ba004c9c9074200ec19f83e1008e01940048049011229a41d88329069e001401180170cf6047c08a89fa809309944c1805b0742034403d800d145a25440248dc30a5614cc29685370bba18541f9821d16ae145418f816d0a46298c6e884d28013011c4c189c90b720022032c047130629844e48339074214e42e785d90c2a1a946c3821d044229245378a5f03821fc412d821514d2124c5e640479392019400e804714920e841028a610d4a14e429e85bf0bba361c5378c471b42299a032c00100f101261df83bd14de095c536400d800200344c18049141e04f46b689fa809300344c1804914d600044bc8a650856080c1028a671892292453089c9044a26a2024c00d13062e5c62489fb006b05844e4402d82b62892006c19700d62e14215800c803f001408e400d80d6065c1b1821714ce050c4fd8b8501f6034c0028a0b14ca309401a8b8d16dd00262998c26800302ac0578001003e28b402489c901be260c0048143061627ec143804b0231002602489c901be260c02d80e314c20024536801f145a05d40168a6b08ce01941de800101de032405780a514be023c10e807500ee14a4297853314c615a42ee82610352003451282670ae1029602d8175077a125c2968074811f01244e480df1306016c0718a61001229b400f8a2d02ea00b45358467077a000427684ef019202c40e682130d960b545128a6300fa0c4c2b24049811e27ec00f8a2d00ca02bc0ae8048811f007c026c1611459007e05980af0162059407689c914c202944fd801f009a014e0af8a24803f007c29c80af016202cc0b289c901ce260c0178065005a29ac0648b7d0c86023c5328a690732310a00fc0a513f602bc05880b302ca27240738983001229b407785bf0a5a35d409f8a0f0856299c00f8d8300a50296032800914da37d4512817b000202940e180af016202cc0b289c900f6))) (q (q (ReplayFast.packedGroup 6 0x684279801b18f62482005c9cd00f6002c4e740ad98ee01444d240ab89f212c423986070c1a2f1c15584908127223400286e510e6000c04986f68153118c20786008143000c01b802d022a28ba01ec0a112dd004e009803c814f004c58c40a580262582051c0131711028600982f8813f004c2a3409d80262af204ccd030f81025e0eb8c16812b14040064089925a0036006808912110036006808900061c2c6948084811f13cc3ef408989c60212006c089011e0214002800d110a1e943aa834903ae04a4304860b0bca165400287a5110a0a742738418801b001404a87c50ede0b7c483800d10a10256042807f000a1ca404b8037010a02541ad4097810a01fc3948718812b021403f872903ae1dea047c089010a00143eb89090f020d2409486090bca35da044c08905ce225a044c08905ce02144428349112a049c30485e50cce1b9a044c08500fe00143e28729006d021600d807f91961c7449780050fb2242c1a486670bc602f4498407d822a0b5a03dc9cd0d0e088c5274041834a000a009c005002602240428013000a33ac33940138122010400980050cd1004e0208091010a0a6c33781a30cb206bc088807d00f626ec50e801313e10106002807f008200ac33084f7176d0106002867f033e01f403d811102c6157c2b08af30b5e0a8c3538041063501fe03d807f044e15f42bd85610b5a2e4421c86608113021403e807b0ce62e6c3444087822a000a042c2df000a02143418bbb0ce10216043807d00f602240428037005619e40898077177e05a2044c0850cf9021e34280050d4601f403d867f18ea2e742d0408580fa01fc168407380e600da041cb831aad02060c489bc80f302c45a3407787da18da03ac16b03ed01ce59f802c80e3095411c406f86121b9202ac055016901b608a8cc480cb1b7403084e30db10186170806105ce1aac16f86d705ca00ac13f803f03b21bf2030c6e300c2006c3808005005613dc32486fc80c31b8c04886ab04d20014015801b00ca1b5c366828f0e0200fc0eb806080cb1c0435586e30ab6075c01f406187b61bf201ec51f0c9a16a4320859905e6185c18b826b0079016e172802a80a73364145404d8f22304a025c10704c501260c381568087045c202814b0b0e35fc4794041844a33d201fc03f10f20b943db82df108209fc56c803f10f20b945c3403f800a233401f81a305c207cc28f85a9080e0b8c3b2403f90821a3c17881f306222bf415386fa807b09f42838ab916ba2bb41e58175050900ee17e82be806f1ed400184e30fb500b6431883f10c22a24001402b8d7e00ac01640358be61342016c6b50d7e1b1c35c802d0d6e0d2c36283e91c161b02016c6b90d7e1ad435e86c50d8e30bc5d484ab095e113422786c305921aea015c6b50d8a1af439486b8802b11045594013809632aa007c02b003a0792006c27f03b100260c389bc800700143e3890d09e62c3432081d715e61dc400182e310a5000e1388b3e800300344c1800f0002000c532800906e62b1c5354009802629b400f89fb001a260c018800f001201cc01b4013884e003a001c01f13f600344c18031001e00240018a6b01ae109c5368635006d000e0078071001e327c4e483cf000629a46ec8a6f078a01e400689830196007c4fd806d00a50036009800d145a000c00f89fb00122da462484130762001435b81170e05004e5b5800f801a28b40078185000206b2007c013001e000c5348a67005a15342e681e9085e00545368431144a003451681831b8a054a00aca67000629a419583c1141e003c01a8367005a15342e6838308f2124c0f4842f0aa6168c0068a2d0002062401d801514be00fc01e8a630082289416f89de80830c44255800314d22544219817909fa0ac4274403d87be142c266403b94ce000c534832b0782283c007803506ce00b42a685cd070611e40f485530b46004c00f89fb01ea0184040895114de308c25c848b096e080c524803d05f206f401d8545144900fe0068a2d031200040d8403b80c2000c5348081003e27ec07a832b007a0be40db800d145a06241e085cd0706124c0f4842f000200ec531817d03620c4417d82c702a900ee16c8d52805b000c5348a67141e003c19583c10026007c4fd80f500c200345168081001236bc354864b1b520abc5368a2514c6080c524803d005a0e0c2e785130376297c18e8bc8805b0004042814f0006124c0164035803e27ec07a800314d20cac1e08009000216f42e085cd15c20e0c6d786a90c9636a424982af14da28945318085029e00b6611843d16760b640204013941e299c0018a69003e27ec00489830062004c0168d828027007c4fd89830062003c50780f5000629a4533832b078201840068a2d010200243848ddd14de0194536817f0d52004c2a68555036e17342e2838306ce124c61184b90a3203540658a61139208b467c402d8b8217145708533013e2572007c00f14d60e641fc400f8732000c534800d145a0e741cd89c9182a2992006c049139200345328001001e0e6404b400f803e27ec01a815b144a00b453580db000629a400783c302ea020400f89fb001200ec62c8a0e8077000402489c9001a2994027809505c62e0201ac049139200345328035141e00ec01f8dd914de090c1248a611382297a01fc02d00922724533803f18921c2201fc00314d2) (ReplayFast.packedGroup 6 0x81c15c81f11982036c278402785ce00140138bf70085003e016830f05ce001407b807f01020144007808a80a30b9c0168005019a014406e8112810300b41038b55085901fe275833b011a022a03dc22b07fa039409e83d1079e2d9c09380a6802b03d400a80ed1ad1010e29383e50202066a01dca5714aa04044c0402d800a00b405f802d05be00ec42c8c01001100ee016800905be045c270804309ca139c13d827f021e106c636803b0bc612ac0f3860d092221a2021c009022e00b416f85e9053e01cc2c58593166a1794606800900fe2192016c02d01f6002427b8080805b01ec16f802d000600240218a31067e01cc04288f501c203b4074813c80f70b9c16f802d00f6000c00489370f0624d408b80b5126501ee004807b19a2000c00481170f0a046e039872081533434687408193e63464588405b8342051a004c005006e002407d87e90f9a1fb403984730a36001405f841e80ab25b407f8a028013001400480810152047402a822b01ba281a02ac00500b60024040811d006e02a402a832101ba06844f840dd800a072c1064055800a02a42158425024a01540cb846f0bee17e42ac886b0289015600282e706462bec16f8b55040e074c01380550276044c15d85a7090e1f2c1ed80be815310a42158425186a02a42868a7b0276041412684f1031a03745fa8b7702790206002805b04060814624803705ce020408d873702961cea040cc49010102ee068814c803b113c06d400980b6001408e80090cc6312400e8081958a03ac0ca401d8232281a004c005023a00243a28de880132b943b18c4900121cbc5b480810bde26f40738511003a08ac00681c703be02ea0a5c07301a9052607d81e2812b1134227842d177a0252043c087006d04f667d83f8824f049c03b412d800a06bc150811d13e1027e08a809e8083024c020806e824f0a64080812680ff01fc01a81491af60bb4288412b81fe1bc4501412981760a6407f8127953a28a42188a988247041c07e898e8227047c50040e181da0eba06eca931326040454d4053822a014a006c0db001a037407082588177044c55040b7816e02ea08fc96d0202280a08dc9d91502089452c4119942e04f451d4113954610c4515411181b60252074c4c101d2143200dc375003504261af801a820f0db400d410387c6006a080c36f003503fe1b8801a81fb0dcc00d40fb87da006a07bc42f08c903d62178154801b111400640ef88960032076c38d001903a622f800c81c3116400640dd88ba003206dc40d00190366403808f811e246206ac63716063652068c44d089e02aa065cdb5188d00d622d800c8043008401a4067819a019c1478062817b0a3c27840ab8c9e0032053cdb700190256221800c8113138c00d4085868a006a03fcc4f001901de54a8a910862289a029c1d700a5016602c801a80e70d2400d400d801a01cc03f80050fae217c03b8897034613dc2f6808880ff01dc006800500fe20c43d2827f019501fe04280a700fe001404a87d2814f0214002800d0f3201cc0d182f101790216039800d09ee068c0538c7b0109029e0d184f70bda13dc09080910e9101ce0068719000a00dc27b81110b1e01ca006c0ab124e02ac053892900ee224400280370026003205ec41d0fa902ae0538077000a02f43d281a3015634bc3e940ab8b5217dc0558316817b01dc13e80bd019735e404940bd89ee068c57f8b0b01570bb4179807f010a02f404440a7814e01dc002878b1006207440f84f702420b8c3a040a7815601dc06580a705c61d52053c0ab014e032c171877a814f034405380ab0196068c27b807f05c61df46978afd0c1e0bb4637877f03ce13e408040d1800a02ac06582e30e71032e03b8005019600dc3d2812109e61f4a065c07709ee34ac4498121124d02ae00287d705c61e04695892c814f140404480a70156068c280808507da0bfc04a8511089a11b42ff85b1080e0b8c3be40bd87da341c23640ab80ee0254449407785be02f400d80cb00ee02aa065c85f121207844964077817a044400d82df0196249c03b8904819f01f42fb40cb89c63004428407780fa17dc03b40bd800a00dc01581a100361f1427a8c7b0fad02ae38d806503c21c2a053c095124d027e04f8146814b03ac1e8409f80fa155a030c003022e00da01fc0eb1bb5008601084b7095a252201ac93f0c622502010c1dd1289006e010801b117223bc0304021800a1ee400dc091007e006c053802102121da2010c03f017a19ac053803509e6147c28a86230c9a029417080210962134c5f687e704d602ac17a8b1f013d029627984ff0b2a147c326859709f211cc4bb850718260bcc15b8afd0c2e03dc25e84bb027a029205ec03f0212029e01a800500361efc39a8d2f0c4633c41704035803600d417280a70f7e13e40f987b1007e11cc69785150c1e188c3038d310f5e1e2436d81d3067e0b8425887bb09a60c641f0826503ce337c10340a7807e0b8405e866b00361da427b84b109f219041838d2f13e61414302862303020c64269824b014d02f6084803e806b1d3c01f800502121e7a010c473096213e405e8021091e0ef401a40bd87760f1c200401389ee192400940b588f212b4105408f8036000c48b800503961f7a03dc07b00360d2400286c3011e199c68d85e309ca26c2047c731011e1c8a03dc0030e26)) (q (ReplayFast.packedGroup 6 0x280200ec007001e2ef42158b4d15ca010c1c282810c8d003e0358005001e00c400e800700b2380c02a401d805e00cc018800507f200741d68e030eb900760358005022600ec00e8d23046e02b2007c06b000a008c07f8007001e00a40a18037023a044a01bc037000600141a983a7008610a409c8137008e04445028a091b4a1a7a021c06b000a380c3314029806e01ac002806906a60e9c701866313e210a40438a3d0222113c2d3400f80460404002802b051a003a011c003055e008c2148a15005200dc51c80d31696050431a40298006285403582af000a001c02c80d71c06280c095812e8047000c644806b000a00a454f8023006e28e40218a8f0096007468e80490225012e035800502c2047408f4049800a0822021c037147200147018353075a280c0b089d4806f000c02480c88053008c1e9820080472a740358005000e01647018a03016a039c030401d93a604044ea401993b60ba404d4013816a00143e5804c801b03ec25880070e8a01e410d8a3e8007000c53d84290856004c002800d0276008c00c8029020a093402c807907f2352c57880ab024e2fd425080d90a1a0c340ea400d800629ec214842b0026030405781930456016451a81f5001a04a402980ec8027000c53d800515ce312456988288007010c0028003005600dc00e809300261c5200ec00300860074040809f0162028c07d805c803b0014001802b008600dc13e84fb05e601fc02587250e56199400e8d2b136e0ad43178c5d033a069c0f581030139012e00180050056010c00980378da202243674003806e012c04a8002809700dc0258043000a069400e846b0bee177c0378149102e2094036878c80df001440c878f104e01b60398666806f012c02184fb05e600dc0d2801d178500de002803680970014049804b018a02dc043811a8097024c021804b003a01b405f8d2b012201ea036c14901e1013607089f08097001404680850132022c0a48073017603ec6104037806e021c6844043808601b4025805b00de00b400280fb006e000c04480950e3e021c026406f800a072c003803f0e8a00b436982e3176a147c13485f70cbe1aba02dc00501b1014e04880d08097010c00280db006a1444286842d177a0fdc37080cb01de0a54025403f814a00fc286404381aa01b4067805b0086252407d806f011d010e02180d5019e11cc04880970e86206c0398052812f025c690877881ab1cb40448716819f010c03680050fd600ac239805b000a1f3c3f9807301f6120c69a8ba08087010c03fc71101121c9a021c005008620ac4a187ef04fa247c0398d1a808701b403f8003011e24740d2804280ff001403f893305ba1f9203fc00500e601fc01b80dd01d611bc5d885f680ff045416e8c0704fa208a036c0050126033c046807f010201cc03640cf819e001404980d5010a045408e80cd00a10356049800500e603cc01b808b01f60352079c093022a046a067c093000a00ac05880cf0235026600283f90132001a04ac0891041007600e809481e3022403f40ed849a0cbc1418131040d03ae01b80fb0fd9028600280a081d303ec03040e788ce25d407f8a3880830ffc23e84768013002402040e180120a9206ec00905ed0366004810a81a3002441d40cf80121aca066c0090d2103260048b16818b002444d40938012024a05fc009114102de0048898816b00240d740b180121baa051c0090ddd027e00486e8811b00243d5408b80121eb2042c0090f51020600486ec80ff002444f407b80121d6a037c0cf174101760398e0a8073097c1db4021804201cc3fc4007801206bc0048a3b000e281c002803900de01745498073090d017619f80090d221b6c1524007800a380c549800700722ef41d780b6808b35b4059803d994e0daa003c10d000a00e401589571c0601646248203040a27640fe8a59150200040038d09055500e600480050072264c0d7811d1476050c5034039800a01ec03f8119140e01142048a81189227646b680c90166366c0798ca7142e01744ab81fd040609441b5800114b22a4c54d81b903de08fc01c83270212028c01e407f800a01ec51d8ae7140e0684043407b80f601f60fe800080f700240d98a170356061c5458d3f01ce292c1ee8a2b01f205b403d8bdf14b101ee159813303d901a651c8975020228da02dc003127201cc36d893c80a300240cc400f8012003c0498005011e072c48b8003034604843b98913083a0b8c06c400f800600240078093034601440048005035e04742d389f080a3002401680930346010e27980fb02cd00b6002802c801f0014007802d801202fc096400f8012024c0d184f31a5e17dc3118afd01f6140c236400985be003c0168009000a04740218a0700a203ec02d80650c8a2164432886f00fa068403985f708d633a4068886c80b7001416f811d001e010c503805101f6002459f85930a4a1794034805b083e1974173877680b703ec03980fd00b61c52034c0fb0012245c3958a31034203f404f4051808600241d28002808700b400484f7000a01843e585a7017e03ec3dd4027820e280a00aca071412109c02a400f8e8a0fe400783ad045609340a88005049a282c414400f87f2003c07583ff018a0b9c034400f801e0f3c5de813c801f0fe403d822b07c200b41da8195079a005405880f104ee0c3c00780ed004e) (ReplayFast.packedGroup 5 0x58001000e00240018005040e0af46794001800e00040048003026233cc1998190800b00240038193000200140238017001e003403a8071018e038c4144007802e003c000800d0012000c002832d0032017c00382c30d2a380c226800b0082004c103801500ea038c0084013802e0024003800b00820004001800d0032017c1a980df0071002e0008a35000a02446cb40078012004c28680010006006415c8b6d009e0cc418081f903f607f417f832d146a00140488421042613c4005847f000e129a009c0010006002400c82b916da013c18081f903f607f417f832d002e28d4002850b099210b404884eb0426128c0058007860a001c00987870d621ddc03d82dd0e7900660048003002e144428782c11aba30ec162827b051e07f40fd825d03f22c540048035012200240008003065a093451a8353001a001410980670946013c182800b000e004c358877718161cf200bc00908c20024680800f014e002428683d31a4e030c05982cf1a0200044bc8128801f00240c78001049a000c0078cbb02a1003e0048001049a003c0c78da4801f00d4004400d8002005c01283588003000c0048001021a003400c805907f201e400783ff01ca02e400d801d05fe016a00ec009000614442878429084207e416081c90992015c149828f0122018a00dc009000604d402d4019801a002400183f717b6108c2138019017a351c6b785110a1a0cd4264808301de01dc14c80fd000e0fe40488846801b00040048003043e00fc003801b17b607f42158019058a0cd402f8275001a0e1200dc203040a312403e8009007e001c00e810712aa006a00ec009007e008c003401b80060abc53f8a5704322752000c0090006001400d803f000e000400e8d9b03fa056200ec0271401000610182051892001402281fd1296000200dc0090006007c089896d14020fdc5ed8423084e006407e80bd1a8e28246b785110a1a0cd400384c9140a020c1fc869f015500664248008801f11841e9850c800300640004009800a0474004400d800a021c1fc8099000e04540544009801e0024006896c8027048c07d80a10d5d0026624800906a62b1401c400d801a004a004c00303fa00140ac8d9b0011006600182af13fa269410c89f88013004c006805114020024066400d805a001424385a700c2082407d800d184200260398008801f000c007801d16f606fc1478005194e0f3c1f0842b06ba01ac3b0874507f201e41ff86630732086c072802b03b601944ee8517181e17240e9801b0042006200ec00f0856001400380fd003a284c0148385081604fc572803d140100a65de83ae8047001408e802d01d2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18471 : (runProg 6 (evenMask 217) (s18471,get4 s18471 0) p18471).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 27] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h46 h54 h61 h64 h76 h84 h94 h107 h108 h116 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u124 (R u108 (R u107 Z2271 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2274 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2276 107) 108) 124)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u116 (R u84 Z2701 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2707 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2710 84) 116) 124)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u121 (R u107 Z3047 107) 121) 124)
  have u128 := (R u124 (R u116 (R u108 Z3114 108) 116) 124)
  have u92 := (R u124 (R u116 (R u108 Z3117 108) 116) 124)
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s18471 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5433 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z7129 u28 28) u92 92),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3775⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5598 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1245 57),(R (R Z7692 u28 28) u92 92),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2570,(R Z4322 u100 100)⟩,⟨⟨(R u65 Z422 65),(R Z5743 u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1597,Z3211,(R (R Z4848 u76 76) u100 100)⟩,⟨⟨(R u7 Z725 7),(R (R Z6796 u28 28) u92 92),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1893,Z3545,(R Z5289 u120 120)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5488 u112 112) u114 114),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1079,Z7299,Z1079,Z1079⟩,(R u108 (R u107 Z2216 107) 108),Z3826⟩,⟨⟨(R u7 Z305 7),(R (R Z5640 u114 114) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1312 u28 28),(R (R Z7754 u28 28) u92 92),(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2764,(R (R Z4578 u106 106) u120 120)⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z5783 u106 106) u120 120),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,(R u94 Z1646 94),Z3333,(R (R (R Z4884 u76 76) u112 112) u115 115)⟩,⟨⟨(R u14 Z771 14),Z6887,(R u14 Z771 14),(R u14 Z771 14)⟩,Z1937,Z3595,Z5341⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5526 u100 100) u114 114),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u7 Z1137 7),Z7461,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2339,Z3876⟩,⟨⟨(R u71 Z330 71),(R (R Z5680 u100 100) u112 112),(R u71 Z330 71),(R u71 Z330 71)⟩,(R (R Z1390 u92 92) u123 123),Z2865,(R (R Z4794 u76 76) u115 115)⟩,⟨⟨Z551,(R (R (R Z5854 u114 114) u115 115) u120 120),Z551,Z551⟩,Z1718,Z3384,Z5214⟩,⟨⟨(R u65 Z843 65),Z6939,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1990 7),Z3647,(R Z5370 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5566 u112 112) u114 114),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z7578 u28 28) u92 92),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u107 Z2444 107),(R (R Z4023 u76 76) u112 112)⟩,⟨⟨(R u71 Z362 71),(R (R Z5702 u100 100) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u126 (R u94 Z1533 94) 126),(R u57 Z2941 57),(R Z4825 u76 76)⟩,⟨⟨(R u14 Z663 14),Z6716,(R u14 Z663 14),(R u14 Z663 14)⟩,(R Z1787 u43 43),Z3456,(R Z5250 u100 100)⟩,⟨⟨(R u84 Z902 84),Z7054,(R u84 Z902 84),(R u84 Z902 84)⟩,Z2030,Z3710,(R (R Z5400 u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5444 u100 100) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R (R Z7134 u28 28) u92 92),Z1023,Z1023⟩,(R u57 Z2100 57),Z3782⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5611 u106 106) u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1268 121),Z7713,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2586 u52 52) u54 54),(R Z4431 u106 106)⟩,⟨⟨(R u65 Z431 65),(R (R Z5765 u106 106) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1602,(R (R Z3234 u61 61) u64 64),(R (R Z4856 u76 76) u120 120)⟩,⟨⟨(R u71 Z740 71),Z6834,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1902,Z3550,(R (R Z5300 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5498 u114 114),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z7355 u28 28) u92 92),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u108 (R u107 Z2222 107) 108),Z3830⟩,⟨⟨(R u7 Z317 7),(R Z5655 u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1322,Z7771,Z1322,Z1322⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4682 u114 114) u120 120)⟩,⟨⟨Z499,(R (R Z5820 u112 112) u120 120),Z499,Z499⟩,(R u1 Z1666 1),Z3351,(R (R Z4890 u76 76) u114 114)⟩,⟨⟨Z783,Z6894,Z783,Z783⟩,Z1954,Z3615,(R Z5346 u114 114)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5531 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1145 7),(R (R Z7491 u28 28) u92 92),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2346 u110 110) u125 125),Z3880⟩,⟨⟨Z334,(R (R Z5684 u100 100) u120 120),Z334,Z334⟩,Z1461,(R (R Z2874 u115 115) u120 120),(R Z4799 u76 76)⟩,⟨⟨Z599,(R (R Z5861 u114 114) u120 120),Z599,Z599⟩,Z1726,Z3390,Z5227⟩,⟨⟨(R u65 Z851 65),(R (R Z6961 u28 28) u92 92),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1996 7),Z3658,(R (R Z5376 u106 106) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5578 u115 115) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1197,(R (R Z7591 u28 28) u92 92),Z1197,Z1197⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z4191⟩,⟨⟨(R u71 Z366 71),(R (R Z5711 u106 106) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u126 (R u94 Z1544 94) 126),(R (R u57 Z2948 57) u61 61),(R (R Z4831 u76 76) u112 112)⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z6732,(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,(R u107 Z1802 107),Z3472,(R Z5257 u100 100)⟩,⟨⟨Z932,Z7060,Z932,Z932⟩,Z2042,Z3733,(R (R Z5405 u114 114) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5453 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1046,(R (R Z7248 u28 28) u92 92),Z1046,Z1046⟩,(R u121 (R u107 Z2125 107) 121),Z3787⟩,⟨⟨Z289,(R Z5625 u112 112),Z289,Z289⟩,⟨(R u121 Z1276 121),(R (R Z7742 u28 28) u92 92),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2635 u52 52),(R (R Z4474 u100 100) u106 106)⟩,⟨⟨(R u14 Z452 14),(R (R (R Z5771 u106 106) u112 112) u120 120),(R u14 Z452 14),(R u14 Z452 14)⟩,Z1606,(R (R (R Z3260 u123 123) u125 125) u128 128),(R (R (R Z4863 u76 76) u106 106) u115 115)⟩,⟨⟨(R u71 Z748 71),(R (R Z6842 u28 28) u92 92),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1920,Z3568,Z5327⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5513,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1108,Z7438,Z1108,Z1108⟩,Z2310,Z3839⟩,⟨⟨(R u71 Z321 71),(R (R Z5660 u100 100) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1353,Z2830,(R (R Z4781 u76 76) u120 120)⟩,⟨⟨(R Z518 u43 43),(R Z5831 u115 115),(R Z518 u43 43),(R Z518 u43 43)⟩,(R u65 Z1694 65),Z3357,(R (R Z4898 u76 76) u120 120)⟩,⟨⟨(R (R Z808 u78 78) u112 112),Z6923,(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,(R Z1973 u118 118),Z3619,(R (R Z5353 u100 100) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5543 u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1158 71),Z7517,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2411,Z3884⟩,⟨⟨(R u7 Z338 7),(R (R (R Z5690 u100 100) u112 112) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1472 u30 30) u61 61),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4807 u76 76) u114 114)⟩,⟨⟨(R Z646 u78 78),(R (R Z6409 u28 28) u92 92),(R Z646 u78 78),(R Z646 u78 78)⟩,Z1735,Z3427,Z5236⟩,⟨⟨Z859,(R (R Z6992 u28 28) u92 92),Z859,Z859⟩,(R u71 Z2012 71),Z3675,(R Z5390 u112 112)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5587 u100 100),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1209 84),(R (R Z7633 u28 28) u92 92),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2507,Z4259⟩,⟨⟨(R u71 Z370 71),(R Z5725 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1557,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R Z4837 u76 76)⟩,⟨⟨(R u7 Z710 7),Z6764,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1825,Z3505,(R (R Z5270 u106 106) u112 112)⟩,⟨⟨(R u84 Z945 84),(R (R Z7072 u28 28) u92 92),(R u84 Z945 84),(R u84 Z945 84)⟩,Z2052,Z3753,(R Z5412 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5470 u106 106) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1074,Z7293,Z1074,Z1074⟩,(R (R Z2157 u44 44) u46 46),Z3805⟩,⟨⟨Z296,(R (R Z5632 u112 112) u114 114),Z296,Z296⟩,⟨Z1282,(R (R Z7748 u28 28) u92 92),Z1282,Z1282⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4494 u100 100) u115 115)⟩,⟨⟨(R (R Z487 u76 76) u78 78),(R (R Z5778 u106 106) u114 114),(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,(R (R Z1630 u30 30) u64 64),Z3322,(R (R Z4876 u76 76) u112 112)⟩,⟨⟨(R u14 Z761 14),Z6848,(R u14 Z761 14),(R u14 Z761 14)⟩,Z1924,Z3575,Z5332⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5521 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1125 u118 118),(R (R Z7446 u28 28) u92 92),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R (R Z2320 u46 46) u61 61),Z3868⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5667 u100 100) u106 106) u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1378,Z2838,(R (R Z4789 u76 76) u106 106)⟩,⟨⟨(R u107 Z538 107),(R (R Z5842 u112 112) u114 114),(R u107 Z538 107),(R u107 Z538 107)⟩,(R u65 Z1701 65),Z3375,Z5200⟩,⟨⟨(R u1 Z814 1),Z6933,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1981 7),Z3641,(R (R Z5358 u100 100) u115 115)⟩⟩,⟨⟨⟨Z88,(R (R Z5548 u106 106) u120 120),Z88,Z88⟩,⟨(R u71 Z1169 71),(R (R Z7526 u28 28) u92 92),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u107 Z2438 107),(R Z3983 u76 76)⟩,⟨⟨(R u7 Z342 7),(R (R Z5697 u100 100) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,Z1487,(R u57 Z2933 57),(R (R Z4816 u76 76) u106 106)⟩,⟨⟨Z651,Z6581,Z651,Z651⟩,(R (R (R Z1762 u100 100) u106 106) u114 114),Z3434,Z5243⟩,⟨⟨(R Z885 u20 20),(R (R Z6996 u28 28) u92 92),(R Z885 u20 20),(R Z885 u20 20)⟩,(R u71 Z2019 71),Z3691,Z5396⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5592 u100 100) u114 114),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1232 u120 120),Z7662,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u57 Z2518 57),(R Z4267 u100 100)⟩,⟨⟨(R u1 Z398 1),(R (R Z5738 u114 114) u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1574,(R u57 Z3029 57),(R (R (R Z4842 u76 76) u100 100) u112 112)⟩,⟨⟨(R u7 Z719 7),Z6786,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1844 u44 44) u52 52),Z3524,(R Z5276 u106 106)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R (R Z7085 u28 28) u92 92),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R (R (R Z2077 u100 100) u112 112) u120 120),Z3760,(R Z5425 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5435,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z7130 u28 28) u92 92),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,Z2083,Z3776⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5602 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z7696 u28 28) u92 92),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2581 u52 52) u54 54),(R Z4383 u106 106)⟩,⟨⟨(R u65 Z424 65),(R (R Z5761 u106 106) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1598,Z3231,(R (R Z4849 u76 76) u106 106)⟩,⟨⟨(R u71 Z733 71),(R (R Z6808 u28 28) u92 92),(R u71 Z733 71),(R u71 Z733 71)⟩,Z1894,Z3546,(R (R Z5292 u112 112) u114 114)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5489 u112 112) u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1082,Z7300,Z1082,Z1082⟩,(R u108 (R u107 Z2217 107) 108),Z3827⟩,⟨⟨(R u7 Z312 7),(R Z5642 u114 114),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z7760 u28 28) u92 92),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R (R Z2766 u118 118) u125 125),(R (R Z4579 u106 106) u120 120)⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u106 106),(R Z5785 u106 106),(R (R (R Z492 u76 76) u78 78) u106 106),(R (R (R Z492 u76 76) u78 78) u106 106)⟩,(R (R Z1657 u92 92) u128 128),Z3335,(R (R Z4885 u76 76) u112 112)⟩,⟨⟨(R u14 Z774 14),Z6888,(R u14 Z774 14),(R u14 Z774 14)⟩,(R (R Z1945 u46 46) u54 54),Z3611,(R Z5342 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5527 u100 100) u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1139 7),Z7463,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2342 u110 110) u125 125),Z3877⟩,⟨⟨(R u71 Z331 71),(R (R Z5681 u100 100) u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1391 u92 92) u123 123),Z2866,(R Z4795 u76 76)⟩,⟨⟨Z557,(R (R Z5856 u114 114) u115 115),Z557,Z557⟩,Z1720,Z3385,Z5221⟩,⟨⟨(R u65 Z845 65),Z6941,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1992 7),Z3649,Z5372⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5567 u112 112) u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1177,(R (R Z7588 u28 28) u92 92),Z1177,Z1177⟩,(R u107 Z2446 107),(R (R Z4026 u76 76) u114 114)⟩,⟨⟨(R u71 Z363 71),(R Z5704 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u126 (R u94 Z1535 94) 126),(R u57 Z2945 57),(R (R Z4826 u76 76) u100 100)⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z6717,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,Z1788,Z3458,(R (R Z5251 u100 100) u112 112)⟩,⟨⟨(R u84 Z904 84),Z7055,(R u84 Z904 84),(R u84 Z904 84)⟩,Z2035,Z3712,(R Z5402 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5448 u100 100) u114 114),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1032,(R (R Z7192 u28 28) u92 92),Z1032,Z1032⟩,(R u57 Z2102 57),Z3783⟩,⟨⟨Z247,(R (R Z5612 u106 106) u115 115),Z247,Z247⟩,⟨(R u121 Z1270 121),(R (R Z7736 u28 28) u92 92),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2630,(R Z4469 u100 100)⟩,⟨⟨Z436,(R Z5767 u106 106),Z436,Z436⟩,Z1603,Z3257,(R (R Z4860 u76 76) u106 106)⟩,⟨⟨(R u71 Z742 71),(R (R Z6839 u28 28) u92 92),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1903,Z3563,Z5319⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5502 u115 115),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1103,(R (R Z7357 u28 28) u92 92),Z1103,Z1103⟩,(R u108 (R u107 Z2224 107) 108),Z3831⟩,⟨⟨(R u71 Z318 71),(R (R Z5657 u100 100) u114 114),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u94 Z1331 94),Z7775,(R u94 Z1331 94),(R u94 Z1331 94)⟩,Z2825,(R (R Z4772 u76 76) u100 100)⟩,⟨⟨Z514,(R (R Z5823 u114 114) u115 115),Z514,Z514⟩,(R u1 Z1672 1),Z3352,(R (R (R Z4891 u76 76) u114 114) u120 120)⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z6918,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,Z1957,Z3616,(R Z5347 u115 115)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5532 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1146 7),(R (R Z7502 u28 28) u92 92),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2347 u125 125),Z3881⟩,⟨⟨(R u7 Z335 7),(R Z5686 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1469 u30 30) u61 61),(R (R Z2876 u115 115) u120 120),(R Z4800 u76 76)⟩,⟨⟨(R u14 Z609 14),(R (R Z6129 u28 28) u92 92),(R u14 Z609 14),(R u14 Z609 14)⟩,Z1729,Z3422,(R Z5228 u112 112)⟩,⟨⟨(R u65 Z853 65),Z6965,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1997 7),Z3661,(R (R Z5377 u106 106) u115 115)⟩⟩,⟨⟨⟨Z141,(R Z5580 u115 115),Z141,Z141⟩,⟨Z1202,(R (R Z7592 u28 28) u92 92),Z1202,Z1202⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z4205 u100 100)⟩,⟨⟨(R u71 Z367 71),(R (R Z5712 u106 106) u115 115),(R u71 Z367 71),(R u71 Z367 71)⟩,(R u94 (R Z1547 u78 78) 94),(R u121 Z2961 121),(R (R Z4832 u76 76) u114 114)⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),Z6733,(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,(R (R Z1814 u100 100) u115 115),Z3489,(R Z5258 u106 106)⟩,⟨⟨Z935,Z7061,Z935,Z935⟩,Z2044,Z3735,(R Z5407 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5454 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1070,(R (R Z7249 u28 28) u92 92),Z1070,Z1070⟩,(R u121 Z2126 121),Z3789⟩,⟨⟨Z292,(R Z5626 u114 114),Z292,Z292⟩,⟨(R u121 Z1277 121),(R (R Z7743 u28 28) u92 92),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2719,(R (R Z4475 u100 100) u106 106)⟩,⟨⟨(R u14 Z453 14),(R (R (R Z5774 u106 106) u114 114) u115 115),(R u14 Z453 14),(R u14 Z453 14)⟩,Z1614,Z3317,(R (R Z4864 u76 76) u106 106)⟩,⟨⟨(R u71 Z749 71),(R (R Z6843 u28 28) u92 92),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1921,Z3569,(R Z5328 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5515 u114 114),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u94 Z1110 94),Z7443,(R u94 Z1110 94),(R u94 Z1110 94)⟩,Z2313,Z3854⟩,⟨⟨(R u71 Z322 71),(R (R Z5664 u100 100) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1358,Z2832,(R Z4786 u76 76)⟩,⟨⟨(R Z519 u43 43),(R (R (R Z5838 u112 112) u114 114) u115 115),(R Z519 u43 43),(R Z519 u43 43)⟩,(R u65 Z1695 65),Z3359,(R (R Z4902 u76 76) u120 120)⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z6924,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,(R (R Z1974 u110 110) u118 118),Z3620,(R Z5355 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5544 u106 106) u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1163 71),(R (R Z7522 u28 28) u92 92),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2423 u43 43),Z3885⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5693 u100 100) u114 114) u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u94 Z1475 94),(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4812 u76 76)⟩,⟨⟨(R Z647 u78 78),Z6457,(R Z647 u78 78),(R Z647 u78 78)⟩,(R (R (R Z1759 u100 100) u106 106) u114 114),Z3428,(R Z5237 u106 106)⟩,⟨⟨Z864,(R (R Z6993 u28 28) u92 92),Z864,Z864⟩,(R u71 Z2013 71),Z3677,(R Z5391 u114 114)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5588 u100 100) u106 106),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1219 84),(R (R Z7647 u28 28) u92 92),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u57 Z2509 57),Z4263⟩,⟨⟨Z387,(R Z5726 u114 114),Z387,Z387⟩,Z1560,(R u62 (R u57 Z2970 57) 62),(R (R Z4838 u76 76) u100 100)⟩,⟨⟨(R u7 Z713 7),(R (R Z6769 u28 28) u92 92),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1831,Z3517,(R (R Z5271 u106 106) u114 114)⟩,⟨⟨(R u84 Z948 84),Z7073,(R u84 Z948 84),(R u84 Z948 84)⟩,Z2053,Z3756,(R Z5416 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5472 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1075,Z7294,Z1075,Z1075⟩,(R (R Z2159 u44 44) u46 46),Z3806⟩,⟨⟨(R Z297 u78 78),(R (R Z5633 u112 112) u115 115),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1288,(R (R Z7749 u28 28) u92 92),Z1288,Z1288⟩,Z2757,(R (R Z4502 u100 100) u120 120)⟩,⟨⟨(R (R (R Z488 u76 76) u78 78) u106 106),(R (R Z5779 u106 106) u115 115),(R (R (R Z488 u76 76) u78 78) u106 106),(R (R (R Z488 u76 76) u78 78) u106 106)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3323,(R (R Z4877 u76 76) u114 114)⟩,⟨⟨Z765,Z6849,Z765,Z765⟩,Z1925,Z3589,(R Z5333 u112 112)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5522 u100 100) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1129,(R (R Z7448 u28 28) u92 92),Z1129,Z1129⟩,Z2332,Z3873⟩,⟨⟨(R u71 Z327 71),(R (R Z5668 u100 100) u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1379,Z2842,(R Z4791 u76 76)⟩,⟨⟨(R Z540 u76 76),(R (R Z5843 u112 112) u115 115),(R Z540 u76 76),(R Z540 u76 76)⟩,(R u65 Z1703 65),Z3378,(R Z5202 u114 114)⟩,⟨⟨(R u1 Z817 1),(R (R Z6936 u28 28) u92 92),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1984 7),Z3642,(R Z5359 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5550 u106 106),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z7530 u28 28) u92 92),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u107 Z2439 107),(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u7 Z343 7),(R (R Z5698 u100 100) u115 115),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1490,(R u57 Z2935 57),(R (R Z4819 u76 76) u112 112)⟩,⟨⟨(R u14 Z653 14),Z6609,(R u14 Z653 14),(R u14 Z653 14)⟩,(R (R (R Z1764 u100 100) u106 106) u114 114),Z3437,(R Z5244 u120 120)⟩,⟨⟨(R Z887 u20 20),(R (R Z7000 u28 28) u92 92),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u71 Z2021 71),Z3694,(R (R Z5397 u112 112) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5593 u100 100) u115 115),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1235,Z7668,Z1235,Z1235⟩,(R u121 Z2550 121),Z4272⟩,⟨⟨(R u65 Z415 65),(R Z5739 u114 114),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1577,(R u57 Z3031 57),(R (R (R Z4843 u76 76) u100 100) u114 114)⟩,⟨⟨(R u7 Z720 7),Z6788,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1871,Z3531,(R Z5285 u112 112)⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R (R Z7097 u28 28) u92 92),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R (R Z2078 u100 100) u112 112),Z3762,(R Z5426 u115 115)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5437 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z7131 u28 28) u92 92),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u57 Z2089 57),Z3778⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5609 u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1251 57),Z7705,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R (R Z2582 u52 52) u54 54),(R Z4411 u120 120)⟩,⟨⟨(R u65 Z427 65),(R (R Z5762 u106 106) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1600,(R (R Z3232 u61 61) u64 64),(R (R Z4852 u76 76) u112 112)⟩,⟨⟨(R u71 Z736 71),Z6818,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1899,Z3547,(R (R Z5293 u112 112) u115 115)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5494 u114 114) u115 115),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1088,(R (R Z7322 u28 28) u92 92),Z1088,Z1088⟩,(R u108 (R u107 Z2219 107) 108),Z3828⟩,⟨⟨(R u7 Z314 7),(R Z5646 u115 115),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u94 Z1319 94),(R (R Z7762 u28 28) u92 92),(R u94 Z1319 94),(R u94 Z1319 94)⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4650 u112 112) u114 114)⟩,⟨⟨Z493,(R (R Z5787 u106 106) u120 120),Z493,Z493⟩,Z1659,Z3337,(R (R (R Z4886 u76 76) u112 112) u120 120)⟩,⟨⟨Z777,(R (R Z6891 u28 28) u92 92),Z777,Z777⟩,(R (R Z1950 u46 46) u54 54),Z3613,Z5344⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5528 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1141 7),Z7469,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2344 u110 110) u125 125),Z3878⟩,⟨⟨(R u71 Z332 71),(R (R Z5682 u100 100) u115 115),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1392 u92 92) u123 123),(R (R Z2872 u115 115) u120 120),(R (R Z4796 u76 76) u120 120)⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z5857 u114 114) u120 120),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1723,Z3386,(R Z5223 u100 100)⟩,⟨⟨(R u65 Z847 65),(R (R Z6949 u28 28) u92 92),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1993 7),Z3651,(R Z5374 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5574 u114 114) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1182,(R (R Z7589 u28 28) u92 92),Z1182,Z1182⟩,(R Z2451 u112 112),(R (R Z4037 u76 76) u120 120)⟩,⟨⟨(R u71 Z364 71),(R (R Z5706 u100 100) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u126 (R u94 Z1539 94) 126),(R u57 Z2946 57),(R (R Z4828 u76 76) u106 106)⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z6719,(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,(R Z1790 u43 43),Z3469,(R (R Z5252 u100 100) u114 114)⟩,⟨⟨(R Z915 u114 114),(R (R Z7058 u28 28) u92 92),(R Z915 u114 114),(R Z915 u114 114)⟩,Z2038,Z3713,(R (R Z5403 u114 114) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5449 u100 100) u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1041,(R (R Z7205 u28 28) u92 92),Z1041,Z1041⟩,(R u121 (R u107 Z2121 107) 121),Z3784⟩,⟨⟨(R u14 Z267 14),(R (R Z5614 u106 106) u120 120),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u121 Z1271 121),(R (R Z7740 u28 28) u92 92),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2632,(R Z4471 u100 100)⟩,⟨⟨Z440,(R (R (R Z5768 u106 106) u112 112) u114 114),Z440,Z440⟩,Z1604,(R (R (R Z3258 u123 123) u125 125) u128 128),(R (R (R Z4861 u76 76) u106 106) u112 112)⟩,⟨⟨(R u71 Z745 71),(R (R Z6840 u28 28) u92 92),(R u71 Z745 71),(R u71 Z745 71)⟩,Z1905,Z3564,(R Z5322 u115 115)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5509 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1105,(R (R Z7413 u28 28) u92 92),Z1105,Z1105⟩,(R (R u107 Z2241 107) u123 123),Z3833⟩,⟨⟨(R u71 Z319 71),(R (R Z5658 u100 100) u115 115),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1338 u92 92) u122 122),Z7777,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,Z2826,(R (R Z4774 u76 76) u106 106)⟩,⟨⟨(R Z515 u43 43),(R (R Z5825 u114 114) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,(R u65 Z1689 65),Z3353,(R (R Z4893 u76 76) u114 114)⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),Z6919,(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,Z1963,Z3617,(R Z5349 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5536 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1148 7),Z7507,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2401,Z3882⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5687 u100 100) u112 112) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1470 u30 30) u61 61),(R Z2877 u115 115),(R (R Z4801 u76 76) u100 100)⟩,⟨⟨Z615,Z6313,Z615,Z615⟩,Z1732,Z3424,(R Z5232 u120 120)⟩,⟨⟨(R u65 Z854 65),(R (R Z6972 u28 28) u92 92),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u71 Z2007 71),Z3663,(R (R Z5379 u106 106) u120 120)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z5581 u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z1203 u20 20),(R (R Z7594 u28 28) u92 92),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2478 u46 46) u64 64),(R Z4206 u100 100)⟩,⟨⟨(R u71 Z368 71),(R Z5713 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1553,(R u121 Z2962 121),(R (R Z4833 u76 76) u115 115)⟩,⟨⟨Z705,(R (R Z6738 u28 28) u92 92),Z705,Z705⟩,Z1819,Z3500,(R Z5262 u114 114)⟩,⟨⟨(R Z938 u20 20),Z7068,(R Z938 u20 20),(R Z938 u20 20)⟩,Z2047,Z3737,(R (R Z5409 u115 115) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5458 u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1072,(R (R Z7250 u28 28) u92 92),Z1072,Z1072⟩,(R u121 Z2128 121),Z3801⟩,⟨⟨(R Z294 u78 78),(R Z5627 u115 115),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u121 Z1279 121),(R (R Z7745 u28 28) u92 92),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2735,(R (R Z4486 u100 100) u112 112)⟩,⟨⟨Z456,(R (R Z5775 u106 106) u114 114),Z456,Z456⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3319,(R (R (R Z4865 u76 76) u106 106) u120 120)⟩,⟨⟨(R u71 Z751 71),(R (R Z6845 u28 28) u92 92),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1922,Z3570,Z5329⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5516 u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,(R (R Z7444 u28 28) u92 92),Z1114,Z1114⟩,(R (R Z2316 u46 46) u61 61),Z3861⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5665 u100 100) u106 106) u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,(R Z1363 u28 28),Z2834,(R (R Z4787 u76 76) u100 100)⟩,⟨⟨Z531,(R (R Z5839 u112 112) u114 114),Z531,Z531⟩,(R u65 Z1698 65),Z3372,(R Z5196 u100 100)⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),Z6925,(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,(R (R Z1975 u110 110) u118 118),Z3632,(R (R Z5356 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5545 u106 106) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u71 Z1165 71),(R (R Z7523 u28 28) u92 92),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2425,Z3886⟩,⟨⟨(R u7 Z340 7),(R (R Z5694 u100 100) u114 114),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1484,(R (R Z2902 u54 54) u64 64),(R Z4813 u76 76)⟩,⟨⟨(R Z649 u78 78),(R (R Z6541 u28 28) u92 92),(R Z649 u78 78),(R Z649 u78 78)⟩,(R (R Z1760 u100 100) u106 106),Z3430,Z5239⟩,⟨⟨Z873,(R (R Z6994 u28 28) u92 92),Z873,Z873⟩,(R u71 Z2016 71),Z3689,(R Z5392 u115 115)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z5590 u100 100),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1220 84),Z7659,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u57 Z2512 57),(R Z4265 u100 100)⟩,⟨⟨(R u1 Z389 1),(R (R Z5732 u112 112) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1563,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4839 u76 76) u100 100) u106 106)⟩,⟨⟨(R u7 Z714 7),(R (R Z6783 u28 28) u92 92),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1839 u44 44) u52 52),Z3519,(R (R Z5272 u106 106) u115 115)⟩,⟨⟨(R Z969 u115 115),Z7074,(R Z969 u115 115),(R Z969 u115 115)⟩,Z2054,Z3757,(R Z5419 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5481 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,(R (R Z7297 u28 28) u92 92),Z1076,Z1076⟩,(R Z2161 u46 46),Z3823⟩,⟨⟨(R Z298 u78 78),(R (R Z5635 u112 112) u120 120),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z7751 u28 28) u92 92),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2758,(R Z4510 u100 100)⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u106 106),(R (R (R Z5780 u106 106) u115 115) u120 120),(R (R (R Z489 u76 76) u78 78) u106 106),(R (R (R Z489 u76 76) u78 78) u106 106)⟩,(R u94 Z1635 94),Z3326,(R Z4882 u76 76)⟩,⟨⟨Z768,Z6851,Z768,Z768⟩,Z1928,Z3591,(R Z5337 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5524 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1132 7),(R (R Z7450 u28 28) u92 92),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2334,Z3874⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5669 u100 100) u106 106) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1384,Z2843,(R (R Z4792 u76 76) u112 112)⟩,⟨⟨Z547,(R (R Z5846 u112 112) u115 115),Z547,Z547⟩,(R u65 Z1704 65),Z3380,(R Z5205 u120 120)⟩,⟨⟨(R u1 Z819 1),Z6937,(R u1 Z819 1),(R u1 Z819 1)⟩,(R u7 Z1986 7),Z3644,(R (R Z5360 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5559 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1172 71),Z7539,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u107 Z2440 107),(R (R Z4010 u76 76) u106 106)⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5699 u100 100) u115 115) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1499 u125 125),(R u57 Z2937 57),(R (R Z4820 u76 76) u114 114)⟩,⟨⟨(R u14 Z654 14),Z6713,(R u14 Z654 14),(R u14 Z654 14)⟩,Z1765,Z3452,(R Z5247 u100 100)⟩,⟨⟨(R u84 Z892 84),(R (R Z7043 u28 28) u92 92),(R u84 Z892 84),(R u84 Z892 84)⟩,(R u71 Z2022 71),Z3696,(R (R Z5398 u112 112) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5595 u100 100) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1239 57),(R (R Z7688 u28 28) u92 92),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u121 Z2551 121),(R Z4275 u106 106)⟩,⟨⟨(R u65 Z418 65),(R (R Z5740 u114 114) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1586,(R u57 Z3033 57),(R (R (R Z4844 u76 76) u100 100) u115 115)⟩,⟨⟨(R u7 Z722 7),Z6794,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1879,Z3533,(R Z5286 u114 114)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R (R Z7118 u28 28) u92 92),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R (R Z2080 u112 112) u120 120),Z3763,(R Z5428 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5438 u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z7132 u28 28) u92 92),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,(R u57 Z2093 57),Z3780⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5610 u106 106) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1265 121),Z7707,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2585 u54 54),(R Z4422 u100 100)⟩,⟨⟨(R u65 Z430 65),(R (R Z5763 u106 106) u115 115),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1601,(R (R Z3233 u61 61) u64 64),(R (R Z4853 u76 76) u114 114)⟩,⟨⟨(R u71 Z739 71),Z6824,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1900,Z3548,(R (R Z5295 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5496 u114 114) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z7354 u28 28) u92 92),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u108 (R u107 Z2220 107) 108),Z3829⟩,⟨⟨(R u7 Z315 7),(R (R Z5653 u100 100) u106 106),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u94 Z1320 94),Z7769,(R u94 Z1320 94),(R u94 Z1320 94)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4663 u112 112) u120 120)⟩,⟨⟨Z496,(R (R Z5817 u112 112) u114 114),Z496,Z496⟩,(R u1 Z1663 1),Z3341,(R (R (R Z4889 u76 76) u114 114) u115 115)⟩,⟨⟨Z778,Z6892,Z778,Z778⟩,Z1951,Z3614,(R Z5345 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5529 u100 100) u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1143 7),Z7474,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2345 u110 110) u125 125),Z3879⟩,⟨⟨(R u71 Z333 71),(R Z5683 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1447,(R (R Z2873 u115 115) u120 120),(R Z4798 u76 76)⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5859 u114 114),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1724,Z3388,(R Z5225 u106 106)⟩,⟨⟨(R u65 Z849 65),Z6954,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1995 7),Z3653,(R (R Z5375 u106 106) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5576 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1191,(R (R Z7590 u28 28) u92 92),Z1191,Z1191⟩,Z2463,(R (R Z4038 u76 76) u120 120)⟩,⟨⟨(R u71 Z365 71),(R (R Z5710 u106 106) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u126 (R u94 Z1541 94) 126),(R u57 Z2947 57),(R Z4830 u76 76)⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z6720,(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,(R Z1791 u43 43),Z3471,(R (R Z5255 u100 100) u120 120)⟩,⟨⟨Z917,Z7059,Z917,Z917⟩,Z2041,Z3715,(R Z5404 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5451 u100 100) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1044,(R (R Z7217 u28 28) u92 92),Z1044,Z1044⟩,(R u121 (R u107 Z2123 107) 121),Z3786⟩,⟨⟨Z270,(R Z5616 u106 106),Z270,Z270⟩,⟨(R u121 Z1274 121),(R (R Z7741 u28 28) u92 92),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R Z2634 u52 52),(R (R Z4473 u100 100) u106 106)⟩,⟨⟨(R u14 Z446 14),(R (R (R Z5769 u106 106) u112 112) u115 115),(R u14 Z446 14),(R u14 Z446 14)⟩,Z1605,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z4862 u76 76) u106 106) u114 114)⟩,⟨⟨(R u71 Z746 71),(R (R Z6841 u28 28) u92 92),(R u71 Z746 71),(R u71 Z746 71)⟩,Z1919,Z3566,(R Z5324 u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5511 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u94 Z1107 94),Z7423,(R u94 Z1107 94),(R u94 Z1107 94)⟩,Z2295,Z3837⟩,⟨⟨(R u71 Z320 71),(R Z5659 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1341,Z7790,Z1341,Z1341⟩,Z2827,(R (R Z4777 u76 76) u112 112)⟩,⟨⟨(R Z517 u43 43),(R Z5827 u114 114),(R Z517 u43 43),(R Z517 u43 43)⟩,(R u65 Z1692 65),Z3355,(R (R (R Z4895 u76 76) u115 115) u120 120)⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),(R (R Z6922 u28 28) u92 92),(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,(R (R Z1971 u110 110) u118 118),Z3618,(R Z5352 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5539 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1149 7),(R (R Z7512 u28 28) u92 92),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2404,Z3883⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5688 u100 100) u112 112) u115 115),(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R Z1471 u30 30) u61 61),Z2888,(R (R Z4803 u76 76) u106 106)⟩,⟨⟨Z618,Z6329,Z618,Z618⟩,Z1734,Z3425,(R Z5235 u100 100)⟩,⟨⟨(R u65 Z856 65),(R (R Z6982 u28 28) u92 92),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u71 Z2010 71),Z3665,(R Z5381 u106 106)⟩⟩,⟨⟨⟨Z163,(R Z5585 u120 120),Z163,Z163⟩,⟨(R Z1205 u20 20),(R (R Z7596 u28 28) u92 92),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z4227 u112 112)⟩,⟨⟨(R u71 Z369 71),(R (R Z5714 u106 106) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1554,(R u121 Z2963 121),(R (R Z4835 u76 76) u120 120)⟩,⟨⟨(R u7 Z707 7),(R (R Z6754 u28 28) u92 92),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1822,Z3503,(R Z5269 u106 106)⟩,⟨⟨(R Z940 u20 20),Z7069,(R Z940 u20 20),(R Z940 u20 20)⟩,Z2050,Z3750,(R Z5411 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5468 u106 106) u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1073,(R (R Z7252 u28 28) u92 92),Z1073,Z1073⟩,Z2145,Z3803⟩,⟨⟨(R Z295 u78 78),(R Z5629 u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u121 Z1280 121),(R (R Z7747 u28 28) u92 92),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4490 u100 100) u114 114)⟩,⟨⟨(R u14 Z459 14),(R (R (R Z5776 u106 106) u114 114) u120 120),(R u14 Z459 14),(R u14 Z459 14)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3321,(R (R Z4867 u76 76) u106 106)⟩,⟨⟨Z758,(R (R Z6847 u28 28) u92 92),Z758,Z758⟩,Z1923,Z3574,(R Z5330 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5518 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u94 Z1119 94),(R (R Z7445 u28 28) u92 92),(R u94 Z1119 94),(R u94 Z1119 94)⟩,(R (R Z2318 u46 46) u61 61),Z3866⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5666 u100 100) u106 106) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,(R Z1364 u28 28),Z2836,(R Z4788 u76 76)⟩,⟨⟨(R u107 Z535 107),(R (R (R Z5840 u112 112) u114 114) u120 120),(R u107 Z535 107),(R u107 Z535 107)⟩,(R u65 Z1700 65),Z3373,(R Z5198 u106 106)⟩,⟨⟨Z811,Z6932,Z811,Z811⟩,(R (R Z1976 u110 110) u118 118),Z3633,(R (R Z5357 u100 100) u114 114)⟩⟩,⟨⟨⟨Z87,(R (R Z5546 u106 106) u115 115),Z87,Z87⟩,⟨(R u71 Z1167 71),(R (R Z7524 u28 28) u92 92),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2426 u43 43),(R Z3927 u100 100)⟩,⟨⟨(R u7 Z341 7),(R (R (R Z5695 u100 100) u114 114) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1485,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4814 u76 76) u100 100)⟩,⟨⟨(R Z650 u78 78),(R (R Z6549 u28 28) u92 92),(R Z650 u78 78),(R Z650 u78 78)⟩,(R (R Z1761 u100 100) u114 114),Z3433,(R Z5241 u114 114)⟩,⟨⟨Z882,(R (R Z6995 u28 28) u92 92),Z882,Z882⟩,(R u71 Z2018 71),Z3690,(R Z5394 u120 120)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5591 u100 100) u112 112),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1225 84),Z7660,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u57 Z2515 57),(R Z4266 u100 100)⟩,⟨⟨(R u1 Z396 1),(R (R Z5733 u112 112) u115 115),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1566,(R u62 (R u57 Z2972 57) 62),(R (R Z4841 u76 76) u100 100)⟩,⟨⟨(R u7 Z716 7),Z6785,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1843 u44 44) u52 52),Z3521,(R (R Z5274 u106 106) u120 120)⟩,⟨⟨(R u84 Z997 84),Z7075,(R u84 Z997 84),(R u84 Z997 84)⟩,Z2055,Z3759,(R Z5421 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5485 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1077,Z7298,Z1077,Z1077⟩,(R (R Z2162 u44 44) u46 46),Z3824⟩,⟨⟨(R u7 Z304 7),(R (R Z5638 u114 114) u115 115),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z7753 u28 28) u92 92),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2761,(R (R Z4562 u106 106) u112 112)⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R (R Z5782 u106 106) u115 115),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,Z1640,Z3331,(R (R (R Z4883 u76 76) u112 112) u114 114)⟩,⟨⟨(R u14 Z770 14),Z6855,(R u14 Z770 14),(R u14 Z770 14)⟩,Z1931,Z3593,(R Z5340 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5525 u100 100) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1135 7),(R (R Z7452 u28 28) u92 92),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2336,Z3875⟩,⟨⟨(R u71 Z329 71),(R (R Z5671 u100 100) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R Z1389 u92 92) u123 123),Z2849,(R (R Z4793 u76 76) u114 114)⟩,⟨⟨Z548,(R (R Z5853 u114 114) u115 115),Z548,Z548⟩,Z1712,Z3382,(R Z5210 u100 100)⟩,⟨⟨(R u1 Z823 1),Z6938,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1987 7),Z3645,(R Z5362 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5563 u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1174 71),(R (R Z7568 u28 28) u92 92),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2441,(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R u71 Z361 71),(R (R Z5701 u100 100) u115 115),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u126 (R u94 Z1530 94) 126),(R u57 Z2940 57),(R (R Z4823 u76 76) u120 120)⟩,⟨⟨(R u14 Z657 14),Z6715,(R u14 Z657 14),(R u14 Z657 14)⟩,Z1771,Z3454,(R (R Z5248 u100 100) u106 106)⟩,⟨⟨(R u84 Z901 84),Z7053,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u71 Z2023 71),Z3708,(R Z5399 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5597 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1242 57),(R (R Z7690 u28 28) u92 92),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2556 u114 114) u115 115),(R Z4303 u120 120)⟩,⟨⟨(R u65 Z421 65),(R Z5742 u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1592,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R (R Z4846 u76 76) u100 100) u120 120)⟩,⟨⟨(R u7 Z723 7),Z6795,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1885,Z3534,(R Z5287 u115 115)⟩,⟨⟨(R u84 Z1008 84),(R (R Z7128 u28 28) u92 92),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3764,(R Z5431 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18471 ok18471)
