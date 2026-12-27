import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s39545 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 7674755358550294872112) (lf 57349)) (node (lf 2886000675) (lf 864776894657495068) (lf 2886000675) (lf 2886000675)) (node (lf 56630687899719) (lf 13422395464) (lf 56630687899719) (lf 56630687899719)) (node (lf 15637979301) (lf 7453223273088327909388) (lf 15637979301) (lf 15637979301))) (node (node (lf 9740205152082650513412) (lf 3490145) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8633913991695816810634) (lf 94561624227880) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314768067) (lf 15704342614) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411962059) (lf 6125012669280108625942) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 5435957257) (lf 9060401192) (lf 5435957257) (lf 5435957257)) (node (lf 11215841098488869093392) (lf 8634031084182186917932) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916739) (lf 7453115184498247565320) (lf 14295916739) (lf 14295916739)) (node (lf 140754200477928) (lf 8560081968405024210970) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 85232590957989897410068490) (lf 109960223178824) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732417495893935505438) (lf 14227767350) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510321741) (lf 8560081958509419560968) (lf 6510321741) (lf 6510321741)) (node (lf 3244303) (lf 7674728330355460833316) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1138821) (lf 3408193) (lf 936859785516154954) (lf 1138821)) (node (lf 11611185315) (lf 837755298369716252) (lf 11611185315) (lf 11611185315)) (node (lf 1646665) (lf 126457259802696) (lf 1646665) (lf 1646665)) (node (lf 108203214782563847118798886) (lf 7674755338759085572108) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 24740957921293) (lf 3391859) (lf 24740957921293) (lf 24740957921293)) (node (lf 11068532857727317475340) (lf 128649974431784) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1695823) (lf 101164197568520) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 7010510428015306260502) (lf 1957999) (lf 1957999))) (node (node (lf 10134659219) (lf 11543085067) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 136347495350324) (lf 12550824099) (lf 12550824099)) (node (lf 120960574849172) (lf 7674521149379438624776) (lf 120960574849172) (lf 120960574849172)) (node (lf 140753327849660) (lf 765702099425329184) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 51129505521691) (lf 1053958870366240852) (lf 51129505521691) (lf 51129505521691)) (node (lf 106115691421881) (lf 8633977048683239768122) (lf 106115691421881) (lf 106115691421881)) (node (lf 52232909938767) (lf 8191246156226359771144) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244315) (lf 8560081975002093977638) (lf 3244315) (lf 3244315)))) (node (node (node (lf 872488965) (lf 3342663) (lf 8781541999571487998020) (lf 872488965)) (node (lf 126455515504774) (lf 109961632350236) (lf 126455515504774) (lf 126455515504774)) (node (lf 57729259970569) (lf 14630469708) (lf 57729259970569) (lf 57729259970569)) (node (lf 135805726941351) (lf 765693303332274196) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 253969) (lf 3473789) (lf 253969) (lf 253969)) (node (lf 8707655931444491223180) (lf 622632) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893198023) (lf 792723702625468452) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 7674755344256643710998) (lf 974899) (lf 974899))) (node (node (lf 10537312403) (lf 102258474139659) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 119852807847988) (lf 16711688377) (lf 16711688377)) (node (lf 8120967253) (lf 891787497707929608) (lf 8120967253) (lf 8120967253)) (node (lf 2105537) (lf 891820483057057824) (lf 2105537) (lf 2105537))) (node (node (lf 990895282651873420) (lf 1053965467436007520) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 5033746499) (lf 119859250413626) (lf 5033746499) (lf 5033746499)) (node (lf 53332689952801) (lf 828743704692031500) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227941) (lf 7674737338654227218470) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3539285) (lf 13221601413) (lf 13221601413)) (node (lf 32438613270563) (lf 981870486714236956) (lf 32438613270563) (lf 32438613270563)) (node (lf 936859236700815496) (lf 9150566961834990714964) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13282196222757367775272) (lf 7674638249566820237332) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1433739) (lf 85771235803164) (lf 1433739) (lf 1433739)) (node (lf 11879702695) (lf 16643981352) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573321) (lf 111063023444042) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023543) (lf 7453223280784909303834) (lf 2023543) (lf 2023543))) (node (node (lf 12416376969) (lf 1138742) (lf 12416376969) (lf 12416376969)) (node (lf 855787295844221082) (lf 15704342580) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 121510733373595) (lf 7305658325498614562824) (lf 121510733373595) (lf 121510733373595)) (node (lf 3547567) (lf 7674593222366639472676) (lf 3547567) (lf 3547567))) (node (node (lf 14966579355) (lf 85767007567900) (lf 14966579355) (lf 14966579355)) (node (lf 11953832472922519257092) (lf 8265096213702441074752) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7181459523) (lf 7010456379322219577356) (lf 7181459523) (lf 7181459523)) (node (lf 3440941) (lf 7453376411968333201450) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548869) (lf 3359035) (lf 8560226095687728234544) (lf 548869)) (node (lf 12013838499) (lf 981870486713958428) (lf 12013838499) (lf 12013838499)) (node (lf 56630687948871) (lf 116561655005256) (lf 56630687948871) (lf 56630687948871)) (node (lf 127558517031076) (lf 828755799320117260) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 13490069641) (lf 3178857) (lf 13490069641) (lf 13490069641)) (node (lf 26941055131685) (lf 1035922479140667432) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053962173196812426) (lf 123159932829786) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1071986469458690250) (lf 7305604289999667413014) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 9731940489) (lf 327687) (lf 9731940489) (lf 9731940489)) (node (lf 106114751766673) (lf 1053936877918928940) (lf 106114751766673) (lf 106114751766673)) (node (lf 981901281160872082) (lf 7453151213295266594824) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 140754200363192) (lf 1044936278955327514) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 120407060603027) (lf 13422911560) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405471) (lf 704566) (lf 106115691405471) (lf 106115691405471)) (node (lf 6241755165) (lf 936849886690279432) (lf 6241755165) (lf 6241755165)) (node (lf 3178773) (lf 7674755351953225105444) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1138823) (lf 3547567) (lf 1044957171689521246) (lf 1138823)) (node (lf 56628003282983) (lf 7379562406379015110684) (lf 56628003282983) (lf 56628003282983)) (node (lf 40136939708425) (lf 116554004594764) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608643271) (lf 5682272796012252938260) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 130304007577771) (lf 12482723880) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449747535) (lf 666609718919331852) (lf 7449747535) (lf 7449747535)) (node (lf 13503516619794991923246) (lf 7305703369191469744150) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10403111059) (lf 105557411659787) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461703204) (lf 954868679756480564) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 5839052823) (lf 6493947543058389352456) (lf 5839052823) (lf 5839052823)) (node (lf 17248805055) (lf 999889283538255904) (lf 17248805055) (lf 17248805055))) (node (node (lf 10478164982626875817996) (lf 126452897726550) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 141300197744817) (lf 1008908577555447866) (lf 141300197744817) (lf 141300197744817)) (node (lf 12913148743045081579550) (lf 8191264170624869285896) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3375389) (lf 909828290939273254) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3391821) (lf 8560226106682844512324) (lf 1409392645)) (node (lf 57727112241189) (lf 981870486714155036) (lf 57727112241189) (lf 57727112241189)) (node (lf 7047028745) (lf 15033172044) (lf 7047028745) (lf 7047028745)) (node (lf 9076870068535266394278) (lf 891794094777696276) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 385035) (lf 85771235426332) (lf 385035) (lf 385035)) (node (lf 1433647) (lf 1035944469373550632) (lf 1433647) (lf 1433647)) (node (lf 16040714439) (lf 101166210834470) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 747682203089240090) (lf 679987) (lf 679987))) (node (node (lf 14295474325) (lf 116557561364534) (lf 14295474325) (lf 14295474325)) (node (lf 32439015923739) (lf 116554004594740) (lf 32439015923739) (lf 32439015923739)) (node (lf 1549304248285167688) (lf 6272631650169745866760) (lf 1549304248285167688) (lf 1549304248285167688)) (node (lf 3162371) (lf 936857579513495584) (lf 3162371) (lf 3162371))) (node (node (lf 2214846491) (lf 15436144742) (lf 2214846491) (lf 2214846491)) (node (lf 14161584323) (lf 128655343566906) (lf 14161584323) (lf 14161584323)) (node (lf 12986944728738600452128) (lf 7453151215494289850380) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227943) (lf 8560199068592405823526) (lf 3227943) (lf 3227943)))) (node (node (node (lf 73735) (lf 3359067) (lf 73735) (lf 73735)) (node (lf 90068884532267570048622602) (lf 1116978477548617756) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1044949476249731208) (lf 126458065109076) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 136904835915977) (lf 7453367392674450538516) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695879) (lf 1008892087766876188) (lf 1695879) (lf 1695879)) (node (lf 12819226795) (lf 837764094462738476) (lf 12819226795) (lf 12819226795)) (node (lf 114912791167120) (lf 909831586588475454) (lf 114912791167120) (lf 114912791167120)) (node (lf 7986798679) (lf 7453232287984164061210) (lf 7986798679) (lf 7986798679))) (node (node (lf 12349259924) (lf 954865381221548043) (lf 12349259924) (lf 12349259924)) (node (lf 12953559227) (lf 12482723894) (lf 12953559227) (lf 12953559227)) (node (lf 120410684874907) (lf 6494019600652427411464) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227913) (lf 7453250307880231714852) (lf 3227913) (lf 3227913))) (node (node (lf 999903581552459926) (lf 1053928081825529884) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13490495683) (lf 1008911876090413120) (lf 13490495683) (lf 13490495683)) (node (lf 1859779) (lf 7674539165976971395084) (lf 1859779) (lf 1859779)) (node (lf 3178801) (lf 8781559999676346351658) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 155659) (lf 3522875) (lf 891820490707484740) (lf 155659)) (node (lf 15235080355) (lf 10469408796) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768226848774) (lf 13422477384) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273482279) (lf 909828289194442764) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 221195) (lf 3457387) (lf 221195) (lf 221195)) (node (lf 59926403964965) (lf 5100699688) (lf 59926403964965) (lf 59926403964965)) (node (lf 42336231399437) (lf 9150639022727563657306) (lf 42336231399437) (lf 42336231399437)) (node (lf 1071985919098699946) (lf 855766396733489174) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14026940553) (lf 94561490010123) (lf 14026940553) (lf 14026940553)) (node (lf 864788446912544912) (lf 8634085127377715462188) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762974726246480931749908) (lf 6051207670890045292552) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 893021) (lf 7453367395972985421850) (lf 893021) (lf 893021))) (node (node (lf 6862900449933387776138) (lf 123151745384459) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325103) (lf 1053965465221333046) (lf 12819325103) (lf 12819325103)) (node (lf 15101305045) (lf 8560145008904202862600) (lf 15101305045) (lf 15101305045)) (node (lf 3162391) (lf 6494019617145101828134) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204363) (lf 3227973) (lf 7674728344649111994430) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 8633941003393546321948) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 14227767372) (lf 7047028807) (lf 7047028807)) (node (lf 131407277777063) (lf 6272586620770541846548) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 95118293082253) (lf 3449251) (lf 95118293082253) (lf 95118293082253)) (node (lf 130303739125901) (lf 12885426216) (lf 130303739125901) (lf 130303739125901)) (node (lf 6375989319) (lf 909804098395127820) (lf 6375989319) (lf 6375989319)) (node (lf 16040943823) (lf 909828289865531414) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161240211) (lf 116557561364532) (lf 14161240211) (lf 14161240211)) (node (lf 34638307680295) (lf 12885426228) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232641372183) (lf 7453178234893030866952) (lf 52232641372183) (lf 52232641372183)) (node (lf 16040845503) (lf 909818389160312864) (lf 16040845503) (lf 16040845503))) (node (node (lf 103914386186389) (lf 1138774) (lf 103914386186389) (lf 103914386186389)) (node (lf 9445602264933595545776) (lf 8265096210403906191418) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 15101321423) (lf 8560226073697495678984) (lf 15101321423) (lf 15101321423)) (node (lf 3522845) (lf 1071957877524906022) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3457359) (lf 8560199086184591867974) (lf 4630683653)) (node (lf 26940786647049) (lf 10469605404) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035271) (lf 16643981388) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870067985174806694) (lf 7674584206371291693076) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647215) (lf 85771235541020) (lf 647215) (lf 647215)) (node (lf 7449485359) (lf 704552) (lf 7449485359) (lf 7449485359)) (node (lf 53331750412365) (lf 909820591472197674) (lf 53331750412365) (lf 53331750412365)) (node (lf 2023603) (lf 882790193923620890) (lf 2023603) (lf 2023603))) (node (node (lf 1237015) (lf 119852807667723) (lf 1237015) (lf 1237015)) (node (lf 105016045559987) (lf 123151745466420) (lf 105016045559987) (lf 105016045559987)) (node (lf 52232909840411) (lf 7305649318299359805448) (lf 52232909840411) (lf 52232909840411)) (node (lf 3252619) (lf 1071967769371164704) (lf 3252619) (lf 3252619))) (node (node (lf 2080595991) (lf 15704612970) (lf 2080595991) (lf 2080595991)) (node (lf 15235342531) (lf 8265042170506912530496) (lf 15235342531) (lf 15235342531)) (node (lf 123709958095056) (lf 8781316788803793485836) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457321) (lf 7305703380186586021930) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1122439) (lf 3490139) (lf 1122439) (lf 1122439)) (node (lf 102815948431523) (lf 9150566931048665137180) (lf 102815948431523) (lf 102815948431523)) (node (lf 50032947060803) (lf 14630469718) (lf 50032947060803) (lf 50032947060803)) (node (lf 59930564976683) (lf 7674755343157132083220) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 7600842271574581133446) (lf 10469212171) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040583343) (lf 105564659515436) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 5460866824533992112136) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 7231889373497756303386) (lf 16712130791) (lf 16712130791))) (node (node (lf 1269787) (lf 12483387450) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 1008916274136809526) (lf 12953559197) (lf 12953559197)) (node (lf 990912328639266970) (lf 7453250292487068925960) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3178765) (lf 7453277329477995986980) (lf 3178765) (lf 3178765))) (node (node (lf 10625756950164884652048) (lf 774704901438930972) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13490495621) (lf 8634085138372831739968) (lf 13490495621) (lf 13490495621)) (node (lf 15772442819) (lf 765688905285763084) (lf 15772442819) (lf 15772442819)) (node (lf 3309873) (lf 1044936280431722544) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 548883) (lf 3277119) (lf 909835988728627270) (lf 548883)) (node (lf 1351717) (lf 85767678771228) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 119860189937736) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 56631493189671) (lf 7305793435686459179020) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1269899) (lf 3309935) (lf 1269899) (lf 1269899)) (node (lf 59926672416781) (lf 136347495333928) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114947140) (lf 136354475212896) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315497005) (lf 6493992586751244533782) (lf 7315497005) (lf 7315497005))) (node (node (lf 1543675923) (lf 954857684640038923) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 136350985551916) (lf 3691421747) (lf 3691421747)) (node (lf 120960574963908) (lf 7010438362724686807048) (lf 120960574963908) (lf 120960574963908)) (node (lf 2105533) (lf 7674755346455666966554) (lf 2105533) (lf 2105533))) (node (node (lf 8043618172539877081226) (lf 1138764) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356162593) (lf 15704342582) (lf 35738356162593) (lf 35738356162593)) (node (lf 1826911) (lf 8560172030501967134728) (lf 1826911) (lf 1826911)) (node (lf 3293463) (lf 828759099599880230) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597587) (lf 3211591) (lf 8560199081786545356862) (lf 1597587)) (node (lf 127005338427555) (lf 900805693153017884) (lf 127005338427555) (lf 127005338427555)) (node (lf 57729796874309) (lf 704588) (lf 57729796874309) (lf 57729796874309)) (node (lf 131407143526599) (lf 7305604288900155785236) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 774698310208405636) (lf 3375485) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915460010125) (lf 1035937872303685672) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027448523) (lf 909811794976522266) (lf 14027448523) (lf 14027448523)) (node (lf 1076488969238724782) (lf 8560145016600784257046) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 46732801122323) (lf 123154631229492) (lf 46732801122323) (lf 46732801122323)) (node (lf 65424633159703) (lf 1008916274136809524) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510272585) (lf 747672307484590088) (lf 6510272585) (lf 6510272585)) (node (lf 140753462083774) (lf 909823886718533664) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 121506572181645) (lf 1053962168901124186) (lf 121506572181645) (lf 121506572181645)) (node (lf 1153027620096901296) (lf 1053944574500323386) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1008928926708908190) (lf 6051198665889813790732) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3277089) (lf 7305793449980110340134) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074084997) (lf 3260753) (lf 8560226109981379395658) (lf 11074084997)) (node (lf 10920940892388331929636) (lf 8265096193911231774748) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 114912455598217) (lf 1117009263874195540) (lf 114912455598217) (lf 114912455598217)) (node (lf 57731273269289) (lf 7674593213570546450452) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1302673) (lf 85771235721244) (lf 1302673) (lf 1302673)) (node (lf 4228243495) (lf 14630469672) (lf 4228243495) (lf 4228243495)) (node (lf 12396576851988690042896) (lf 936845487368699952) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 135255098540210) (lf 6125057707475405668378) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 84023517546408279781031942) (lf 123154631229494) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015911276699) (lf 1035951066443415604) (lf 105015911276699) (lf 105015911276699)) (node (lf 104576584825608357357895706) (lf 6272640657369000624136) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3318163) (lf 6494001601647080685604) (lf 3318163) (lf 3318163))) (node (node (lf 6375596055) (lf 16644137080) (lf 6375596055) (lf 6375596055)) (node (lf 46734143692867) (lf 1008911876090331200) (lf 46734143692867) (lf 46734143692867)) (node (lf 140752589652176) (lf 7674521151578461880332) (lf 140752589652176) (lf 140752589652176)) (node (lf 3260715) (lf 1044936280029069354) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122313) (lf 3244383) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 128653330300956) (lf 129205167055019) (lf 129205167055019)) (node (lf 99740291179273090748661770) (lf 15033172054) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407546245323) (lf 8560226080294565445652) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 3288473613) (lf 109960491499560) (lf 3288473613) (lf 3288473613)) (node (lf 35737416605737) (lf 981879282807177260) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107619411) (lf 6272523563778688778248) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988264583272) (lf 8191120065332397817882) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 50031738740763) (lf 12885426187) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356244535) (lf 622646) (lf 35738356244535) (lf 35738356244535)) (node (lf 6241869909) (lf 7231916385199915925512) (lf 6241869909) (lf 6241869909)) (node (lf 3293453) (lf 1044936279626416164) (lf 3293453) (lf 3293453))) (node (node (lf 10625756967207516209168) (lf 8486276978811053899804) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 43435608825923) (lf 136352327729216) (lf 43435608825923) (lf 43435608825923)) (node (lf 15906660549) (lf 891789696731185164) (lf 15906660549) (lf 15906660549)) (node (lf 3424565) (lf 7453367408067613327408) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90117) (lf 3408183) (lf 8191264192615101841456) (lf 90117)) (node (lf 6644129827) (lf 900805692213329948) (lf 6644129827) (lf 6644129827)) (node (lf 47834057990211) (lf 954873077937373256) (lf 47834057990211) (lf 47834057990211)) (node (lf 15906414757) (lf 828753600296828940) (lf 15906414757) (lf 15906414757))) (node (node (lf 9740205152083120300038) (lf 3514795) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8633913990596238000266) (lf 900814488306286632) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 981897982089117834) (lf 16643981398) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407411962027) (lf 6493947550754970746902) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288604689) (lf 5771689995) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 116559775957036) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916691) (lf 7674476113383164837896) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410315186360) (lf 855785094605422618) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 102815008792731) (lf 1008916276754251848) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732417495893667069982) (lf 1117009263874179126) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6510321693) (lf 882806691161735176) (lf 6510321693) (lf 6510321693)) (node (lf 3260687) (lf 7453376408669798318116) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1204357) (lf 3440961) (lf 999910180299456586) (lf 1204357)) (node (lf 11611185285) (lf 8043618171436002656284) (lf 11611185285) (lf 11611185285)) (node (lf 44535120453701) (lf 128656283091016) (lf 44535120453701) (lf 44535120453701)) (node (lf 108203214755541699262988326) (lf 8191264172823892541452) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 42334217674757) (lf 3424627) (lf 42334217674757) (lf 42334217674757)) (node (lf 11068532859376786243596) (lf 442408) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436465227) (lf 909801899371872264) (lf 5436465227) (lf 5436465227)) (node (lf 1648378493627318318) (lf 7453232285785140805654) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 10403094675) (lf 11543863340) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 1008908577555300404) (lf 12550824083) (lf 12550824083)) (node (lf 5839151127) (lf 693629111553441800) (lf 5839151127) (lf 5839151127)) (node (lf 17249001695) (lf 792723697592205344) (lf 17249001695) (lf 17249001695))) (node (node (lf 15944730714125) (lf 14228185172) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691421873) (lf 109963645616186) (lf 106115691421873) (lf 106115691421873)) (node (lf 105784551419033653416149022) (lf 8560181037701221892104) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3277083) (lf 855785095410728998) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1409359877) (lf 3162443) (lf 7674755369545411149892) (lf 1409359877)) (node (lf 1035923583015338118) (lf 9150485866255372320796) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047094345) (lf 1117012562409111628) (lf 7047094345) (lf 7047094345)) (node (lf 131407143297191) (lf 101165002129428) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385041) (lf 3506557) (lf 385041) (lf 385041)) (node (lf 8707709976289488486540) (lf 116554004594728) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972619) (lf 101166076616740) (lf 14966972619) (lf 14966972619)) (node (lf 1007699) (lf 8191264178321450680342) (lf 1007699) (lf 1007699))) (node (node (lf 14295408787) (lf 109960223064118) (lf 14295408787) (lf 14295408787)) (node (lf 16644571321) (lf 123151745384500) (lf 16644571321) (lf 16644571321)) (node (lf 8120868937) (lf 909801896485847048) (lf 8120868937) (lf 8120868937)) (node (lf 17249018081) (lf 909834881834975264) (lf 17249018081) (lf 17249018081))) (node (node (lf 8117414155484147122316) (lf 15033491552) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 97322144410151951708749891) (lf 8634085135074296856634) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6510321697) (lf 7010429357724455305228) (lf 6510321697) (lf 6510321697)) (node (lf 3309861) (lf 8560181054193896308774) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 3178841) (lf 11074183301) (lf 11074183301)) (node (lf 58827831877675) (lf 1008892084881113116) (lf 58827831877675) (lf 58827831877675)) (node (lf 8560226109437932765320) (lf 8486511196778003169364) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621361843598065704) (lf 909828289731313684) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 1695883) (lf 981870486713761803) (lf 1695883) (lf 1695883)) (node (lf 12819243183) (lf 900814488306352172) (lf 12819243183) (lf 12819243183)) (node (lf 123709085524113) (lf 114361558327376) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147495) (lf 6272640667264605274138) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416360585) (lf 864793387331960843) (lf 12416360585) (lf 12416360585)) (node (lf 855787295844155546) (lf 16643981364) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 122610245066955) (lf 7453232278088559411208) (lf 122610245066955) (lf 122610245066955)) (node (lf 3383707) (lf 8560036937906308562980) (lf 3383707) (lf 3383707))) (node (node (lf 12819095703) (lf 954848888546983964) (lf 12819095703) (lf 12819095703)) (node (lf 11953868501719538221060) (lf 8634031095177303195712) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13060772241828601151522) (lf 7231817308207136849932) (lf 13060772241828601151522) (lf 13060772241828601151522)) (node (lf 3457325) (lf 7674755355251759988778) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 155655) (lf 3391803) (lf 891817192172601406) (lf 155655)) (node (lf 15235063971) (lf 1008892084880834588) (lf 15235063971) (lf 15235063971)) (node (lf 98530627489893313900199942) (lf 9150539933640156676168) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 129757540286628) (lf 7453250294686092181516) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 900799099506311300) (lf 3228009) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 1053936877918584872) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478159274122) (lf 9150593986731289870426) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1071986469458690218) (lf 7453178242589612261398) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 11879456909) (lf 1105960) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 11543429164) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1744981) (lf 7674512142180183867400) (lf 1744981) (lf 1744981)) (node (lf 1007723) (lf 7305766421785276301338) (lf 1007723) (lf 1007723))) (node (node (lf 120409073885339) (lf 116553870311435) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575611) (lf 136347495612470) (lf 12953575611) (lf 12953575611)) (node (lf 15101305051) (lf 1044936277747367944) (lf 15101305051) (lf 15101305051)) (node (lf 3195157) (lf 8191264186018032074788) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204359) (lf 3457347) (lf 1071984267011932264) (lf 1204359)) (node (lf 56628540153895) (lf 864776895462899740) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436416071) (lf 981901273039798348) (lf 5436416071) (lf 5436416071)) (node (lf 128108608643239) (lf 7453160227091591118868) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 81000834017446539126980612) (lf 3375481) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059301) (lf 1116994970222805032) (lf 103915460059301) (lf 103915460059301)) (node (lf 5302214727) (lf 747674512212148236) (lf 5302214727) (lf 5302214727)) (node (lf 16040943847) (lf 7453277321781414592534) (lf 16040943847) (lf 16040943847))) (node (node (lf 12013723795) (lf 105562444922932) (lf 12013723795) (lf 12013723795)) (node (lf 1387172460461703188) (lf 105558888153140) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52232641470535) (lf 828747002958528520) (lf 52232641470535) (lf 52232641470535)) (node (lf 16577847519) (lf 792724797103849504) (lf 16577847519) (lf 16577847519))) (node (node (lf 10478164980977407000588) (lf 128652189450326) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115557171377) (lf 1053944574500241466) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025195727) (lf 8560199052099731406856) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391773) (lf 936849888703545382) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3457357) (lf 8781587035567761784900) (lf 2483134469)) (node (lf 26940786663433) (lf 1008892084881031196) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455614661) (lf 1117015860944044108) (lf 114912455614661) (lf 114912455614661)) (node (lf 8781695141208057757862) (lf 909808493555613716) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 647179) (lf 85765396856843) (lf 647179) (lf 647179)) (node (lf 3288719403) (lf 1053958868151468072) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 909818392046288934) (lf 16040845519) (lf 16040845519)) (node (lf 111830139851395718072385586) (lf 765696601867157530) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14295408773) (lf 9060401206) (lf 14295408773) (lf 14295408773)) (node (lf 11585104751532957909034) (lf 1008922871206674484) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1549304248956272712) (lf 6493992579054663139336) (lf 1549304248956272712) (lf 1549304248956272712)) (node (lf 3187075) (lf 936859778536783904) (lf 3187075) (lf 3187075))) (node (node (lf 2214846487) (lf 15435874315) (lf 2214846487) (lf 2214846487)) (node (lf 15235326147) (lf 136351925076026) (lf 15235326147) (lf 15235326147)) (node (lf 123710025212113) (lf 7674512144379207122956) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260711) (lf 8781559997477323096102) (lf 3260711) (lf 3260711)))) (node (node (node (lf 188423) (lf 3391835) (lf 188423) (lf 188423)) (node (lf 90068884532267569981440010) (lf 8265123215508996046876) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1663051) (lf 128657088397396) (lf 1663051) (lf 1663051)) (node (lf 16712016073) (lf 7674728321559367811092) (lf 16712016073) (lf 16712016073))) (node (node (lf 1433759) (lf 1053928081825431559) (lf 1433759) (lf 1433759)) (node (lf 16040452267) (lf 8633913990591875072044) (lf 16040452267) (lf 16040452267)) (node (lf 123159329751184) (lf 936859781019861066) (lf 123159329751184) (lf 123159329751184)) (node (lf 7986798647) (lf 6494019610548032061466) (lf 7986798647) (lf 7986798647))) (node (node (lf 101165137297544) (lf 102260353220619) (lf 101165137297544) (lf 101165137297544)) (node (lf 12685107373) (lf 1116994970222805046) (lf 12685107373) (lf 12685107373)) (node (lf 999920078253867210) (lf 7010528434717234380808) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3260681) (lf 828759099465662500) (lf 3260681) (lf 3260681))) (node (node (lf 35736342749213) (lf 10469310492) (lf 35736342749213) (lf 35736342749213)) (node (lf 14295802051) (lf 12885606464) (lf 14295802051) (lf 14295802051)) (node (lf 1859747) (lf 8559982881516640485388) (lf 1859747) (lf 1859747)) (node (lf 3211569) (lf 909828291610361904) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286731) (lf 3162431) (lf 909834889216999492) (lf 286731)) (node (lf 12013887651) (lf 837755296490635292) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768159698950) (lf 1117002666804428872) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61029942616135) (lf 936849886958714892) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 352267) (lf 3162479) (lf 352267) (lf 352267)) (node (lf 59926403964941) (lf 119852807651368) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132727140421) (lf 136354072559706) (lf 51132727140421) (lf 51132727140421)) (node (lf 1941613) (lf 909809593067241494) (lf 1941613) (lf 1941613))) (node (node (lf 14027202705) (lf 94561624227851) (lf 14027202705) (lf 14027202705)) (node (lf 105564995960976) (lf 123156845821996) (lf 105564995960976) (lf 105564995960976)) (node (lf 121510330785989) (lf 6124994647185017716744) (lf 121510330785989) (lf 121510330785989)) (node (lf 1711434936395595868) (lf 7674728324857902694426) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 8043492070650799079562) (lf 123154631229516) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819325087) (lf 15033172022) (lf 12819325087) (lf 12819325087)) (node (lf 15101304989) (lf 7305793433487435923464) (lf 15101304989) (lf 15101304989)) (node (lf 3211543) (lf 828755801064947750) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335435) (lf 3260741) (lf 7453376422963449479230) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 105563585773596) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4899528713) (lf 1117009263874179148) (lf 4899528713) (lf 4899528713)) (node (lf 135805324288199) (lf 828747003763834900) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 95118293049477) (lf 3539321) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 954873077803057192) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449731143) (lf 909804098797781004) (lf 7449731143) (lf 7449731143)) (node (lf 16040943791) (lf 1044936278686892054) (lf 16040943791) (lf 16040943791))) (node (node (lf 7748434236364146507923) (lf 5771788299) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 109956263641140) (lf 30239992635415) (lf 30239992635415)) (node (lf 6510272597) (lf 7674539163777948139528) (lf 6510272597) (lf 6510272597)) (node (lf 140753999085790) (lf 936839987327189024) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 103914386186381) (lf 136348502523990) (lf 103914386186381) (lf 103914386186381)) (node (lf 1153027620231151800) (lf 8634031091878768312378) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101321375) (lf 5534689831825006821388) (lf 15101321375) (lf 15101321375)) (node (lf 3178785) (lf 7305766428382346068006) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630814725) (lf 3178833) (lf 8191291226307494019142) (lf 4630814725)) (node (lf 57727649128485) (lf 1116978477548535836) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912455614601) (lf 1008922871206690900) (lf 114912455614601) (lf 114912455614601)) (node (lf 1908841) (lf 828753600833699860) (lf 1908841) (lf 1908841))) (node (node (lf 81605370723245044590002182) (lf 837755296490422283) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3154468903) (lf 136347495612456) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412361) (lf 101166881923120) (lf 53331750412361) (lf 53331750412361)) (node (lf 1859795) (lf 891797393312579610) (lf 1859795) (lf 1859795))) (node (node (lf 10256632915856606773254) (lf 119856096297014) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105016045559979) (lf 704564) (lf 105016045559979) (lf 105016045559979)) (node (lf 50033349713947) (lf 7453223270889304653832) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260675) (lf 1044949469739221024) (lf 3260675) (lf 3260675))) (node (node (lf 4228112411) (lf 16643981319) (lf 4228112411) (lf 4228112411)) (node (lf 14161633475) (lf 8633977051981774651456) (lf 14161633475) (lf 14161633475)) (node (lf 140752589668572) (lf 5682272791614206427148) (lf 140752589668572) (lf 140752589668572)) (node (lf 3162411) (lf 7453277332776530870314) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1237127) (lf 3539291) (lf 1237127) (lf 1237127)) (node (lf 129204227498147) (lf 8634085118581622439964) (lf 129204227498147) (lf 129204227498147)) (node (lf 58829040083011) (lf 1117012562409111638) (lf 58829040083011) (lf 58829040083011)) (node (lf 61030076604459) (lf 8191264177221939052564) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187857) (lf 10470121500) (lf 1187857) (lf 1187857)) (node (lf 1450033) (lf 8043681230626878980140) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 5682227753418909384712) (lf 5839167571) (lf 5839167571)) (node (lf 2023655) (lf 7305676349792728727578) (lf 2023655) (lf 2023655))) (node (node (lf 32437673631771) (lf 954868679756480523) (lf 32437673631771) (lf 32437673631771)) (node (lf 12684992669) (lf 13422362678) (lf 12684992669) (lf 12684992669)) (node (lf 999919527894007962) (lf 8560054936911655288840) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195149) (lf 7674638258362913259556) (lf 3195149) (lf 3195149))) (node (node (lf 10625756967207516225564) (lf 6862963500321660567580) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 14295801989) (lf 123158187999296) (lf 14295801989) (lf 14295801989)) (node (lf 15772442787) (lf 101164465258508) (lf 15772442787) (lf 15772442787)) (node (lf 3326257) (lf 7453340386469849055280) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 548899) (lf 3309887) (lf 936857586492899398) (lf 548899)) (node (lf 29140078338083) (lf 1053928081825644572) (lf 29140078338083) (lf 29140078338083)) (node (lf 1035937878814244998) (lf 8634085142770878251080) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 61029808136231) (lf 7453367388276404027404) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1400971) (lf 3342703) (lf 1400971) (lf 1400971)) (node (lf 11068262641749675245580) (lf 109955995058216) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 100344827939109294114947084) (lf 128658296356966) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941739) (lf 7453223278585886048278) (lf 1941739) (lf 1941739))) (node (node (lf 1812111379) (lf 981879282806915083) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 102258474139700) (lf 3959857203) (lf 3959857203)) (node (lf 120960574963860) (lf 7231799291609604079624) (lf 120960574963860) (lf 120960574963860)) (node (lf 1941725) (lf 8191264180520473935898) (lf 1941725) (lf 1941725))) (node (node (lf 1286173) (lf 116554004594699) (lf 1286173) (lf 1286173)) (node (lf 175926223028272) (lf 16643981366) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690034775) (lf 8781532959386884407304) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326231) (lf 7305703377987562766374) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597603) (lf 3227975) (lf 7674737355146901635140) (lf 1597603)) (node (lf 95668720124038) (lf 8043681221830785957916) (lf 95668720124038) (lf 95668720124038)) (node (lf 44535120437257) (lf 1008926169741606988) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407143526567) (lf 7453178241490100633620) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 774704907479523466) (lf 3391869) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 130303739076749) (lf 13422362664) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448519) (lf 909811795379175450) (lf 14027448519) (lf 14027448519)) (node (lf 958563) (lf 7305793441184017317910) (lf 958563) (lf 958563))) (node (node (lf 46732801187861) (lf 1105972) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578662) (lf 13422362676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 8120967255) (lf 765686706262507528) (lf 8120967255) (lf 8120967255)) (node (lf 135255903944894) (lf 111063023042592) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 846763051944411276) (lf 14630469643) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1597507) (lf 12482953274) (lf 1597507) (lf 1597507)) (node (lf 1843297) (lf 6124985642184786214924) (lf 1843297) (lf 1843297)) (node (lf 3293473) (lf 7453367402570055188518) (lf 3293473) (lf 3293473)))) (node (node (node (lf 13221568645) (lf 3293521) (lf 8560289163674697580624) (lf 13221568645)) (node (lf 10920940892388331913224) (lf 8634031075386093895708) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 128106595131529) (lf 8265123246295321624660) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500509225) (lf 7453250299084138692628) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1433745) (lf 954848888546885643) (lf 1433745) (lf 1433745)) (node (lf 7449468967) (lf 15033172008) (lf 7449468967) (lf 7449468967)) (node (lf 12396644407632502292496) (lf 104465953677374) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 991349) (lf 6272631660065350516762) (lf 991349) (lf 991349))) (node (node (lf 86871553228934) (lf 128652189450294) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015911211163) (lf 15033172020) (lf 105015911211163) (lf 105015911211163)) (node (lf 104576584816600607743361050) (lf 6494001586253917896712) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326211) (lf 828753601907441700) (lf 3326211) (lf 3326211))) (node (node (lf 6375858207) (lf 774704900767809564) (lf 6375858207) (lf 6375858207)) (node (lf 46734412128323) (lf 1053947873035124800) (lf 46734412128323) (lf 46734412128323)) (node (lf 1859683) (lf 6125012663782550487052) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 7453340383171314171946) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740061023700435124228) (lf 3277151) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 129205167022243) (lf 9150638988642703196188) (lf 129205167022243) (lf 129205167022243)) (node (lf 99740291233317385788735498) (lf 1117015860944044118) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407546245291) (lf 8781587009179482718228) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 5435957261) (lf 5100601355) (lf 5435957261) (lf 5435957261)) (node (lf 26941055115281) (lf 11543347244) (lf 26941055115281) (lf 26941055115281)) (node (lf 6107586627) (lf 6493884492663606050824) (lf 6107586627) (lf 6107586627)) (node (lf 141303956299961) (lf 8781415875692177211418) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 85231410240267290920763402) (lf 12886040640) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 34638576148527) (lf 136347495530550) (lf 34638576148527) (lf 34638576148527)) (node (lf 6241869901) (lf 7305703361494888349704) (lf 6241869901) (lf 6241869901)) (node (lf 3326221) (lf 7453340379872779288612) (lf 3326221) (lf 3326221))) (node (node (lf 1335331) (lf 8633850931400998748188) (lf 1335331) (lf 1335331)) (node (lf 56629748359235) (lf 109956934762568) (lf 56629748359235) (lf 56629748359235)) (node (lf 15235326117) (lf 909804095509102604) (lf 15235326117) (lf 15235326117)) (node (lf 3473717) (lf 7674728336952530599984) (lf 3473717) (lf 3473717)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 8560199074089963962416) (lf 155653)) (node (lf 11208532131) (lf 85767007666204) (lf 11208532131) (lf 11208532131)) (node (lf 56630151012419) (lf 8265096218100487585864) (lf 56630151012419) (lf 56630151012419)) (node (lf 129757943185604) (lf 7453232280287582666764) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 9731907717) (lf 3162467) (lf 9731907717) (lf 9731907717)) (node (lf 8633913991695749628042) (lf 954857684640038952) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1053955576127045770) (lf 8486511200076538052698) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 131407411765419) (lf 828747003898052630) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436088337) (lf 119856096297000) (lf 5436088337) (lf 5436088337)) (node (lf 11215908654132681310224) (lf 9150539918246993887276) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14698569923) (lf 5682263782215928414216) (lf 14698569923) (lf 14698569923)) (node (lf 140754200477880) (lf 891813891624452122) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 120407194837147) (lf 1035937874518523976) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732412989545260630046) (lf 123151745466422) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241820749) (lf 891813890416492552) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 7674737337554715590692) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335429) (lf 3506497) (lf 1044946176573243466) (lf 1335429)) (node (lf 94569074278532) (lf 8633913981795782049820) (lf 94569074278532) (lf 94569074278532)) (node (lf 4899528773) (lf 9150639012831959007304) (lf 4899528773) (lf 4899528773)) (node (lf 108203214782563847118569510) (lf 8560199054298754662412) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 42334217805837) (lf 3473779) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390292645) (lf 102260353220648) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465223) (lf 909801899774525448) (lf 5436465223) (lf 5436465223)) (node (lf 13503516619794991923246) (lf 828755799991205910) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 12013707411) (lf 3624304651) (lf 12013707411) (lf 12013707411)) (node (lf 102266595197074) (lf 12482723892) (lf 102266595197074) (lf 102266595197074)) (node (lf 6376054855) (lf 6051225685288554807304) (lf 6376054855) (lf 6376054855)) (node (lf 17248936159) (lf 909817289648668704) (lf 17248936159) (lf 17248936159))) (node (node (lf 18143888187405) (lf 14227767307) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 102260353368122) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913153249393756454942) (lf 8781541966586139164680) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3293467) (lf 882806693175001126) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2483101701) (lf 3195211) (lf 8560199085085080240196) (lf 2483101701)) (node (lf 26940786663461) (lf 954848888547278876) (lf 26940786663461) (lf 26940786663461)) (node (lf 5436416009) (lf 1035951066443415628) (lf 5436416009) (lf 5436416009)) (node (lf 135805189808295) (lf 855765297221861396) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647185) (lf 3539325) (lf 647185) (lf 647185)) (node (lf 8707709974640019669132) (lf 981901273039798312) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714443) (lf 909817292534661156) (lf 16040714443) (lf 16040714443)) (node (lf 1007667) (lf 8560199059796312801302) (lf 1007667) (lf 1007667))) (node (node (lf 117108525670547) (lf 5100716043) (lf 117108525670547) (lf 117108525670547)) (node (lf 1531963) (lf 622644) (lf 1531963) (lf 1531963)) (node (lf 8120967241) (lf 936823494652723208) (lf 8120967241) (lf 8120967241)) (node (lf 17249018049) (lf 936856480001851424) (lf 17249018049) (lf 17249018049))) (node (node (lf 990895282651824268) (lf 15033171979) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 13356277955) (lf 123157785346106) (lf 13356277955) (lf 13356277955)) (node (lf 53332555735073) (lf 7231790286609372577804) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162407) (lf 7674755353052736733222) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 3227993) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 1053928081825906716) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1044945627757707400) (lf 123159530176596) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16712016103) (lf 1044936278552674324) (lf 16712016103) (lf 16712016103))) (node (node (lf 1302663) (lf 981870490002604060) (lf 1302663) (lf 1302663)) (node (lf 16040468655) (lf 11543150636) (lf 16040468655) (lf 16040468655)) (node (lf 123159329751240) (lf 127555697860712) (lf 123159329751240) (lf 123159329751240)) (node (lf 8121147479) (lf 828753601236353050) (lf 8121147479) (lf 8121147479))) (node (node (lf 101165137297544) (lf 900822184887795723) (lf 101165137297544) (lf 101165137297544)) (node (lf 846779546229620890) (lf 954865381221548086) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 122610245066907) (lf 7674593206973476683784) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178761) (lf 7010528450110397169700) (lf 3178761) (lf 3178761))) (node (node (lf 14966579351) (lf 85767678656540) (lf 14966579351) (lf 14966579351)) (node (lf 11953868503918762827780) (lf 116561118134336) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1892579) (lf 7305604284502109274124) (lf 1892579) (lf 1892579)) (node (lf 3506477) (lf 8191264189316566958122) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 286727) (lf 3440955) (lf 909831590682116158) (lf 286727)) (node (lf 11476983971) (lf 1035913683047710748) (lf 11476983971) (lf 11476983971)) (node (lf 98531217785703672605851654) (lf 1008916274136924232) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129757942939812) (lf 7453277316283856453644) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 1138699) (lf 3309929) (lf 1138699) (lf 1138699)) (node (lf 59926672416811) (lf 11543085096) (lf 59926672416811) (lf 59926672416811)) (node (lf 44535388921925) (lf 126458467762266) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071986469458493610) (lf 8559982887014198624278) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 14026940557) (lf 327691) (lf 14026940557) (lf 14026940557)) (node (lf 105564995961004) (lf 8634058105779951190060) (lf 105564995961004) (lf 105564995961004)) (node (lf 6241820693) (lf 5682272789415183171592) (lf 6241820693) (lf 6241820693)) (node (lf 1007707) (lf 7453340374375221149722) (lf 1007707) (lf 1007707))) (node (node (lf 120409073901723) (lf 116557561364556) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953575599) (lf 14630469686) (lf 12953575599) (lf 12953575599)) (node (lf 14832853205) (lf 7453340364479616499720) (lf 14832853205) (lf 14832853205)) (node (lf 3227925) (lf 8191291207615796346916) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335431) (lf 3178821) (lf 7305793463174249873470) (lf 1335431)) (node (lf 56628540203047) (lf 864776896133988380) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874311) (lf 1008922871206674508) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805726957799) (lf 7674521155976508391444) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 81000834017453136398098442) (lf 3408249) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 95119232770189) (lf 900825483422728232) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989323) (lf 792710508485935116) (lf 6375989323) (lf 6375989323)) (node (lf 131407411994831) (lf 8560081966206000955414) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 14161207443) (lf 5100699659) (lf 14161207443) (lf 14161207443)) (node (lf 11363716796102272647188) (lf 981890277923356724) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 47834326425623) (lf 7010456377123196321800) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577847487) (lf 101166210138144) (lf 16577847487) (lf 16577847487))) (node (node (lf 10478164982626875768844) (lf 1106006) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 141300197695665) (lf 12482871354) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321435) (lf 8781559980984648679432) (lf 15101321435) (lf 15101321435)) (node (lf 3440925) (lf 999900283486847014) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3490125) (lf 7674755370644922777670) (lf 4630618117)) (node (lf 57727649128487) (lf 1035913683047907356) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595147973) (lf 15435874380) (lf 128106595147973) (lf 128106595147973)) (node (lf 9076843046387410583718) (lf 936830091722489876) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 385055) (lf 85771235524636) (lf 385055) (lf 385055)) (node (lf 3288719399) (lf 14227767336) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 909818392448942118) (lf 1712209) (lf 1712209)) (node (lf 2023651) (lf 101165404782618) (lf 2023651) (lf 2023651))) (node (node (lf 117108525670533) (lf 5771804683) (lf 117108525670533) (lf 117108525670533)) (node (lf 11585104751532957909018) (lf 14227767348) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1794139) (lf 828752500516749320) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 999910174259494944) (lf 3195139) (lf 3195139))) (node (node (lf 4228128799) (lf 15436177510) (lf 4228128799) (lf 4228128799)) (node (lf 13624729795) (lf 900825483691229248) (lf 13624729795) (lf 13624729795)) (node (lf 141302345490641) (lf 8191020978444014092300) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309863) (lf 8191291208715307974694) (lf 3309863) (lf 3309863)))) (node (node (node (lf 319495) (lf 3440987) (lf 319495) (lf 319495)) (node (lf 102816082665643) (lf 8634058096983858167836) (lf 102816082665643) (lf 102816082665643)) (node (lf 50033081294923) (lf 136353669906516) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355080093896) (lf 7453376399873705295892) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1695903) (lf 1053928081825431563) (lf 1695903) (lf 1695903)) (node (lf 12819226791) (lf 102266124582956) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322158224) (lf 936859781422514250) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7986667575) (lf 828755800259641370) (lf 7986667575) (lf 7986667575))) (node (node (lf 12349259912) (lf 981886979388424203) (lf 12349259912) (lf 12349259912)) (node (lf 12685107357) (lf 12885426230) (lf 12685107357) (lf 12685107357)) (node (lf 999920078253867162) (lf 7231889363602151653384) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3293449) (lf 7010555471708161441828) (lf 3293449) (lf 3293449))) (node (node (lf 53330676293661) (lf 1116978477548240924) (lf 53330676293661) (lf 53330676293661)) (node (lf 14295834821) (lf 8634058116775067467840) (lf 14295834821) (lf 14295834821)) (node (lf 15772475619) (lf 8781343810401557757964) (lf 15772475619) (lf 15772475619)) (node (lf 3244337) (lf 936849889374634032) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548875) (lf 3211583) (lf 936856486981271620) (lf 548875)) (node (lf 15235113123) (lf 85767007682588) (lf 15235113123) (lf 15235113123)) (node (lf 127007486189767) (lf 8265123239698251857992) (lf 127007486189767) (lf 127007486189767)) (node (lf 61029942616103) (lf 1044936278015803404) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 614411) (lf 3244399) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 128649974415400) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388872717) (lf 126458870415456) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315742797) (lf 6125057705276382412822) (lf 7315742797) (lf 7315742797))) (node (node (lf 936845489248239752) (lf 837764092583575563) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 105564995944592) (lf 126455380754476) (lf 105564995944592) (lf 105564995944592)) (node (lf 117112149942421) (lf 6272568599774962565128) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105581) (lf 7453376403172240179226) (lf 2105581) (lf 2105581))) (node (node (lf 8043618172539944263818) (lf 128652189450316) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 864796144299262110) (lf 15435874358) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 14832803997) (lf 7674728314962298044424) (lf 14832803997) (lf 14832803997)) (node (lf 3227927) (lf 7453250308979743342630) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597579) (lf 3342661) (lf 7674737351848366751806) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 900805692481929244) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 57729259986953) (lf 119852807929932) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805324288167) (lf 7010456383720266088468) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 6346382602072256233604) (lf 3187075) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 130304007577765) (lf 109956934729768) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449862223) (lf 101165137092630) (lf 7449862223) (lf 7449862223)) (node (lf 16040911055) (lf 7305766419586253045782) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 9328836660) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 954873077803057204) (lf 34638307581975) (lf 34638307581975)) (node (lf 5839167561) (lf 8559982879317617229832) (lf 5839167561) (lf 5839167561)) (node (lf 140753999085758) (lf 101166478606368) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 121506572230797) (lf 1008926169741606923) (lf 121506572230797) (lf 121506572230797)) (node (lf 1153027620231151792) (lf 116560715481146) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 14967070927) (lf 5682263784414951669772) (lf 14967070927) (lf 14967070927)) (node (lf 3211553) (lf 7453340380972290916390) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9463472261) (lf 3211601) (lf 8560226107782356140102) (lf 9463472261)) (node (lf 57727112224777) (lf 954848888681562140) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 1035944469373567060) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500755017) (lf 7231871355800711905300) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1187979) (lf 864776894657298443) (lf 1187979) (lf 1187979)) (node (lf 4228243499) (lf 1035947767908483112) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395977) (lf 909823889604427824) (lf 53331750395977) (lf 53331750395977)) (node (lf 1859763) (lf 909811792090497050) (lf 1859763) (lf 1859763))) (node (node (lf 10256777031044682629126) (lf 123154362794038) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 103916399583387) (lf 1053962166686400564) (lf 103916399583387) (lf 103916399583387)) (node (lf 104576584825608357357961290) (lf 7674584199774221926408) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3285391) (lf 1044957166320730144) (lf 3285391) (lf 3285391))) (node (node (lf 6375596059) (lf 16644104312) (lf 6375596059) (lf 6375596059)) (node (lf 15235375299) (lf 109964048269376) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564942032) (lf 7231799293808627335180) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3195179) (lf 855785095679164458) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1368199) (lf 3162463) (lf 1368199) (lf 1368199)) (node (lf 129205167038635) (lf 123155772080156) (lf 129205167038635) (lf 129205167038635)) (node (lf 58829979623499) (lf 1035951066443415638) (lf 58829979623499) (lf 58829979623499)) (node (lf 58830516477995) (lf 8560199058696801173524) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1140957193) (lf 105557411561483) (lf 1140957193) (lf 1140957193)) (node (lf 35737416622125) (lf 8633977040986658373676) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107603027) (lf 630578716770140168) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 7453250302382673575962) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 981890277923356683) (lf 50031738724379) (lf 50031738724379)) (node (lf 864795044787617948) (lf 116553870311478) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1810525) (lf 828759097586614280) (lf 1810525) (lf 1810525)) (node (lf 3244301) (lf 8560081973902582349860) (lf 3244301) (lf 3244301))) (node (node (lf 87046201075363972919820304) (lf 774704902915325980) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 954873085387358340) (lf 9150593972437638709312) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638225093) (lf 855760899175350284) (lf 15638225093) (lf 15638225093)) (node (lf 3375413) (lf 8560145030894435418160) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 1044943977549987910) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 10469425180) (lf 29140078370853) (lf 29140078370853)) (node (lf 1035941177416278150) (lf 123158724870216) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 65427854647335) (lf 7453376395475658784780) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1663115) (lf 3482023) (lf 1663115) (lf 1663115)) (node (lf 11068532859376786292772) (lf 5100716072) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 100344827939107644646129676) (lf 136354877866086) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906726061) (lf 6494001593950499291158) (lf 15906726061) (lf 15906726061))) (node (node (lf 1812127763) (lf 1008900880973791243) (lf 1812127763) (lf 1812127763)) (node (lf 3557187603) (lf 5771804724) (lf 3557187603) (lf 3557187603)) (node (lf 117112082825364) (lf 7305586267904576503816) (lf 117112082825364) (lf 117112082825364)) (node (lf 1941693) (lf 8560199061995336056858) (lf 1941693) (lf 1941693))) (node (node (lf 18143888236565) (lf 981901273039798283) (lf 18143888236565) (lf 18143888236565)) (node (lf 175926223028256) (lf 900822185156345914) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690034767) (lf 7453376393276635529224) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162395) (lf 7453277330577507614758) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 8191246189211708604484) (lf 7158066364012550996100)) (node (lf 1035923583015338118) (lf 8265042150715703230492) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047028805) (lf 1035947767908483148) (lf 7047028805) (lf 7047028805)) (node (lf 127008828350631) (lf 7674539170375017906196) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 774704907278172292) (lf 3416479) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 6936768500368374268044) (lf 116553870311464) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14966989007) (lf 111058526748704) (lf 14966989007) (lf 14966989007)) (node (lf 958547) (lf 7674728322658879438870) (lf 958547) (lf 958547))) (node (node (lf 10182836931262867980292) (lf 425995) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11437512784544503578646) (lf 1117002666804314164) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120885321) (lf 792708304429383688) (lf 8120885321) (lf 8120885321)) (node (lf 2105593) (lf 127555697704992) (lf 2105593) (lf 2105593))) (node (node (lf 990878240020267148) (lf 14630871130) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4765294659) (lf 8265123232001670463546) (lf 4765294659) (lf 4765294659)) (node (lf 6510338129) (lf 6272559594774731063308) (lf 6510338129) (lf 6510338129)) (node (lf 3326241) (lf 7674728331454972461094) (lf 3326241) (lf 3326241)))) (node (node (node (lf 10000375941) (lf 3342673) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 116558702215196) (lf 1400875) (lf 1400875)) (node (lf 128107132035209) (lf 8634058127770183745620) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621361843598311496) (lf 828759098391920660) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 1695889) (lf 954848892238331932) (lf 1695889) (lf 1695889)) (node (lf 7449600047) (lf 15435874344) (lf 7449600047) (lf 7449600047)) (node (lf 12396644407632502259728) (lf 108864000188486) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958549) (lf 6493992588950267789338) (lf 958549) (lf 958549))) (node (node (lf 10134659209) (lf 1105974) (lf 10134659209) (lf 10134659209)) (node (lf 102816351084699) (lf 1117015860944044084) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610379350219) (lf 828753600028393480) (lf 122610379350219) (lf 122610379350219)) (node (lf 3350935) (lf 7305658340891777351716) (lf 3350935) (lf 3350935))) (node (node (lf 10671579287) (lf 85765531172892) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 12885524544) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181492323) (lf 6272586616372495335436) (lf 7181492323) (lf 7181492323)) (node (lf 3326251) (lf 7305793452179133595690) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9740205138888510980100) (lf 3318163) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 6862972516324592599178) (lf 136349911810076) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129206509461699) (lf 15435874390) (lf 129206509461699) (lf 129206509461699)) (node (lf 130307900334283) (lf 8781695095570539806740) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 2214731785) (lf 9328754728) (lf 2214731785) (lf 2214731785)) (node (lf 35737416572945) (lf 954857684774584364) (lf 35737416572945) (lf 35737416572945)) (node (lf 6107586579) (lf 7231754255613330292744) (lf 6107586579) (lf 6107586579)) (node (lf 136905775456441) (lf 7305703371390492999706) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 85232590831888008332066826) (lf 109956263641095) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576148511) (lf 981901273039798326) (lf 34638576148511) (lf 34638576148511)) (node (lf 6241869853) (lf 7453277314084833198088) (lf 6241869853) (lf 6241869853)) (node (lf 3162383) (lf 7305793448880598712356) (lf 3162383) (lf 3162383))) (node (node (lf 2617548835) (lf 94568469331996) (lf 2617548835) (lf 2617548835)) (node (lf 47834058006599) (lf 981894675969966152) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906709701) (lf 936825693675978764) (lf 15906709701) (lf 15906709701)) (node (lf 3506485) (lf 7453376415266868084784) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 8781560002974881234992) (lf 286725)) (node (lf 11476967587) (lf 85767678754844) (lf 11476967587) (lf 11476967587)) (node (lf 56630687883331) (lf 8486457146985404858440) (lf 56630687883331) (lf 56630687883331)) (node (lf 129757943185572) (lf 7674593209172499939340) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 13490004101) (lf 3457383) (lf 13490004101) (lf 13490004101)) (node (lf 1417261) (lf 94563771711528) (lf 1417261) (lf 1417261)) (node (lf 1053962173398212746) (lf 8634085152666482901082) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 129207851638955) (lf 7010456384819777716246) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5436219409) (lf 123151745089547) (lf 5436219409) (lf 5436219409)) (node (lf 106114751783085) (lf 1008900880974135340) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 666607513789169672) (lf 14698569875) (lf 14698569875)) (node (lf 136905708339384) (lf 909828290133966874) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 102814874558611) (lf 13422878792) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405487) (lf 126450683002934) (lf 106115691405487) (lf 106115691405487)) (node (lf 6241820701) (lf 909828288926007304) (lf 6241820701) (lf 6241820701)) (node (lf 3326223) (lf 8560181053094384680996) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597573) (lf 3522881) (lf 1044949475108126800) (lf 1597573)) (node (lf 1368103) (lf 102265050841116) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 136352864600136) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777123) (lf 8781559983183671934988) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 80999653353768227677749252) (lf 3539315) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 1053944574500093992) (lf 97318390292621) (lf 97318390292621)) (node (lf 6376005711) (lf 666609718516678668) (lf 6376005711) (lf 6376005711)) (node (lf 1648378493358686254) (lf 7453250300183650320406) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 14161191059) (lf 102258474123275) (lf 14161191059) (lf 14161191059)) (node (lf 29140480991253) (lf 900825483422728244) (lf 29140480991253) (lf 29140480991253)) (node (lf 6376054807) (lf 6272586614173472079880) (lf 6376054807) (lf 6376054807)) (node (lf 17248936127) (lf 936838887815544864) (lf 17248936127) (lf 17248936127))) (node (node (lf 51129505521685) (lf 14228217940) (lf 51129505521685) (lf 51129505521685)) (node (lf 141300197744825) (lf 981886979388571706) (lf 141300197744825) (lf 141300197744825)) (node (lf 12913153249393488019486) (lf 7674755336560062316552) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3326235) (lf 891813892429758502) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630585349) (lf 3342667) (lf 8191291225207982391364) (lf 4630585349)) (node (lf 22542605918217) (lf 85767678951452) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729796874249) (lf 1053965465221333068) (lf 57729796874249) (lf 57729796874249)) (node (lf 9076870068535266394310) (lf 882786895388737556) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 253963) (lf 3383707) (lf 253963) (lf 253963)) (node (lf 8707709976289488437388) (lf 1008922871206674472) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972615) (lf 909817292937314340) (lf 14966972615) (lf 14966972615)) (node (lf 811091) (lf 8781559988681230073878) (lf 811091) (lf 811091))) (node (node (lf 10537312389) (lf 116553870131211) (lf 10537312389) (lf 10537312389)) (node (lf 34638576050203) (lf 136347495530548) (lf 34638576050203) (lf 34638576050203)) (node (lf 1549291054145634376) (lf 6125057697579801018376) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 17248821441) (lf 909835981346619424) (lf 17248821441) (lf 17248821441))) (node (node (lf 1302559) (lf 15033524320) (lf 1302559) (lf 1302559)) (node (lf 13624713411) (lf 126456320278586) (lf 13624713411) (lf 13624713411)) (node (lf 6510223393) (lf 7305577262904345001996) (lf 6510223393) (lf 6510223393)) (node (lf 3211559) (lf 8191264187117543702566) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 3277145) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 10469687324) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044949476249747592) (lf 9150593983432754987092) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638257865) (lf 7453340371076686266388) (lf 15638257865) (lf 15638257865))) (node (node (lf 1433735) (lf 1008892084880637963) (lf 1433735) (lf 1433735)) (node (lf 11745452199) (lf 11543167020) (lf 11745452199) (lf 11745452199)) (node (lf 1008921229322158224) (lf 909831586185822270) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 8121147447) (lf 7305658335394219212826) (lf 8121147447) (lf 8121147447))) (node (node (lf 10067542152) (lf 102259682131979) (lf 10067542152) (lf 10067542152)) (node (lf 855786745484361882) (lf 102260353220662) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 122610245001371) (lf 8560036922513145774088) (lf 122610245001371) (lf 122610245001371)) (node (lf 3211529) (lf 7305676355290286866468) (lf 3211529) (lf 3211529))) (node (node (lf 14966841503) (lf 1008892084880736284) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853827) (lf 9150539929242110165056) (lf 117111478853827) (lf 117111478853827)) (node (lf 1925347) (lf 7453178237092054122508) (lf 1925347) (lf 1925347)) (node (lf 3522861) (lf 8560199070791429079082) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 548871) (lf 3506491) (lf 1044939579503476798) (lf 548871)) (node (lf 12013854883) (lf 1053928081825628188) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 1053952271081717832) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 882806691430170636) (lf 1892455) (lf 1892455))) (node (node (lf 106507) (lf 3359083) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 109955995041832) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 128657491050586) (lf 44535388921869) (lf 44535388921869)) (node (lf 1062978719843958954) (lf 747680004065984534) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 11879456905) (lf 1138728) (lf 11879456905) (lf 11879456905)) (node (lf 97318457409680) (lf 119858310889516) (lf 97318457409680) (lf 97318457409680)) (node (lf 5704818709) (lf 675614713043927048) (lf 5704818709) (lf 5704818709)) (node (lf 1007675) (lf 7305793443383040573466) (lf 1007675) (lf 1007675))) (node (node (lf 120409073868947) (lf 119856096297036) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575583) (lf 1035951066443415606) (lf 12953575583) (lf 12953575583)) (node (lf 14832853149) (lf 7674701293364533772296) (lf 14832853149) (lf 14832853149)) (node (lf 3277077) (lf 8560226089090658467876) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597575) (lf 3195205) (lf 7453367415764194721854) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 8265006121918684200988) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120453641) (lf 1053958868151468108) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407277777095) (lf 6125012668180596998164) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 95117487743109) (lf 3424633) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125925) (lf 1053947873035026472) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449731147) (lf 101164466003980) (lf 7449731147) (lf 7449731147)) (node (lf 131407411994799) (lf 855785094336987158) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12013756563) (lf 116553870114827) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461588500) (lf 1008911876090232884) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 65427317907527) (lf 7305604282303086018568) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577716415) (lf 891803990382395424) (lf 16577716415) (lf 16577716415))) (node (node (lf 86322065875085) (lf 704523) (lf 86322065875085) (lf 86322065875085)) (node (lf 869299194305118384) (lf 954865381355978810) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025195679) (lf 8191291192222633558024) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490077) (lf 1044936279760633894) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3440975) (lf 8191264204709729747014) (lf 2483200005)) (node (lf 57727112241161) (lf 1053928081825824796) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 15704342604) (lf 110514274869385) (lf 110514274869385)) (node (lf 9076870068535266164902) (lf 7453223277486374420500) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 647199) (lf 85765531074571) (lf 647199) (lf 647199)) (node (lf 4228259887) (lf 123151745466408) (lf 4228259887) (lf 4228259887)) (node (lf 44535523156041) (lf 909820591069544490) (lf 44535523156041) (lf 44535523156041)) (node (lf 2023635) (lf 855768595756744730) (lf 2023635) (lf 2023635))) (node (node (lf 954848892909928580) (lf 9328836662) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11585104749883086422042) (lf 1117009263874179124) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 51133398212635) (lf 7231862342004387381256) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227907) (lf 1044946171204288544) (lf 3227907) (lf 3227907))) (node (node (lf 6375612447) (lf 15704342539) (lf 6375612447) (lf 6375612447)) (node (lf 14161600707) (lf 900825484362317888) (lf 14161600707) (lf 14161600707)) (node (lf 1153045214564942032) (lf 8559955859918876213260) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326247) (lf 8560226090190170095654) (lf 3326247) (lf 3326247)))) (node (node (node (lf 581639) (lf 3473755) (lf 581639) (lf 581639)) (node (lf 129204361732267) (lf 119857237147676) (lf 129204361732267) (lf 129204361732267)) (node (lf 58829174317131) (lf 1053962166686400598) (lf 58829174317131) (lf 58829174317131)) (node (lf 1925227) (lf 7674737328758622568468) (lf 1925227) (lf 1925227))) (node (node (lf 1695919) (lf 1053928084040663068) (lf 1695919) (lf 1695919)) (node (lf 16040452263) (lf 8633941012189639344172) (lf 16040452263) (lf 16040452263)) (node (lf 123159329702032) (lf 1044946172076949578) (lf 123159329702032) (lf 123159329702032)) (node (lf 2040055) (lf 7010528444612839030810) (lf 2040055) (lf 2040055))) (node (node (lf 12349243528) (lf 1053944576715079738) (lf 12349243528) (lf 12349243528)) (node (lf 12953559213) (lf 109956934729782) (lf 12953559213) (lf 12953559213)) (node (lf 999920078253801626) (lf 7305676339897124077576) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326217) (lf 7305703376888051138596) (lf 3326217) (lf 3326217))) (node (node (lf 10625612834976808796176) (lf 774704901304713244) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111478853765) (lf 119859653066816) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007331) (lf 747674506507845644) (lf 15504007331) (lf 15504007331)) (node (lf 3260721) (lf 999900284157935664) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 286739) (lf 3244351) (lf 1044942878038360132) (lf 286739)) (node (lf 8338730055520019054755) (lf 954848888547098652) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927851487757353094) (lf 8634058121173113978952) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 57731273252903) (lf 7453340366678639755276) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1155211) (lf 3285391) (lf 1155211) (lf 1155211)) (node (lf 59926672416805) (lf 426024) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 128657893703776) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742765) (lf 6272631657866327261206) (lf 7315742765) (lf 7315742765))) (node (node (lf 1204243) (lf 94567328743468) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 128654404042796) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 6493929528659879837704) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105565) (lf 7674737332057157451802) (lf 2105565) (lf 2105565))) (node (node (lf 8043618171440365453450) (lf 622603) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 1117019159478976566) (lf 1581121) (lf 1581121)) (node (lf 1008927827197329564) (lf 8191237149027105013768) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3277079) (lf 8560054953404329705510) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3162439) (lf 7674755366246876266558) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 7822320292945868685340) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436416069) (lf 123151745466444) (lf 5436416069) (lf 5436416069)) (node (lf 128108608413863) (lf 7231817312605183361044) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 702640716170477700) (lf 3219847) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 130304007577741) (lf 1008916274136809512) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465414) (lf 765696606900404250) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040911023) (lf 7453340372176197894166) (lf 16040911023) (lf 16040911023))) (node (node (lf 29139004465171) (lf 119852807651339) (lf 29139004465171) (lf 29139004465171)) (node (lf 65425170161703) (lf 109956934729780) (lf 65425170161703) (lf 65425170161703)) (node (lf 8120885333) (lf 738665108095631368) (lf 8120885333) (lf 8120885333)) (node (lf 140753998954686) (lf 909820588183601184) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 103914386137229) (lf 1008926172627337306) (lf 103914386137229) (lf 103914386137229)) (node (lf 1153027620231119024) (lf 981886979388653626) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14967070879) (lf 666609712812425228) (lf 14967070879) (lf 14967070879)) (node (lf 3244321) (lf 8560145025396877279270) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000343173) (lf 3244369) (lf 8191291228506517274698) (lf 10000343173)) (node (lf 57727649128457) (lf 8043735265026314502172) (lf 57727649128457) (lf 57727649128457)) (node (lf 128107132035269) (lf 14227783764) (lf 128107132035269) (lf 128107132035269)) (node (lf 66527500754985) (lf 7453232284685629177876) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1187975) (lf 85767007469579) (lf 1187975) (lf 1187975)) (node (lf 7449468971) (lf 1053962166686400552) (lf 7449468971) (lf 7449468971)) (node (lf 101553310987325458780586000) (lf 909823890007081008) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1728691) (lf 936833390257373210) (lf 1728691) (lf 1728691))) (node (node (lf 10256777044239291965446) (lf 123151745204235) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015911276715) (lf 14630469684) (lf 105015911276715) (lf 105015911276715)) (node (lf 104576584825608357357961242) (lf 8560027915313891016712) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293443) (lf 6272640672762163413028) (lf 3293443) (lf 3293443))) (node (node (lf 4228112407) (lf 16643981323) (lf 4228112407) (lf 4228112407)) (node (lf 1613893) (lf 105558888251456) (lf 1613893) (lf 1613893)) (node (lf 140752589668560) (lf 7453160222693544607756) (lf 140752589668560) (lf 140752589668560)) (node (lf 3244331) (lf 909828291207708714) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1630343) (lf 3211615) (lf 1630343) (lf 1630343)) (node (lf 102816082649251) (lf 126454307012636) (lf 102816082649251) (lf 102816082649251)) (node (lf 99739700883462732043010058) (lf 1053965465221333078) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 109412288167125515646877738) (lf 8781559987581718446100) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 2214731789) (lf 109960223064104) (lf 2214731789) (lf 2214731789)) (node (lf 35737416622121) (lf 109962706092076) (lf 35737416622121) (lf 35737416622121)) (node (lf 5704933443) (lf 6051162634893771505672) (lf 5704933443) (lf 5704933443)) (node (lf 8121147497) (lf 7674611231267590848538) (lf 8121147497) (lf 8121147497))) (node (node (lf 32437673615379) (lf 1008911876090232843) (lf 32437673615379) (lf 32437673615379)) (node (lf 1564735) (lf 123151745384502) (lf 1564735) (lf 1564735)) (node (lf 6510321755) (lf 7010555456314998652936) (lf 6510321755) (lf 6510321755)) (node (lf 3260685) (lf 909828290805055524) (lf 3260685) (lf 3260685))) (node (node (lf 10625756967207516225552) (lf 8043555121041219354652) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1630279) (lf 128655746220096) (lf 1630279) (lf 1630279)) (node (lf 15638225061) (lf 882782497342226444) (lf 15638225061) (lf 15638225061)) (node (lf 3391797) (lf 7305793455477668479024) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 1071965575314260038) (lf 1106053)) (node (lf 10773096719422698307588) (lf 1116978477548355612) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1035941177349128326) (lf 9150593976835685220424) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108203214782563847118798918) (lf 7674737324360576057356) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (node (lf 11068532859376786292748) (lf 126450682740776) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 100344827939109294114897932) (lf 136355146301546) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941677) (lf 828753600967917590) (lf 1941677) (lf 1941677))) (node (node (lf 5570256915) (lf 1053936880133685292) (lf 5570256915) (lf 5570256915)) (node (lf 3959873587) (lf 442420) (lf 3959873587) (lf 3959873587)) (node (lf 990909030104334484) (lf 7453160220494521352200) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1810621) (lf 747687700647411744) (lf 1810621) (lf 1810621))) (node (node (lf 18143888236557) (lf 981901276328181844) (lf 18143888236557) (lf 18143888236557)) (node (lf 175926222913568) (lf 8043681238323460374586) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690034719) (lf 7674737322161552801800) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195163) (lf 7674638259462424887334) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1089541) (lf 3293511) (lf 8560181070686570725444) (lf 1089541)) (node (lf 126455045701766) (lf 8633977032190565351452) (lf 126455045701766) (lf 126455045701766)) (node (lf 4899512329) (lf 1053962166686400588) (lf 4899512329) (lf 4899512329)) (node (lf 135805726941383) (lf 747678904554356756) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 139275) (lf 3441021) (lf 139275) (lf 139275)) (node (lf 8707709976289488486564) (lf 123151745384488) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040730831) (lf 111058929401888) (lf 16040730831) (lf 16040730831)) (node (lf 1007735) (lf 7674737329858134196246) (lf 1007735) (lf 1007735))) (node (node (lf 10182981046450943836164) (lf 1138740) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11437512780695877238806) (lf 5771984948) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510256201) (lf 882780298318970888) (lf 6510256201) (lf 6510256201)) (node (lf 2105569) (lf 909831583300042784) (lf 2105569) (lf 2105569))) (node (node (lf 990895282651873428) (lf 1035951068658057312) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 5033730115) (lf 8634058113476532584506) (lf 5033730115) (lf 5033730115)) (node (lf 6510338081) (lf 6493920523659648335884) (lf 6510338081) (lf 6510338081)) (node (lf 3195173) (lf 7453376409769309945894) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3490133) (lf 11074117765) (lf 11074117765)) (node (lf 32438747504683) (lf 9150539909450900865052) (lf 32438747504683) (lf 32438747504683)) (node (lf 1044949476249747652) (lf 119860995244116) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1621353597059530792) (lf 7453277320681902964756) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 1302667) (lf 85767678558219) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 15704342568) (lf 11879702699) (lf 11879702699)) (node (lf 12396644407632368042000) (lf 111063023394890) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 958517) (lf 7305649328194964455450) (lf 958517) (lf 958517))) (node (node (lf 12416376981) (lf 442379) (lf 12416376981) (lf 12416376981)) (node (lf 855787295844221098) (lf 15435874356) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 122610379350171) (lf 7231871349203642138632) (lf 122610379350171) (lf 122610379350171)) (node (lf 3449251) (lf 7453232293481722200100) (lf 3449251) (lf 3449251))) (node (node (lf 12819095707) (lf 900805692213231644) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 954868679890862144) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913024067) (lf 828747003226963980) (lf 6913024067) (lf 6913024067)) (node (lf 3375405) (lf 7453367404769078444074) (lf 3375405) (lf 3375405)))) (node (node (node (lf 79791760605864921497911300) (lf 3342687) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633859947400709554314) (lf 94561490010152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314800843) (lf 1117019159478976598) (lf 129207314800843) (lf 129207314800843)) (node (lf 130307900137643) (lf 693636808134836246) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 3288473609) (lf 116553870016523) (lf 3288473609) (lf 3288473609)) (node (lf 91880723694654925561987088) (lf 8265096202707324796972) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698586323) (lf 7305541231908302716936) (lf 14698586323) (lf 14698586323)) (node (lf 141303956185273) (lf 7453277323980437848090) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 85232590957989897477251082) (lf 954873077803057159) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96111964126363120197550110) (lf 1035944469373550646) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6510321749) (lf 7674638242969750470664) (lf 6510321749) (lf 6510321749)) (node (lf 3211535) (lf 7453367401470543560740) (lf 3211535) (lf 3211535))) (node (node (lf 2885984291) (lf 9150359765465805717532) (lf 2885984291) (lf 2885984291)) (node (lf 56630151028807) (lf 1008916274136842312) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906709669) (lf 6272631652368769122316) (lf 15906709669) (lf 15906709669)) (node (lf 3522869) (lf 7674737344151785357360) (lf 3522869) (lf 3522869)))))))
set_option maxRecDepth 524288 in
private def p39545 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x442411848a1917a228436551f791521e548db51f580d2091c022807aa3e70d1c1bf51f1a2e61fb28f7c5bb09cd47b629981f0a3d703f412582cd222947a60348047088201f28f3c399060947962e084dca3c70e5c189511580d2451c43e87cd045e005c0039114a28f01a43b68799228d47860cd81f09033225c40c511981a644640fb51df872e4776143830aa25744ac18551db85660c528ecc11d03a2024c1a3833502f646dc8ebd13f0f4147561de84a52243007406991210e99474e43e87daa247026c89151d181de13b28e7c5c1094e470a8e6c85309b920c645488309083207442051cb874a0c4a8e4c87d0f4945568aa80d2a38f081c11251c58efe034a845c0d32116135a8e1c0d309ba422e845877ca383042c18551bf833607ba8ded17503dd45fe031917ea37701a407a80a700fa46e68b98774a36f04740a94265868e09928dac57709f2166c2ab518f80ea463a8d9c0eb235146c60498264a35f0be41cf480b917a202a8d6d13f0f6d46ae44b87d8a353036418951a790ba20743bd51a580ee12ec20bc3c5082d468e3ed887d0ef1468608582b30615467e1438302a33b025c08582b322bd466e45788228eb31d6442e51998fb6007443e8756a32f0acc187519585c208ea8c9c6f90e2622b445e88baa3231fec3e8c89d0fa1463e17090fc90d722f4435518d8dce1be419d824d0735202689f87d68ec71d8c40448af916222ba8c5c78501a5462636f831b0655456e100915b2209461e18d8328a30b1e2c45b8766a30712fc0785181821244ea8bfc205044945ae36f831b22d545f6133917b81a644843ea5179916a1f4a8bbc8a90f9145d63db917391521da28b1c06d0496458a8b8c397060945be03580d3227a05628b6c10701a545ae19490eb069945a64638808a2cf027424351658dbe0ca487986f8a2871f548a18300a2c7010c03d4773916e1dca8b0d103060141d6365871320ea227a0bcc77d0fa6034c0bc826aa2bf017c05a515d812601b4100914b22b7099c3e39159916e1f528abc06d229545563be88b50ee144ee04b805501691d76420875981a61d743c3474b8f8a1f343a587590eca20fc89d483b8f02034a3a8c0d30efa1e043a587510eca20ec89dd13b00fd454e454883aa2a31f148a5514f8f9a21f441f514d8fe20c028a5c201046145261e085310825451e03d800502a5451602c9094a28722dc3f55141813a12e407847558eaa034a89fc8a90f2944f63ca88a90f011d563aa87828fe31d643f8513b8012103289cc05f044944de45a8790a26b01ac02280fd226701ec880c0d322021d92898c2ed225f01d411d512d912e1e8a895c39703dd1e5e41b87b28eab1d543cb8152816f025c05b5111a2221f12894c1d102a5449e45a87c4a24b22dc3cf5123840e0a1241bc8b5106d448645b877ea23f1d2c88ec7b303e1446e1cb84a103de034c88cd1010f65065604c8194a22f1e5c44b87caa22b054c03d91138f22444645a8764a21f1ed4886c8b70f15441e04d9106a1430274850510b8eb21f32884c7cd01a61d643c2510785d20a020ccc09903314416100822e833304a40cc510381a61fa4880c8b50ef943fe03a82ed21fb081411d50fb80ee0f1420d50f9804e00ec112508580b6421245cc8b90e25201e04c81988ec31d8440350eba1d6202287bc20f04221b6287ac6690e0143ce45687f7917a1fda3afc8af0ebe208c1cd481fa14a00f23b1c763103e0e72878c39d067a43be40f8801918e2002876c149037d43ae46387f4a14f0cac3fcc713214e1fe2874c31904560cea451c8a30d9521a643488c70f51439e3778734a1cb21c4441880ea1c7231c43450e186c20d8c190827ea1bf22c43fc50dd842a0bac13f50db86e21c8286cc2e904f913be173827e89cb139406e84eea1af181486ac71b0a31434e011803907e94346104820706c9433e1b083650136081c174827ea19b081c155827ca1970e2c1b05089879a4222864c09d09820f3424550c78e861c22862d0b71b6210c46cf50c386021f1445a87e8a1830dac1b250bf81b203742dc50bd898e07942dc4813916a204a85dc74121730dbc39050b7888610ac6d150b580ee105a859c009000a0004252842b0a52102c0aa90b1907a42be44b8796a15b1064319c6290c661b62855c1e502b542a607180e90079429e45888bea14b082410586d8a14701dc2608416a143130c245509f80ee1c04378841ea13b2c641b58bcaa137132c0785099824e142284bc4a309b521d645a8874a12b01c422e808aa1271bbc3825091897a13b2847c071021e022a846c07108b6022a845c8b510a5422604e84c1090517362e685cb0e41420604e83c72101421e25d807708960f1420c508580e2044422c808aa10701c425d84530831420625c8482a0ff12ec2298416a0fb1c4c1cd88bb117a208283dc57b0e1a11d434a90798aaa41de389886920eb231c45c467b8cf641ce1758280a0e3083413e506f853a41b638987e3113a2302835c70d0af611d42ad50698c86090a833c4e109c603c2832c1310325418e36986cf0c9a191c177823aa0c34184632853718f1418629d854118ad417e280850300792f46387831f06f20d2a121c20d05ce090a5e7c5770e1a166c27c855496e32dc429d853d17a12dc65e7854517d12dbe5b88b6f0a8a2e125b8c53b0a7a2dc282ec22b04b1) (ReplayFast.packedGroup 6 0xa2c0cf82670fb621f43bc80a70092399c89dc16320191e5602a81091e1a3cfc100811d03a20244166806d00e2454413387d711521e5489d824d011640e422a81550a5240ca89dc1032275454602a8109082d44ee10082cd24e10bf617e8eff1f3a3f4c7558091068e0b64100919e85fb0bf489d91511dea3a9c70580f91e6e0e640cf91b783a61e8c8d681eea2a30b3c049820122a23a2c6eb81d3068e03e4145826b0fb621f43bc87a51d26067c053800502f545461008093059e075c19a91b71bce0a2c13391510fad46de1008093059e0d1c8cfc26b22bf1f5c8adc8a90f2a1e8a89dc2cf1f2a3ba47518e050126074c1a3811d051609a43ed887d0f4a49e40bd47918962107e7e284531f7d0bf620f82fd1dea3a9c0e98109059e1e8c3c888b50f661fa479b8103073207bc0cd919f22750bf617e8e8b22b6040c76a515b866a075c10082cf1daa0e648ad915191524544783515b812604243db87d703de099c0cd828722754546036879524c220560b18e3a85fb0804049806d059e074c1a3826b0fae1f5445488b70f2a1f243da881522a2040c7498335220a0bf48f9515183a61e8c7588e93073207bc0ce81631c551e8e0e9806d066a46da20fcee9083e040c798441f9f2a0d1c08482cf083e066c89d915f050e1f5445b87eb1e620e64181441f9d4604740e98347012605ec3cf88b70f6a492c7984179a2b61e8c7da8ff31e1a3f6c6c68eb722a203fc100809104960b3420f81791cce01740e880ff0402024412582cd00da33a4673819b1e7e499c8fa807b0106487c7bd8047021a40bc81b844724db180481c5267823a074407f80910eca1da445a88a90f221f4c3db920704ce07c41468bcf0aee41da90fc0ff0106108420b82670faa22dc3bf87b501a607c425085bb09a613b481b4417812e0a1c05c4179823a03fc100809104960b34036804322c61d9445a87490f8a05e400e823109420eec202903300ee105a8a8c0ff0402024412582cd1e7e0ff40cd841fa4e2025c1438289243e3dea20bc06d082e107c3b2860f116a454220bc07b0106011c2108417205d0ff608e81d1012201b40be87a10f3e22a445b87690f2a1f243bf87b500f6020c903823101a607c402383fd0c1e134c93751c9812249b23d1d15b23923e747ca8ee91d460b3c049834703a604743d1817b1e620e640ce8e5724ce1f5445b88150701499e02e8093059e09ac13481fb03fe0a1c1128f5ea2bf024c04b826b04d207fc143915f1ebd44e63eb87d5115222dc3ca877f24ea05523d1c34701260b3c3d188970fb209ac13481fb03fe0a1c89c8f5ea3930b648e483351d163aac68f8ea70122092c07f8347040209ac3ea88b70fd6479c7495263823638aa8e4c2d9239234c477f8e8b01fe092c93151c985b202440e9927b03a60b649338fd2a2b749cc8ad91c91f3a3e546b18ee91c0a0b3c049834701fe010414582690fb621f43bc80a724f3067c79851f7859e0c0a8e4c33523923a2a8add27322b649cc04881d324f23e747ca8d631d463814167834700d20a2c13491f70fad49e60e9809100da0b6493c8d7d1fa63aac70683470402047407a804104d61f5c3ea88a9116e1d3c3e4877f003a08dc06992818776101430784a124ff3ff493ec077083d49e616c81d3012249e493dc347040209ac3ea88b7102a0e1293cc2d903a6499e7538d710496499a93bd13f102d49d62d080d2a4e73ed47f98f0d1fb6363470b82cd0122080412580ff051649c68a18266a4df40bc8199087206d456e7748d311dfe379c77a806d05b2092c047828b22b549b60c0926ba35609aa934c36b06c5499e07f9114a35746ac3d151c981220b6419a8eab1a3e3a9c6eb824b01fe0d1c100828b228609aa40dc87d10351f368e487cc87631c5c38f83b0a4cb0b640e98347220a0e143e488a9102d0ede7f5824b1b0d0ebe1db8719075d498e0eb9114908f2074423516d916a1e7288fc08f01f20a5402580a6847701d401b823a8efb040c04a916d0b8e447c3be52618232054a92fc2c524bb042c189525b8132078492850fd80ea43f292cc20505de44ba8bdd17b04d541ce04d9072a4af01c402c808a8a9f154c2a790748f071e0c069516d894645b28ecc06d23b1495622a808aa4a7044c25d80f0a4a3044c25e80f0a49f4554055478f912e1e3a926c2870601492e1cc81eea49304340e25247812645ba297c52f0a5641d2922c8370ec91d7603480950eba4832921d1251071121e04e8486a483115c274523f81b613a291ed1ad03ed48ee1e09200a4730b4c88252378b1241d291ac113245948ce21084eca46316ec275522f9072211645b8844a45b026c16f80f0a45701a4069877d116a1d9403f8007221148a60349228a27b034c89e8154a45301f4004840a89170274245522780ea0b8407852258876135a911c08322ea07da910c0dd01de0c3a90fc05f017948761cc8a28a4370cd488a5219866a45ba90bc26b002e05ea243c4b9090d485630d86a68f0b034c3c2921390fa2264353521181ba0c4a907d1730fad48362518069078210bc206478181a61e048b9807ea4170acc89c519980d201140ff919904d51e1e3c380d2a4130a1c187520780d20552902c121029d480e06c80eb061d4806339847aa3ff0de40f751fd81d6039411d51fba2e6215a3a8c0690ea147e63be80d2a213)) (q (ReplayFast.packedGroup 6 0x20ec3d9913f03e205542e38529083d1e4608182cb051207fc02782670fae1f643c6913f0f7204fc8f6815482f305e40f38fc7094e1e4292ac3cb07921b628a3d1472252474c85782670ed6001c03d525380f6444c89446ff8dfe0d0a927c4a909b148ee39e9092a473066c05b52258676481e40087f4a40303fc8fcc2cb051207fc8a1d14304cd47ae3e087d6a3cf068c8dd51e582c23a9a8dec19b016946ee08d879ea36b458c3e590af2251453e8a7840ca3330724939513983b244e23f5c0690fd545ae16a926ea2bb023c927510980da4422856c0772159452604991988ebb12ac3ae474b80de1d2a89ac1cb22691e7e16a879ea18b01b493242658126099285bc101244942ae25391e4918f0b3c8f348c5812a4802461c0952475230625a85a8917f12b48a448bd811e46ea45dc653218922de0e59260916b01dc92a48b180ee494a454c1cb240d229e0e591ea91470b4c8ae489f8e1e45aa44ec0630449226e22290b6913301cc855407f80d201fa03dc06900f50206034808080fb01a403e408380d2020a33bc70b0ced156638685588aab1c342aa417b812205ea117c06d045d02ae04780aa84cf024c133417d812205f20c0c0910301103e037840e881b01bc20640a7811e029a23cc09508f1102e037840a882701bc209441180de10420bfc09102fd08ce0368232846f01b411b423180da08c211ac06d04690566035815882ab01ac0aa415780d6055a0a9c06b02a511de04a84768153023c05440ad811e02b2196c6df06590cae36f832a865f1b7c19745118dba1442194c6df065109ae049826a88f7025423d46f98db61be21a5c70f0695156e386855a8aaf1c342ab434f8e1e0d3a1a6c70f069909a60498268912f22c4451480591622012449c8bd113d212645e88488f5722f43d5474f91521d3a445c8a91115219645488648f8322a43e0478d91521e322f1c8b50bc5220e45a91f88e9322d43a44843916a224a414c8b51085209e4148826902320a440847ff90521ffa3f3c8290fcd1ec641487b09103220c4404871910621c242fc88310bd2136441884c8f5f220c3d744b7913a12da1e1c89d0785224644e8890910f2274443484b913a212a415c8c71055223e463888e903b207444d487f903a21fa42ec81d10b920d640e883490fb21f444c488d90fa22323e1c87d0f8521ee44b887a90cf225c43347b9912e1ee23a6c8b70e9920be45b882e8f7f22dc3df4713918a1c4a452c8c30e25227e45d8712910b23043894851917e1c4a365c8a70d95213e45286ca9057227c36545e3910a178a25bc851096d1d6e42784b6878720ac1e1401d8eb600723abc75700391d4e3a9801c8e9f1d3c00e474d8e9a00723a4c7490039465607e80692379461e1a381d305aa0dfa8b1c06d247144a608e806b225143b62ca90ec837b07240de514b80ea46528a2c6df230d441638691b4a1bb1bc487a50d981364372277c09b09dd433604d90d8a147026c866508f80ce423283fc07720fd120e04e8482817b025c05e40b9812e02e2834c07520d1121604e848489130274244423f80ea08fa11ec0750479090603a8240850b026c142427d813609f213fc09b04fd0a0604d8280a0e3026c838428381360a0a33dc09b0cf5106603b841882b701cc0ad40b5812e02d205dc0970175022e038808aa0cb026483241938132064a0c8c0990321065e04c8196883701dc20d441d80ee10727f9c3cd21451f4e02c908e8f8b04448a2424380ea090a3cec73f0e411e2e178918282f301c425080f105e23f2c25484b3083d034e0bc80d31f6a3fcc79f8f0d1fb633a4673927b1b1a1da4733815f20191da612581030392080404882cd00da046c0ce804322c61d943b38769116a22dc45487490f3a1f143e9878b0f6e00740de817d22964414133813f03e2177c27d83490dd60a342bf9074a4f705848065275a06e114c81951bda37a01ea911c28704491f6e3eb88a90ed21e523eac0931c0a395c145811b034609a48d5817a81a705e40698eff1f3a3f4c04881d3068e0b64100826b0fb621f43d28feb1e7206f40af8e5e837b024408d819d02f5034e0de817901a63bd47ca8d7103a63cdc1cc87d51cb6057c7eb47eb8b8e111491147e38be200f23eac0ff033a46f48b147c98ff60ede44e87e281a706f40bc927b01a634c476a87c91c76057c78340d38402024c1678073068e034c13587d5116e1fac93a815f1e76361c1db80fd23cd49d61679274a4f70b3c6b18ee91e6203fc0e98347073249cc72b815f1f511f2612580ff059e458c3bfc76911521fb48f340d3859e024c100834704d61f5445b877f0fae22a43e487690e9e074c036811b0f3e06746a180ff0496010c069914b003a01fc250860f07760fec21084191e8d49d66848e4b01fe092c8f35273833a485e17e81ee8f2b03fc8b141bd82f206f40b08fea837b05e43ca921724e506ee0de871f037549ce0b08fd6a4e349c40cf819d1b9149c66fd81a31c9549be049834704d61f6c43e87790f3e0014053519f859e467a90bd21724d70584783521784020b3c90b879f0236487e0b0815d1cc5485e0b0815d23e73cec0ce8e62a33f040c1cc82fe8f3f024c0e9834724d605ea3cac1611f510bf604987b90f6a225c45b87d90f3e485a0bcc17905fa3ed47f98f0d1fb63adc166809104023cfc08187951c2e) (q (ReplayFast.packedGroup 6 0x347a18e6d0206017420b820284c3025c04982610b8e462c44191d30f66099c0f882872379098625084a7094a12a46d48d9d1b5a079c03b82609cdb072410082cb1cda0424684819d023646ac9594e6d8206080403682cb012639b4684819d02361bfc6a9805f22873b146624f8b83e21edc3c691770e9e455c2ef8cc69d8f05548eb817c9d8b07243ec9159225a1ee48e2817d03e212842a6859d0b7636a40f385b89d8745648e28e77894e12a48a14e6d812e0804165805502c233140388103039201b416580930fae1f648ac913f22ee44b43dc91c522ae12843078e731cda067408d81f102fa16ec2a6859d0dfe39dc0f38f8b1d86495c0aa84530a52413a73bc60f00e203c41788e771d363b1c3e286151d8939de0aa85290b7239dc8274e6d9c5604740aa85291cda39de229841c9ce70724739819d023607c40be854d0b3a39dc0f385c720ad39de2dd84a10b8e16e482b4e73894239c425384a91ce639dc0f38260a567036406d810303920e541cb81ef2563036406d82cb0f761ecc8b8c7f122e24aa28ccd19907294abe028850f02364ab61de813f0f1e1d4a8a1cda90e6236b27a1c00d04020b2c0b9824b1e8637ec6a18f3b051603e413391d30ef2058c1604f4f878a49f27a1c24d04960914100806d0596024c6a18f251e763d3c08480550116058c0b087c5211e11547258e931e963d0c7a3811b03a2041c02891d482e70034100914301fe05cc9488dfaa55701ec0208e10a55308048bc826b254b0d141ca52a181fe080a65ec60f24fa38720b9d143001a034c65e8f3b24023c9402f80ff040201b4165809302be3a4c0e892a5050e02e40868f4b088a4a84041876522f205cc13552a78c1e49f2950c11d03a211140418765226e45b44418155254205f2952c20100da024c45182670c1e1f5c8ac9173238a020c2508421086610747a352a18b4212a495051ab868a32fe0bd91ab04d532f68a192011e4a017c65f8cbd01fe0034100806d0596024c0698e4b02361e5402187650ece449c8bc8749221a08bc8ab826704d6177c37582870692331c0b9c19b02e602d4441810d25473d2c25484a725433d443988f4ca53f132494ec3c50831331e09e929d027d331620b82668fb7080403682cb01261f6c1448e4f198a331c08d879500861d943b3912722f21d24886822f22ae09ac2ef813d027e1bac1a4929da28a13dc94dc82b0fe91f6e07f82010596483c13387db1c9d4a662528f46a3330bc43995143a33203e48a18dfaa52b0ef42065143a332041c06280c101e6003416580d3012e350c7a58071252a3c948a191570f961f3c857881d0d4a3d4417884bf01e2079c0f18f4d1d26047494bc52702a9450e3e28f4f0c2e450a94ac2010596024c14482670fae3cec89f806d02c605847258e930236013c0aa874f0a520eec83f8f46a52703bc1ca523380aa02da8ccc00d04020b2c8cc8dfb1a860a2c13391d30ef248cc160cdfb24e20b047255291851605e2947c2f1099203c2160c049014d0af6160871d057948ce0b18f3aa33300341008d430212015420b8178a2873d1c22992568dff080416582892285107e42984d687b3017c05c426185e203c2101c20102f30b2c8a1400d81a63cc420f81791ac63ea40818ccd19960b2c1bb82611c0a0034145819f0082057c0538ea304061dc2130c1791ac6095c7e48fa904a23d7c08182cb00be48cc14382f904c2395c2ff80bd036e06e437f426180d20724049819d0236010c8cc81ef04c21edc3d9874922e61e3403e813f07b24a42919cfa91ebe0ddc94792931cae057c75181c9199a332c10187650f6607c42dd85c70b7e3f147e3810d097a48cc03e80471f76115c2735233821a48ca949cf5f251e4a4c21f9290a527010c08d807d0ece443409f86010a1e3eea947cfa9199a332c1bb819b033a395c0af8ea304061d949478047252318047dd528fa51a01f42228fc4840744dc1019128a51b017c945c10d016d1bfe39083a7874e1bfa0bcc1791f514a26053800704cd05e60bc816300194a1e08e81c90ee21ddc8b687b902f607bc942c3450fab0e5c1ca400d8596040c702828b033e468c0e480931cae1f5408d8049014e1dd43b887770f1a45b48bc87b9027e04f40be826703e213d42bc9145001a1fd44419147a1c616742aa4179812e04240bc441f9e62040c069841f1ac6451c702828b033e0104939c0a724e61dd28a3d1471f5149ce8b9807aa4cb07240ce80432329451e08182cb06ee499472b805d02be3a8c8a382891ebe49cc1438ccd1996499c941c19b0179451e0e48ccd1996483c8a38f5f04061d94939c07b0106011c22486cb9f7618047e44203823a44dc8bc88a904d2099c37685230692080c19d87610d9549be08680b8a4cf04740e482cb0eca45b40be817b04c2499a907c1ff008a099c907807aa4cb01a408181c9199a332c1658093033a046c021807b0eca1d9c3b5876d22da220c88687b90fe205f409f81f109ea15e42ce855521c622e41468300883f3cc408181c90596024c069841f1c0a0a2c0cf8fa902c2058c7518e57037601ac02488c9014e05e43b887770222022444187b91f8a277c930c4d303e147b634e82c2a347012c0ff8791814e468c133441f9e62025c0848fa902f3040c0e482cb012605840b18ea31cae01ac08e819d0f223d7c92b81791106) (ReplayFast.packedGroup 6 0xca43edc7f710420e6a2e2c43f0b891e5608680fd03920244169820100da025c1bb879500f61d943b3916d224e45e4441910d22c6455c13584a1063e1bac3ed8eab067a01cc0f1815f100603c472f886b05e2046c0ce813f200e1d240be84f7096a15e42aa47db812204743ad4795821a0b4c100806d007e011c7fc80b9050e099c45187d722b2183c8b991c5210e020c1ff8ffc8eb70b4c100806d00f61d9489388830e924a048ab426181fa07241308eab02be397c021819d088a01f43b587b9080f171c0f8426181220b4c100806d023a0984123824f1ee2401422284070c23011c2e2c6011ff1101e03e876511061d2425084a509520eec7fe90070c5e49f2130c11d012209840238ff90b8a0b4c03691271106455c25084a50c1e3d3c7fe426185a60804036807b0eca449c441874922ae128425283bb04c10e9e0aa9117046d0ae622884571ffa3fe429483bd02aa42bc3a942618c1e49fa0d3c4bb09cd05ce3ab80d302e63e5477a8d7100da0b34048824b01fe0ae472d805d02be3a9c0e8811d1e6e069c7f1810d0372101c7b486111fce0e9c13080b50bfe06dc390461180ba03fc12582cd25821db43f8924d24dd101e03681fd23ea011489a87650ece1d342509137224e0eec0aa8231080e183c93e8fe0834f057c7538ef503a202440d388830b8b1d9495f42b981fe3bd404882cd00da0ddc08d80431e6e07240ce87950eca1d9c3b5916d110644343dc81bd02fa04f409f81f106360d2c27a85790b3a203c4388554834f12a42538fe90e623f920bcd2b7094a01dc7f041738eae034c04982cb257201b41008179021a05cc122824b049a354c6988dab00be3d0c08181a70372171415c82668b8b017c0868416857334c40af8d1f023a017c1d38261016a066c762426185760ae439041b9821a06e405b41a7859634c4684819d0236040c6a9805f021a024c8a1417382f2043495c875701a60ddc0b981a71a624abc71d805d02be3a2c0e58260840745a445c41a782f205cc95c8e6d034e080a130c41702060434100806d0596024c13387d722b245cc8e280830942082e21084e8834f01740d342038fb6017c0d3c10d082e4a820bcd2b9040201b43ab80d304c203cc0bc82450496354c6988da71a86072402f82cb01263b0c133828725060b2c0498ec304ce0be40f787b31cee220a0bcc26101e64ae4100875701a60ddc0b98203197232ec6988f19034e38ec02e920119de05e47708f1d050e2274104820b0bfe02f434781b7219e2a5444f8aa6834f03cc06c80db04020b2c1bb87950eca1dac893917925521ee4117915704ce09ac1cb86eb051a0c7c1a6880d22d2201445c833d0b8a069c0e581f4840709840b980f325720b2c0698e6d03924ad40af820301e6036406d91e08407080c143805d240207241658ceb19da3e24760811d114e0ce4199852320b2180405e90430336011c933807a8a4701b4049844901061d9489b9127110622a48ab85270a52148c30a8611112e1d6a95ac1c901e6036406d82cb256a47863f58445072e020c9548764a2e30f1485a4cef81e6036406d82cb088e020c3b291710ed9098695c820100da0b2c3ab80d319de09141258d531a62369c02f8f430392041c1304cefa57208043ab80d306ee05cc0818cef1a623c649578e3b00ba057c74581cb088a171c0bc8083050e1dac05a87b923c133be0b992b91cda4acc02e805f0fb5198e0e481030596047465f870f25861114041876d24ce223436d866319dd4b0e0818ceb20b2499c960c44901054afe2228082a56b33ac67687691ce105ce0b98ed4a55f080416580430f2a48043b287671dc2449c8bc910d00be08bc8ab826704d61bac143889f063e02d41a6819b101a04f4402811906791f6e90087db033a393a8d6c89f02791d5e0848055256a1d5c7ce8eff1fa601b410080911e72058c72f819d023642140458ff908a6014428792ad1ff91d5e95a805502121d5c77a8f370392058c0b08e5b1d4e067408d9045011545462df852703e246b40aa5051859a18548618230a08b11642298fdf1fc201442878529027e055489b87888eaf4ad4084809305964ae40368201208a3b540b181611c764544745811904ce072c3eb91d3227e05542948f1508a641fc92b83bb1dc2013c3ab5045a57208040368093256a015408480791e8639b412690850116058c22e84531cea4114828819d255d4aee287805125594ae60068ee8a56b0424038809701a64ad47ce8eff1fa6400403682d301224aec0b18f391cbe072408292b8a577129c95d81e720054af62988158a577128425480f105e2401a95ac10900e2025c06992b51f2a3bd47f1806d059a024408392b702c63cdc72d81c9257306742e3911d9106447295bc4a7256e079c7f252b7894212a407882f11fd14ad602a810901260b2c95a8ee91e3201b410081070116058476a8e8b0396454413392b922b2093495b52b9820e05e295bd1c51e3a129422a8f14a56b0b2c0498055021201c404b80d3001a3d0c03682010206058c6628e7383921f648ac912d0f7239cc8e251d79e86475c00652b3882e080a942c50f027d080e0818202a3af080402a8417237b040c0bc4e6d9e86040c0e4800d040201b4165809301a639b406d80d9021204346d385c71cee462c44191d30f6609ac94281f6a35743441124e6d81a6)))) (q (q (ReplayFast.packedGroup 6 0x32f61d2810f05c60c2c1438091012e01548d0816302c2022c7af8e571d4607fc027811b00d632f4061810504ce3f143eb845308b21d3c7df83bd1f7532f6751806b1cae067408d82e30392043c038809122a23f1c0f392510b8a3f2c16b8e7304cd32ce1a382d5039201540b18e570236067465f81fb03fe3d7c159822482e71a74162400d82e600347f54cb18242056a3c5c1e300e61e2a4efc60f0831205601c90b48f2b07c405487918ee61ed2006c173001a3f5a3b4c041033e46523adc23100361032331c4c724f9184616686150d491716178909a8673131c20e41a18bce1a3a069c78d0ee900360b98f07001a080416680d30516099c8e987790fb21ee407c809300da05cc7a181c9033e18440f8918b04c202b402685bb094213448098d872042044422c84e681a705cc78381731c223d0c006817301a6068419c8d868b4311142e3808322ea07c219cc24b0392040c166833901b6036408691e120410ce619c805d04964aca291c3c5082f131c85a433999be33843b48e62834301540848f43039200340b983390342105c126808b02ba3ac4812845d08aa40848599018882f3d0c006805502124aca0d0c055021200340b991d703420934028808b204a116c809433982e6148c25b805502123d0c0068173082e0ce2291c05502123d0c0e48103001a080404982cd00da05cc8eb81a1048a093408d808b1eee409422e908f08aa408480991d5203112de0ae8eb0867301b4081809303920b34100826722b2471425087d7227e04740aa874f08060eec80c90b5237a115412690248343398c0b9c0d306ee05cc0d08f9d1dfe3f4c66a8cd71c1a0b4c04882011e7207240cf80f705323dc419c8d7d0082098414984b71cbe057c755811d0eb6093c80286011ff210fc03e8765093a45b40be44b785a608040cf82610526010407b8299039202440368cd719aa0ddc08d8cbf0692228c8b68749110605f41dd84a1093a01f421083f919d5127607b87670ed61dcc3dc80a903de15ec83e433982c638347ce82d31dfe3ce40cf80f70532397c0248f9d05a60724100811b197e0d24048806d06ee228c89b916d0e92220c0be833902aa058475543398776100c2d08ffd200641fc80087310952401a14cc28f2345098602080f50f2106860b980d3001a0b34130810303423bd46f382010516099c3eb9173053234c415cc24b008201ea14cc2cd1dea379c10088150206069402482b8834312dc0d08e0b0082067c6678cd1049607240818377232a01ec3b287670ed645b43b9910d0f72029c05481f10532160438988110672396c0af8ea7023a229c5e8817a8673046c0de813d051b0c6c1a541a1859a08040d080410c21068612581c90122040c1668cb119661da46e4815f1bae04749008e010b8a011c70d8601059a040c04881c90496375c08e85c5008e229c1998339196632c410092a11c4a0a342918449099a171c04186630ede0684442885d1096127426f45c5840201b403d8765226e449c44187491152455c25083bb081232f225bc4b71ae2479425b8e0b1ae2171402481631cb5171608e84b71c16067c6b881c9020601b41bb85c5048a09347b48fe70f8a3f8c0b18e5b0b8e07c43db87b50f1a44fc892813d116e05ec18c8757a28a43ac1a546ff892a02a22e2c11d096e382c0cf8d710392024408182cd00da058c72d81bb119245447f281e70b8a3da40bc925713be036c08892871fc602a42e384cf223905e608e81c9012202248228fe30b8e05e488e45c584320a5415e89da896f08040e4809102060b3403685c5048a09343ab803f096e33bc37f828b033e012413387d922b2474c3dc91c50ef207c405684d102c639c473a86a38222425225bc06d059a0804122824d0eae00140e4809102061e54676828b033e099c3eb87d90fba45648e9913f225a1ee440e91c50ef244a40aa817d03e202b4115913909f215ec2aa84d110de1a8c29484b699db389470081630f8a38840e48dc900a2386c847845b01ba42cc8b88e1c8eaf040c3088d011c4a380437f87c51c420724048811d0eae495c06e85c719da058c93881f099db1edc3d9913f0e9e220c0aa83bb080642d470e475788b6115470d91d51c39171610085c519da1d5c677cd011a3e01240af8d088eaf058c3ab80490dfd33b62e28201059a184468086ff82c2375a2e2c20102060b3403685c50f2a1bfc0b182012522372402890851c351e5608e809102063404145819f1d8a099a37fc1630402072408182cd24e21bfc3ab804900a238847008e1b0b8e42cc0f88e1d089e4ac492b475782064a446e446ff8512468c0278dc88b8b0474100809102060b3403686111a02058c93885c51b92044437f8e0124ae42142298e1b1c3a143c95646118206067c15c45c5a36a0ce4199811d040207240488103059a01b49388cbf0e1e0ae46588e211b921bfc2e38f8a85730a2c3c842619daa3d0c79b400d9dd200347ca417381a60ddc04b875702e63e7477f8fd31afa01b410082d301223ce40e480fd04c240040868795048e093c7b890050c220ae4755807303c6057c72f811b033a32fc1a488a311061d2425083bb01e20bc480384b31ffa114485a42b9823a03f40e480910572171403e8765226e220c3a4815509420eec2018ceba16a3ff22e2c5c51ee12a5625d90b491471e243d9813d03de) (q (ReplayFast.packedGroup 6 0xf0c68f8d8702be10146848345023632fa1e1c1c905c60b4c100811d197e0d141ca83a51b0d0b0616083c289ef057c2028d09068a09ac3ec912d037a350a1e1ccbd1b0d0bf61e1830a85830b8c17e809f0582078c0b084f702ba06ec2ce81c91e751676169829900e20804049806d1eee3cec2ce87b303de0e5c18582871c4a099c477915901e212848e2459da2f2167227bc16107f10b06169820100da0f6c16083f909ee079c758811d1e76454481144f780da080416983db05820fe414c807109ee3ac4010803305c60b4c100811d197e0d147bb8f3b044a0a1c13387d90f721f5227bc3db05c60b4c100809300da03c425091c522b209ac1a284f68ea7179c30243f9833e3cea160c09f05c6024c1d28163061649c414382670fb245648e987b9238a1de416080a7015a07c4024804d09a239a48428e7085fb0b4c10083f905fa37ec0e4815d24e2372408d8cbf068a3844202c1e305c60e941ca42fd83c601c417182d30402024c036809702c203c42508f3b03920bf48c587830336474c3dc81ef23be099a1fcc2d3040201b41ed83f91bae384408e82e301260e94185828704ce058c9388cbf080a0d147558e2287f30f6c65e83f91d62025c03882e305a60804049806d023a32fc1a284f703ce408c202859da412099a27bc2d3012601b42ce8f3a87f332f41ed82e305a60804036819b07f20bf414381e704ce1f5c89f84f71d611676078911b072913de08e81550a4e408a202c7d9225a047489c817c87b707240e88e9287870a1c13342fd80e2024c04b918101e20a1c250917c823f097c1698201012601b4006811f021e042c0898d311b1a350c6808cb31b4e0d1c0cf82fd197e09ac73981f1000a45643b891c509a202a208fc25f001a047c7868d31194616746f38ed5039a32ec65c82d30402024c036833502fe38ec02481a5116e04643c98799215e1d4c3b9910d22b2442c3c19289015204fc11b82930b0a0f6c27b85df080a0f0c442459d99463b542ce8ee11b5b015415980b88b3b0cd4451819b0b3a3296169820100da22dc02781190f261e648869159221604f4133821d22c5228e169820123020a1c13387d7227e228c651d26b1d15228e0368335116e167671d817f82c63c1a08fc25f05a60804049806d001a16746598d631146328c6528d8d1a860d1c3cf916b1ce60bf41358005023e0a4c3b881f10fb245640548581225a471445c914702fd228e169829905e636b47bd87d324f6228a72bc57710a1228e16982991966080475b811d197e0d2489d8eb7023a3cfc6598e670092228c89b81550a5240cc229844f206e40bc2e384950f2936b610091e723b2395a6b1c09f05a608040cf92711a863cfc1a3826b0fae44fc3d1815d1d253316172830a8d970b94187459d84be0b4c100809300da00343658cb3198a36346808d43068e476404b82fd04d6347c0f887d922b201cc2dd912d238a05fc250854d0b3a36a40f290bd01e2367417284b31b59331612f82011ac6097c751927b1d463adc1698201023a3cfc02a8cb3011633143eb87d9227e1ee40aa81f10a52171c93a4ea384021e7c8ec811b1caf487c71581631d61358e70b879f23b2046c6eb815d1b91333680682010f3e046c7314ccb83a6074475b46cb84be0b4c10086cb1b1a350c1a3819d04d634243eb913f0f46347c0af8d868d970b4c1008ccb0d96385a665c19b246532ce0e981c91e7d1b2e938834702ba09ac8af8dd687f3066c8c080b51a8601740ce8d0884bf00346658ee9199a3e546598d6307f2381402080f51d460b8c93c8f3103923ce436582d71f960c4c06e81131f8a395c03e88bd0eca1d9c3b5829304be45b43b987b902f605fc05481f1023e15ec2e090789caf1084223843b085e3f247dd8fbf078a18bc20c46cb801a3ba47ca8cb31ac60fe47028f31039249e407a804100d2024414c8f5f1cae044c7e286cb00fa1d943b3876b11061dcc3dc80a909a207c2365c44708761b2a72bc00d1cae3a8a79cc3a51f513b1608984e89d870b5c41d4ea39966358c1fc8e0501ea01047ca8ee9001a3ed416a834703a63a8c73982fd0ee21d94053807d050e10842228fc502263cc466b81f1072e16ec8e8830a9d473ba41fc92791c0939d62a6818087f3003408583f91caf0b8c8e58fa887f30fe47ca8ee91f6a39d47748f951e623ed416a83f91966358c07e834719ae0e5c0e482fd03e239cc3b2800d0216024403e8e5723b63d7a72bc4210b7601a40ff826b22b2471425084d309da3f121fcc00d02163ea465e800d0216066c7748f31033a395c02e80b5050e32cc6b180fd039246747af8fa9008a3e540ff806901223ed416a834704ca1f5c8ac9173238a01f41fc811d02be3a8a1fcc42109423e548a483bb07f242d47df4eab83ce0e52148c57700d2220c907859d052241e273bce730eca01ec73ac005000e1e7a739c34705aa45b48bc8e6d002e09aa736c34703a605ea659cee9001a32cc7d48e05021e3e547368fb5197b0e9465e4e6d9cda058c72b4e6d8346046c16a834703a6479c0bd81fb03fe1e947af91d300b2488c1344cbd85c60c4a659c00d1dd23e547988fa9196632f47da4e5f871203c2712c2b5034136ae17181e724a133be171810f232d33b60f385c499d707fc13391eb043d1f563ea81ee99c3171c26b4cd78392485a66ac3bd0815) (ReplayFast.packedGroup 6 0x1a6414ed1450f920a721edc7930f46479214cc0490ee64434053821d0279098608f8fdb001a35c412f8fd7021e3bd40b18e5b02ee382c0d182610626058c08782e5037627a4346869d0629098677a81631cb605dc70581a3072e3cdc8db91e482ef058c72d811b03a6043c02a816101163a9c79b87a3033a44dc82287b3080e3f8a08fc25f001a0804169811f05320b8c0bb82611bce010478383a5052232e403e876522f232ca148c113062509860bb82e304c2091c7708f07074a4682130c1771e0e042c17183a523423b8417182d323ba483a0bbc26103923cec13081c903a205dc123829105c60b4c10083a51bf60fe4663429185223cea0bbc26103aa07241698201012601b41ed8dfb1e9a010403d8765224e45e48ab826b0c1e05dc3a4873107763d4430d86631e8d0f6e130810b012e07540e480cf038e0b8c16983db1e9a01cc40985c51b56131c7a88f4b1e8e186c217874b22ad0a461d282e323423c92130c2d3040201b414883fd048e093c3b48e111eee409413081131e7640840cf88b70c02404a65dc44d083109861718f3b033e482413047698ed20e9417180932316474c659ccbb04cd1da665e8113074a0b8c3b48cb3033e331e1308cbb850e0c32269c4d3099e1e52659c11325451da671084a9094e389c3988e2287fb0a441fe44fb894e220a1fec20105a60ff413384fb04d60ddc38792ab0ed61ee43b3877305e6384479d80410ed20a4c0cf81f10152160466f907c89f7080416983fd04ce0a1c135834505c60e9418584e781b20e52148c2e309ce1dac3dc8291048e49741cb83a51eee3cec8df919c85230b4c2738765040245e4133828704d61c3c3b587b909f63cec6598e6319be0a42659c2e30216017405a819b2255204e03981e301e113ee273876505a608048bc8267050e042c17183a50615139e08582e323ea49741d291971eed0a6614c8f0d1966047c14c800d04be139c6f380411e1a0b4c1008f071daa13ec06d8113197201f43b2876b22f2204c3dc8267050e0c341cb81ef0706069419a8e3b02be3a2a65cc4451e3113ee76a84fb049e3c741238ee11bce01041698201197201f43b287670ed645e441787b904ce0a1c268819b034a029471d8063113a00dc300814f1e22142c1f24cb989f6093c78e82471dc2180421f8f1089f7379c02082d304020ff490d807b04d63a2c3b2912722c60de47838ed5232a069427d44e79e1a139c659c1cd1da9139e0858f0d1daa139c12383d91dc1139e78382d324363a2c10084e719661d943b5912722f21ee48b191ff04d532ce03d804309f7057c71d44e782160b4c0cd919d1dc2483c14380ba87870eac3904299823e097c00683c30216044c65984e71c2e3cfc81b819f116e40bc16982991ef613ec127926c916f010421d84950bbf01f42d0d1b9015113ee0cf85a089cf32cc1698201012601b41a3826b0fae1f648ac9173227e44b43dc91c50f460fe47368005023601f427384fb02be3cec930902089f73a4c9308ec089cf392c9308e7087f349c41fc8dd7033e3a4a1e1ccb30785100e42e84dc8787047c12f83c3049e091c1698201012601b4006840309ce3dec81c8e1700823cfc0cf8261050e180481784d10f6e1ecc8b9888300fa1284210843b09d240da273c00d04be047c1e1824708060b4c100809300da0d1c13587d70fb245648e99173227e44b43dc91c50ef21e8c25084fb0bbe0fe4736800500fa10840af8e111e7602a40f884d50b76139c81043f982be0fe470845df8942375c7498041033e07c403e85bb09a610842738ec089f749c47368005023601f46e48e4b084202a40f884d50b76139c738440388063dec1ecc2b307b1100e1698201012601b41a3826b0fae1f648ac9173227e44b43dc91c50f4613ec2ef8e6d000a046c03e8403116e0e5c8ed842109423c940f885bb09a613b47c448b7868e335c3eac15f1e75100e7258e4f03de0acc20145df833646747bb8f25033a057c72744fb9d364674159819b1d2613460f78403872e0c521e1ccb304be047c1698201012601b41e183fd04d60d1c70b804100f61d943b3876b11061dcc3dc84a11e7e067c05481f10b761344275903687fb0b4c049806d0fae45648b99177238a01ec04191570942011c020842107fe183c70d929d1c390f0e006825f023e0f0c1fe900d07fa3cfc6748ce70522057c733429185a60804049806d0236010c0ce807b197e1d943b3876b069245b48938749221a1ee40be916322ae177c0f884fb0dd60a4466343fd85a60804049806d068e39dc135819b0fae45648ce917322ee47148fa807b0106455c250804708420ffc3078f7f253a3e0a1e1c2d304020f0c75b83471cee09ac0cd87d722e647d403d8e9b00821f521e1cccb05a608041799115066a339c6748f3f0786385c020819f00f609841fe829309390f0e1698ccb222a0cd408e84031ef60f0c8ed440385a6445419a8201012601b402291f50eca44dc89388830e9205548ab84a10776100c307927d20650f0e1cb82d304020f0c75b83471cee09ac0cd87d722e63a4c8fa87691d361f568ce8dd687870e5c1699115066a3cfc9328e670ed2385c16082870566483c7bd42c180ba02e208fc25f001a047c16083c31a61167635887328787043c1718313074a3c1a160c2d304020b0406c810f021634046a1819f0392))) (q (ReplayFast.packedGroup 6 0x32fe03080b6997b0d1c1c24cb98ee620e2659c3c1086a32962068ca3a48a01fa451c06b0a6222fc858815890130694053437f859e0e641bf4441808e03fc12b844100fd1f8e2f686888faf03e4248804d22b91f562c981c48f7f011c214840d0f3f491403e4791886610fc7fb47699c4e186c70e4639804602da2ebc2e5097e1ae22e8c0990b6216b4078802b032513de2b2906489a7184c35244d18bae1c5c2e844cf814e1e440f844b7821e127602d908c87fb075c19a815283431a6c0d043fb8ee6456494443f9861e03bc27443db82260c3a1ecc5f30fc50ea62a685b887470e8c25384b120990e8e82b84a5209d0cce01c8125024e49f4193c6390c7e1b6212fc5950e41047e1e883cf0db102d604982d5068e45ea006c0b5001a047c6b880fd1e6d06e68888230823f003405a80c101e63cdc07b81051c163f8c08f81631fad047e79b8ef51cb6046c0ce8fd700aa058404590451d4d003605a811f01fa3b5405a811f01ea03f46fd80b5023e040407e800d064e06e405a811f01fa097c10080c31e7e0d1c13587d7227e1e8c3ea8e92837302d408f800d0372040407e83279e963cec17ec2e3074a0a4214cd25507e907ce307841a837302d408f810101fa097c10080bf0182030c036800d1e7e392c7a583470236010c1358cbf0fae066c8b991770e9e46741dd8f25048e02048ab842107f6183c0bb8f4682ff03bc27541778976106208fc0b504be003408f8d31037205fc0bb8f0d19de3b8402a80f31daa041478c81f30492425478e41f382ee3c346778ee11c76013c7838cef1dc20b8c06180f3074a0c2c1438cea82ef05fc0bb81b99bce03dc76a41779c7603cc76a88a3033636b47708ca3066a329208fc0b504be003408f817703720bf40b181f2837305dc0dc8d8705c60e946a181050522369a0dcc15d01e6030c0b180c11e760414810816300ba06e40bc833300e2025c6d582e304023ac4811811d064e0a62199c3a307521c820bcc2b7017105de0bc817685fb340407b8d4282ef05dc0f9ce1101ee3cea0bcc1f31a1205e46c380c30182046c1008cbf068a0b8c1d284f71a3e0e540f38da905fa0c9e89f929685fb030c07982998fae0bf20f9c09705c6080406080c301e601c40bb8f3b064e36ac14c90231cc60a1c189819d04ce0e5c3ec87b90b7e07ca193cf3b020a408214cc055017105de17180f32395047e14c811f04be02d4061832702ee361a193c163201a476425b429984be02d408f83271b0e030c6b1819b02ba0a62193c0c302c605de0af8326823f097c10080b50186047c0bb83d9066633321ecc3d902361e7c70b80f71e7d0f6672580f71b910cce10080bf01e601b40b0805501160ccc7338f3f0236041481b908508a640bc95d9032866708048ec92630f3d05de6c691bb1a11047e100811f068e09ac3eb913f0f4605dc0bc816123e50a661008299064f08046c68d1f068e1e8c404826a853338448c0828704ce1f5c806915b1d6105e6684819d1a8505de749819d1c55047e733819d1e7d02d612f800d023e05dc0bc80b51fad04f627a8554816b0b8c77a83a5016a091c1278f691fce46841488e0b1fc60f6445b86011fbd02d61bb8ef5199e3344179813d1cb6057c75381d1023a02d4705804100f61d943b3916d0ee60f6405380a902fa1a6424e8f36816b396c0af8ea7023a07441d282e30216468402e8f6903fa01148fa87650ece1dac89b916d0f7e1ee40aa80b502f605f41a2839503ce3f9479b859b03e102d60cd80b5050e087a09ecef5008601ec3b2916d027a382c0d183f91d4e494c19983da827b010c03d8767221a1d948b68ef502360e9417191a11ed20a6409e832707b63a9c1fcc4051e6e0d140de43db808601ec3b587b90eca45b489b811b06ee07440aa817b02fa0d2c40788711e6e2f3c0f84299833a3cda0bcc11f1fae047c77a8fdb03a6097c16c8177012201b40068179048e3da41308e0b05320f641ed87a302be3a9a1edc0410f2642bc3b9876b0f0602a403e84a10842133c7628fe287b3067c79b42999ed209847058ef503a60b64048806d1cb6068c14c81131e6e3f8c1ed83d9080d0f6e02088bd014e134c8aa42999dea3da41308e0b1cb6068c0488f3705320a1c26883d98346046c02080910f6e1ed43d991730f1a1dcc892888300fa04f409f80a902f605f426991450af21a641ee8499053b21343fe4299808222f405384210ee21ddc44187b90942134c0f891ef1fc5098608583d882f33bd47ed81d305b2486c75382611c16010403d87670ee60fe405380a90d3205e403d8767221a1d948b682d903a60bcc08d8299027a05ec1bc83db05390fe60d1817884c33f6c16c8ef503a6486c753826102f10f6e0fe91f5222208ba130c2d903a6486c75382610236010c03d876522da449c0bd829906f208bc0fd81fd24163da214cd2651e6d098679b819d02f3057c72d4177823e3bd412f800d1ae205dc7eb82e3021e0e940b0816302f20c2c7538e5b1c160a1c0e8811d0092068c79b80a70eea1dc43bb9287227e45b43dc81e702aa05f40f8859b1fc905e60b18e5b021e3cdc0ce81611d4e04740e8807100da025c02a808b02f2454416d8fe519da3fa20bbc00d023e35c412f8fdb04c23f5c77a81d305e6058c0bb8e5b1c16046c02481a307b61dcc88691250532029c054813d02f6) (q (ReplayFast.packedGroup 6 0x220446c429f863e1b6c13186970aea1c3c1a5871304060ddc3f3829f2275003649180a111920ec4470858b0aea1c6c18f86e70db61c3c006809d0136234446e88e511de13d434785db20e9003618f870f012e0264006899513720dea006c6e70db6038404e8097013600cc04c868f0bb617b411e800d11d21a6405290751bbe154c4de48e9a09a263483a84f5131d238646488e91326029404e8097013602647048ddf04c606844d0488188ea3f5a1d8cd6b138d028649180970132028444088e106e20ec2470c9230142220489588e50aee1b6c38788d11172438c04e809b034223bc46c88e108ea2f3a468c09d01361a5c0d088ee910322042dd88d10a822372468c31f0db61c3c04b809906e207040dd8575026a24e419587ff1c661c4a440c5bb11a225641b885c9812e02641d8c5950381028649186db0e1e160c2a080a112b6252445c912b21c6254c0ba9105129d028688a88c90142248a1bec5b90e710a7e1d880a505e60a7a050c5830db61c3c04e8097011a026c04c8e33114a220429d80a1034226aa1bdc0a51bbd028618f858304c60d2c7768ea51c123f5c1be837b0142067c80184a3095a1722719c699209937867218e33033e370265bc58b1c61232688a834113b223244b88cb71245247e04e809b0d2a068448f4cb79eca0384019912f074a0eb41b7809d0136258465b81a10d3e27446f0872111e616542c989a71be315044e34de181c603540cd908f225626f40ba87210b2213ac4e3899908ea42ca65bc097013206ec4798df11bc20d1c65b4f6586de3c8604b809b0d3e0b0a6ffc3190655232646489709ad70dc48274d15814a11d47004905895e1e1247ec87d231523362368471224123261a089d9222a025c04d80991eca3c8446688c91be2423c895890511fa05d40528ddc919b00cc1438021044a233404d80991bfe3b6a466c0e1006644bc14380d50136087482b88cd1a2a3564128830f1f21345604b809b048e451c68a8cf9074a35ac69d8335033e2342466c1631be2233282bc28701c2035404b809b0132415c6ee4cb7812e026465b8de0934326e42c6858b1341451e12382451ad1450e3fc9144a27b44ac4de4dff9bfe23ca89dc8d902ea263a82bc295061e3baa790c26313a2390604e809b034138c604e80990b5a15ba6f8c09b1c6237c40cf81a31c8137c67188097013636f40ce8df09bff025c04d8dff033e3c824dcc9b911dd413604e809b0d2e41327b2c371012e026482781bb038204d40a48575127246243ff90570e1e1b6c89d4939927215044984f579eca3a5c19a8f56a2771a64389513988ea1552895c09d01321634714511b8ffe2182714c4ff0ae1374e0108033044932de65b83351c5239fc0d28dd2a22b037c018815a8c4f189c36c4cb7812e02647648e2f034a376a101c70f013602641a78cb70405444638f8717076938c604b809b0132377476581a51c6142ce04e80991daa171c78c50b18586426e07080d5062532ce2558cb2a09b06844ca49b982ea26e2722c70f112537d64e8869712450d2e387834a9bc3025c04c8de1209a39140d18df4a12b202c4014de19bc23b3a71ac7ff1c691d863b088b2a11f00c4010814e92b7027404d86970342256a846c31b214d41e6373831f06564166903833ca0af264c2a0898c934326842a089c092b325242a08958a09f025c04c8593038137a60d2819d1bd138d645986f89bc338d40d28de0a09b06740cf8dc2a08b0b84811503980c202e21a5c69704c622e48b4834aa06f084c10a86d8a0671b6410a8364a05f024c165918aa047081411e5019a4de0dcc05b500d89560f04209922f08f5401e08984ea8e9301b40fe874899770f1465d5005895e0f0430d8412a00704747bb5001812a12b44414ffd84ae3eba7fcc2d903b620ea7f5c0f9020633d27f4c5bd0b4d3f9e08582a701713f960ef835b03213f8e264841c9fc30b7c1874fdb897613a27e5c20704f93f26387834911413f1e70a80491cc93f16247848d1b891e7e3cf840a9f7f120c3484ca3894a10bc65184109f7719cc8fc4fb58082123c0544f9d8aa211da7cac2e307293e2e02892849f13026c17480f09eff10fc2878f7f00f93e0e08c811d1b693dfe8c2813e9ef704bc4034f7780d644f27afc06700793d4639f87329e9b0b2c0ff828904cd3d1e259861308193d0e07780dd047a00940454f3f83ba3cee094815a9d2713047494f3983be0d6c1748394862b0d6c86642b7856e042c05c430d862a036c1864f31a1be208a792cf2507713a2e2c88e8a9e4b36ac2ec4f1d8b26174a788c5910a313c1e09181909d83146475bc6d30c093ac627f85189d4f04342754ea38e8a3a6e1a087049d270f3420c4e8b8bb2174c1dc8dab076539de0308e73878e0fd2736c85f1149399e2c684ff0a35398e27f851e9c9f0fb42904e4b910a224433b4e3b8da6181c302806707920fd2715c80d21be4622713c275218138962f386889c43163c0c5856c9c370fb486b4dad8bd600f26d4c5eb0bd200f266bc58319ad369e27f856a9b1b0dac3904ccf8af2333a6c3c1490a35358e09d81aa9a3f45a43d44d0984ea1a2a677c27506bd33a6425886e99cf0c6c1a74cdf840e09fa66bc091011e33460f681a8999f13d42ad4ccd80da20fc8a9910b1076004c1184ccb812a12bc4414cc780460892427c887109d) (ReplayFast.packedGroup 6 0x81411f52658bce1a6c303526381fe1d2a930d11300f9494e1de840ea49b32c40b740bb821a02ea919c289233d329626282eb0d0a1ae23a5cca50e9525861008960a45f1cfc39b502b80c6053a524c57914913f66812902b0ce63f62524c5870b0a292245dc5910a3503a607488baa453043c18950cf86ca0a94867489b81d2226c6d840e9886603a28f9c04123e5159609885648b8b01c408485c4a44711142e384dc846710c430b82330f961f3c857884102ae033c208521f80aa11743ee521783fa0b64117520f821248ca905c4ff0ad948060f08f06a3ff0efc2468476a3f318bc75244ef841a13ba8f9c0f524e546ee0ef8f3a9307260c12591baa3df18c41204bf580a610e41f04be797ce2f8429b8bf497cf14cc29d8be6a3d709d415f51e786e21d041d951e5859e041c8e14f918c363e428dec1a5237947862118dae8f2b01243ca50b383fa42ca8efc7c7046147762b38192a3b747bc0fb50a386a6428a8ecd1b123a640ba8ebc5090db147560ec91d18a6205528dfd1a3210146f614a80a6a377091c7b751b5834a46d28dcc09304021d328dac0f70151468e73383f4a34304fc8cbc78d0f411e560d28794a32b124405440d3809203dc06951858da6147a69fcd3f1a8a108c6a048a7884634823acc335114d0f0e14a80aa875b0eb41e144db8eb2136a8abc26317a143ce3ff832ea07f1be4879832a9b4703fc12582cd11063ddc3b2800500f526a6218843d1b25039e21f8449207d007e0738433003d24061009108803f254c48080e70e7e108403b9185087e111400f903a92170b4c8ab40e79202254c210807700e2461445d91951352367c6d184371b2618046a8801f0e8e039c4858d7aa32b01c4210842b084a365439f801f803e17628c2c42101ad460614a9160a2fb368c2128d98a2f710946bd516ba2ee08c21d5c3ab0521242e122890aa1670914859515f8dde1c028aec1cb03ed456e71a8dfea2ab0a2c14a8d48a2430a3c6b4401f805e007c28b83f493873d042178f44920324044e150558d820caa4d4c07700ea26a47e040e9888a112482a40d781d2035c274511580e6059a808c83d22a642bc41d801102a924062dd89009b0317943034d679b02359a4d9c66d0bca182a327c2d92435192e32786cd0c95240648089b2a00710cc80e4f2f80e601c40b64ed388524052069c1a501a537e67978ed3034637e2797c1a5033a37924d9c5450a7226ca683c3c108ed33d60e8900299e733cc6838cf1033e3412679ccf319ea068c6914cf3834a067467940d38152034c09f4e95930a3612652c01b000e3292747c36d22a932e6023807d137f0f844178766930b10bc21d9010930332e405449438d3e1c82480c90b1202133403b80711302250c2338669137d250e4c0890100ee01c4747889b128608ac4c286f122293a3e33289be939314a474a47bf877a1efa4c0c901099a01dc03889810cd6119a4c1cf5d04a23e6a4c0c901135201dc03a89830b8e3cbc03a8073130214a474749a980ee01d4038842b088a3582480c6ef0e7a1c0448589010dde1cf4380807700ea01c44d4866b1aca3f04219898692ab4a6c1944901939219944aa853912012726332866b224126fe4ae822b139126a607480d7135125564aa822b137d26a633584ec92970d0491d49019352252c11589009b0309146c051558b1e062c0df40e781ce035c1895151854a0c2a8a4c3690769451e23a849aa27b163c390513b8496091c7b55121928608ac4c2511580ee01d4878c5e50c9942e63b5883d085e48a21bfc1cd06fd42ce16691088e971d2c11850a983a2074c878508f8da61b5c10b507586d60d8282bc58f038941361de842508153f5e0fe8f9185b608c27b2c5950a313cd6013802f006a00ec82f851c9ddb42a420c4ea589921062739c6ad0bda191a721c3c7090538c616880f9107515962b288069c1343dc89749c18aa206024dcc1db05ba0e124d5c1d1023a05624d0c3d50db126562b3908892c30b4c11b48fd825a056a3eec10901150bee037861b012a19cc10082fb046223f43e742fb85f6099c3ee88fd903a1a9217dc2fb11fa1a924adc123100d2566262868107aa1212448c6e50dce2e22437c89110dd223e44787f492a701cc0388166929f01d411e803301e106a643481a892930da439049398de61cca477c747217123a62c985d491cb1c7438a83b485831c7438d81c1058206fa14fc5e5053d2386303860500ce39ca46ec5e704de1a2a46cc699014a2214468c84b093d22061f483f100791f9e03080bc8e8b1b7c8a147059aba3e942148fa68e070384019912f1192038c04e809b03421ae44b0890f139a274411585539f263ea43398fb087631bc43a2870286f70fb423241b9837201fa1a5cfd91c2a0a2c7f8400d801a25c214fc6670c09080e37585dd20e90036006820313b10a4e04e80990b1e15ba101c6ef0e8a232438240a1864a1b62006c961222a232449180a107620034479913d0db6038404b809b006602642be8175063e1c3c7768ddf1d0a0a4c3898811069a0cd48978ee4801b248c05088c9076223cc00689a704c61a5c18f80970136161c1018e09033e3cd2006c0a1013a026c00681a11381003649180a10762003447989991192025c04c80a51bbe05d471889bc801b232449180a10762027404d88e10b160034131829f11ca))))) (q (q (q (ReplayFast.packedGroup 6 0x316e30280670449302e9638c5b18154b1e62d8b5b258e316c95893638cd6457a1bec0ef05d61d041be53618de61cd29afc4c322cd4d768868838a1db438c2ab4c5ba58e457c8768c5b258e19ac9ab935b8a7e4d662998c10a6af315c29c8c08a6ab0ddc96e535380c2070a9a8c8810c094b8e18b92e2a55300dc01d850898b72b2436f90ed192e1c2c95487130ffe2c4c5c9831918b54cc62a0853b16914cbe1c5932ea58f43b49639331269f31b42998c82a6634b1c64c531d89861212963d0ed20c14aa66328c7b8b0a3122633c5811861316e194821d15b5316618c90a698a7081c9984c3b8bca1822609c537186d2d7661d8b5c981743b45a64c07804a00ec1fa4c058e1a1c2c6434b5d96ba16042bb8c2a96bb30b42bd8c5a95934c74623869916212ace56486550cae2aca564cc070cb62b225a7c70d0e1631725a5c3190dce0cea59ecb4b167a2d7429f8b4e96972d2c954854516692d2e59c8543169500a604c80292681226e6028c131136302a60fd33f06bd301660292c7183d30166298c670a7a301260fcc1f0a6a31ea605cc590a72302a9a6c4c326454d2e29d8b36a693459c9a3c4c3098a4aba5aac70d0e162d5258ec6e70dca2c729a1d343152d4d1654b865b16754d0e32b8b5ea6830d841b1809b267d4cee04c809b06c543b61b6859502924c4c8768f3f2675261e00f8986a67f0c84191803ca67b026404b81c2a6774ce481c81c4a67307140848166a66f17ac10b532f86c60d8404d86d1265d4cd62ca8520a14f1b7c853533387160eca876c36d21d93246386870b19214cc616f827ea65f1d041c590e106c64cb61758734a6571c5439a532986be436436c5327827e443c0f853258e820e2c39b5323878e1212990c3210bd61b6258bcb170d2a1a5c57d53138b2a4c4a98fc21d06514c7634b8b12a63719343249319899242d298bd2e30c154c568528224a5ef08749744b17989e1a6458b52ed8b06160452752af8e7a4bb2829c369255e1d0497b5047878e12226d7d04720a610a46d7531382921482988c1351ccd4c3e362832aa61b14ec2a28c0e8aab13e42aa4c8b991615ec2bb8c4a9917322c2c08c42a61717bc36c530986ca0d84174827ea33707b48cd4bd98daa0d7a5a1c1351bfd28be29e8b50945728ac5ec8589145d28ae2c085831455279e2c489e694174c245a1858914154c262c0858314094c1e2c684ff00ce018c28f52c1a58209fa982c4f915f91d7e3af86f8a60713e462c530189ea31ce2798c72a5ff21f441f52c18bd64b02360c7ff0d814bf636e9076a5f705c412e83648d831b041944c3b8af216142bf8c3aa5f314c46e652f7871649e297ac88d107d4bce012914a831b06341c9856d0d9e1cda978c3190dd620aa977c5690db14bb63778732a5d7017c05e52e986320ca2941c58f06da4a0a4d0c3d3134143ce8798712a5cf017c05b4a558a762952614c53b18514b9617982be97cf2f9c5f4488f8d92144233bc88f0ced4b8e10c83288d871ff43ff885f0e261b0c28852e1879a13042425279a4f21cda531c53714c54b7e860835f03be064a96ec73d25594b6e01b8039050a03bc24552cf81d603b496752d98222022a96bc37706754a1618c832ca11b1d0c39050558e16177437188a120a9392e37985e50ca121be38786df21191af626282eb259d1aee72586bb0d7a19dc437855a9c9722e472590e325094b5683b8ccea5a71bcc32852d187aa0f1c30252cf850a00ec24552cd89f2315a965c5410a6e31da964c5370a863042963c54318394b1629b8b52a58707740948192a55f0e2c9575055915a1be2601c89310a222b486f90550df106b60f681ac913714ec2a28c0281d303a444d519b873e466c37c52af8e824aba875cce721d64512960c2070c154afe32886490cd242d295dc6690c914ae6111860aa56f29f409d8c6ca56b1b6c36e8b4ea567437c6ff4e4b8e16392a958c53f0a662cda957c7390e6e1bcc65252ad8dde1cda955c123029d304e29f85410a66304a954c53f0a822cf217dc2cb05f523662c488d8899f03dc26740b583a602d23f5c1010fd5488e0809222a37b040c8de479581ee1e5285cc101217138c60478e30a547041c1824ff980da3fe2950c0fd03e13fa62538fe89947040465148a383b2228a65ec2d51979134e25984d28ba307842e8433389920cca828c24d20a11d76080875c8b8b025c2e251eb8d3a47aa1e1c04b078546e603691b881cf10cc07349c183aa270237fc0fb0dfd20260248808916f03ec45b426585aa0992855c1052155231e08188c6a53b12bc46248c38956230a460c1db118122fe03788be917b010445e52758b1a49d28ffc4a323fd4a6e0f091dca36b01248da48dd8d3a23727f5c0ff1fd54066086901882f304340bc5297821e22d2865c3692195389634d8e248acb07842b250a385d2428a8afc73d22bd247e34c891e8fbb01543ee44f783c213da86cc68321b1439e39e90e6a0e30b9c83852918b122642150c69b05414a268b3848509fe0f1c28f52858d8e156a941c18b250315b436b8364a4ff02440498ce68543273c150893ca4f7132c17580f0910b22146a9824b1ee1221612282471af90a8636f869f0e161a4c4908885011e024c1db82a1043a243293cc6d106bd49d60c5920aa4e7438c2ad52718cca1c02936c38b0e6949ae1708240a4cf) (ReplayFast.packedGroup 6 0x2b7ca25c6951581512613c826d18151e060348780a88f431c27654458c6e32eaa21c0430236067407e817d27ae01f25fac48d17e951060ec8527276950fe258904ca87b1294294904ca877026c17380f0a87312ac1e0840aa86f112c2915435823607240be45df887e12442ef5433850209f410a8688a86316fc0e792a0a85f04a494d4f7f80863dfaa16c1d102a94af60ec92bca8570ef421294298a1e0f7aa13c5e70d15482e2c6920aa84b08ac312542381fe01faa10c3ed0d3e0a7aa0fc5ed1a11507636b8360a83712cc0fe914ea8331a14242541782ea4412a0ac13b1bfd504e829856aa8232d0c28e540f863e0ceaa06c60f0f7d502e07e81ef22ea01f2a04c59521b5501e18f8379067533be1b58ceea30b1a7c8c2860aa80b342413a8bd89a131a74684540387da3ac2a00c3ed053d46f602491bca5470b449514cbd83a632f2999c74126650e8e2cc83a28053008401448e98e8e23a235ec6850d7917160f385c4a3d70dac8f543c381f20f0a9ffc7431e39202607b8808a55b1cf495641898b1e06229e6c69f27993ac62c68eb084071c2c10148cd812a23322a7c70d0a9d463636d918c846714a41194905812a24123aac06b0ea942a60e490a89d171d1c745501180d64042938c6f124e1453e30d914f1f214ff60e593b4a7f710ec023807ca1731f2c3b5807b000e08c23cfd0b9085e42bc4548019000a1e7a9fcc059103d4fde184830701e14fd62bd88508bab1cfc2c585d4a55b1bbc39982f125594fce37986b70e694fc609d9188a1271cfc84953ef80ca0fd29f6c73505d64cb41b1812f03254fae1c7838d01e14fa639f838d0e6a0b9447245d58b5a1752999c36926654f9e64f869518a14f9615283a506c54f8e34590710ca14f869e0830ea7bf1b3c3688132a7bb042405c53db8bd20fac30253d98af216144c753d7a24a1d9a9eac6410db14f4e1b887d4a7a313d428853cf89fe140c40353cd8bd608843034187807a061c9a053cb8292174c0dd85650a354f260458166a78f45142bd87f8a78b05247334bbd85120e6a5d4c3eb0a02147a5d3cba7177a15ec5d44ba78aee16045d353c38d321a5c5ed4f718132026c1b24f699c023dc41458f68a77302749dc4ad383ce0d820c4c18915a54f0616f82e50d154e6e2f3860727364efe03386048dff013437f53bd840e0a0a62dc6d50412316a9ddc1df100d331e01b8cc6a7730f1c01e53b782aa004444153b5823205521d1c4ad07454ece1748284a76319cc13353af87a6120a9d6c1e311f94eae369860aa56b1b7c95a53a985da08f2981c53119e93fee6bf8ffb08523ffa639d31d0ae131869818c7318c106160c2856ca74f135424f53a58d9e4c6a89dc699054535d66ba8d4d22763d6a9d1c21d04b14e8610e9144a73f04b436c539b8bce1a3c8e38606a0ab01849374ff586363ede36d90549aeb4e6c6ba4d919fea36441258fb691ef007c47b539d85de08f26d1c06d1b454e6e12882451ab94e666c58ff104963eba9cbc59520be00f40a2851a9aeb3e6489d8d74a7270c9492a538b8b2642329c4c125024e1b629c3c1310db10f761ee8f99049e35d2940cabb1842195c61350bb8b1e15aa72fc3c71c0f13142414c8b840202d2569c5070ad90f7612682571ab900be1b985e70d3a09d4345802f0316163c940873106c500be9c985e70d3a09d4345868f098a120c1e983c70c0a194c305802f00764e1c8448e5f013a11ac1b986b30d5642ec9c4912f01620c5c16182f32452401c5698595271619ac18b83c703360f7410c8287272e4ac49cc8c8b0a7e2aec610822b1aca22f47034c8b959a322c6345399970214fc5b952b1a5622d329cbd39727322de45608c8b18994e6626a8b731842322c55d5397968a135459d4c8ba0ba464419443dd97262b6c60e8c95189231941ee822b1f7a10ac7dc4ad38ca6086439081c1038a1cf40b881351916324c5b1832d0ff61fd43e890e30ab613e45c58ad320ba31fa9cac1af02dd4e4e34e939186e64e3a9c3c69d06e64e1c9c7c5930f394e368bc87b2a70f1a742f382750d1e1a2c2628483078e397c37a8605005e42241b9938701b602c4161900724521aac9c5c4610cd94e261af872d0db14e1e2f3869d04ea1a2c34784c5013a0dcc85dc6b301e20e4c9c44e5f8d3a42ec13a85e70d3a1a3c34584c5013a120c017827506e61a749c3938a870f0e1c72f50bb8b1e42ea9c5c6b3071603c49c4c18306c54e1e1b980b106120b0a9c2c2e50e694e0e5a9853d16754e0663585371901346e75e8d1b085e3aea8f9c29523e54dfe3678518a6fb15e45c6537b8af2161461f537998be15ec61850eda1da22e287ac6f10e8643d274dc7431d35310e62185790af630ca621cc610b0a310a9bbc36d0726060c1b0530589ea4c12981c4f526054cb61c8932d06bd4dd62ca851aa6cf0c649b352758b2a13fc93a4d878b2a361a9b3d3750a3549d693a818b26cd4dd609a90a695fb14ec2a08afca6e7469c26b52fb820e13628ecc2cb23b141ae97d906aa237446c2884ce9a1da1fd224ccce90931255618c8954a6e31cf4956936b0b71225e18c86ed112d40ce8199308961b1c343858b0c991f1c343858c8ea6df0bac873536d845618829b5c73d21ce132c9565369898616e29b3c5b50ae205249444e298b2a062c71453658ca6457a963c2ef1c11)) (q (ReplayFast.packedGroup 6 0x3a5c14582cb015a27dc4ed83fb1d4211d44424e979db63a5c7ab91289d1b035c2c888ef0e8e522c75683ed1dba17642e984bd12921454032801f02863a3481b923f0e5650ca750c0f7011e3b647ae81c900de0ffc4414e8d813600f413e828307960bac3444dad8e8e16446bec5d9022627fe2e989f3897a13a23a4c9491d8a012c0538287223e023c4f789f31d1a34a46be8d7b20e204741e087491ab527ce147828704323a8483884331fa1035e4728ee71dba0fb475683970b7600a407b81f90f6a1dcc3db91730e8e1644a4585d90ba612f4a3c871d1d8a0ed41c580d693df345c2198ea881af16443a385d30e3a176425e8ec5076a1454900857101ad17e602080a681af035c25e84e901aa1cbc4f785f9271127be03289ef24aa36b436c49ef8d260c9474d90a5206e43dc34f869b0bfa27bc77e89f31d423a324f9cd5708663e1a4f7c0ad014e27fc4f789f7161a27cc02586db278d23962c887472916174c0a2809f1d1217641f684bd06e23b1439088e503c216b41c588069dfb10c422491551af53b9e1f687470b2246942ec4edf823a055276ec02907da522c0a48a409d5b16443a385d30bb216b48404d91823a05f26bbc0f71aee010403d824f1b223ab48db8f009aef35dc69491b71a2d3ae6020807b04ae029c1458f969d6b3a647b68edd236e3d62750c04b291a01ec21989829a6b522ca3c815f0b2234d2746c04b223e44840534d358e8e34d42e94e8986e20702743d03704f93a0e26185671c8534ae2618e42875b0834318823c805300a4a4540e58b46045c2a68192805303941c585910e8e521401494790336067c07285d324020eb41d094371d0634aa742d03721993a0e0cf84331e09204e8f882fe875b16443a385d303364804a428029084203dca3c819f01ca12f476283970b761c841dc815f1d06072c0fb87b722e646941d68d2f0bfa204a1d6c433008201ec77e83ad049643fc7734e839a1a11242fe8e8c81cb51e43a3859101ca174c740c16d1a6b07949264d27897213a2072c7470b2203942e94d05859e44623a5c62b0db103960148421290a06940cf819b28f21644072851b234a13dc71c84331a0903963a39485005210840cd84bd1d8a0ed41b492010e8e5214014842128f2067c25e8ec5076a01941b7871d003e0e5c2dd83eb01ca349c69a8cc70c0e1d2c2f290869a6b057c1b7871d1a3217ac303917f216a34bc7448efd1e161d647734d278b760e5ca3c819f0052521421084bd1d8a03940af9485005210840cf80f728f20e5c2dd8d270f6e07dc8ae8d2d839a3a1a693c60107d645cc54a83ac9a4b0cd40ab40e581ee0fdc409860102be03940e581f70f761fc42198d291a4a34b414a91f68e97045c090874a9a330da4464803c902710cc2188d348e9703dc07281cb03ee1edc8b9913f02aa14a41d6cd2f1dbe3bf4020838184a201ea072cd0d08663a22014c3ad0e3a52142c887472916174c28a819f01ee51e41cb85bb292600a41da83b902be03946868e83291a1dac3b687b90fe207dc066838108ae3a3412b830487030e343978e091d02092c55d40e58e8e0eb438e802929160ed42c885d303ce066c1c58f06805316ec1cb80f728f2522c0329493290a0eb438e85910e8e174c25e819f0336044c27483e708ae112c014948d0ed61ee40fb81c7019a033c0e683811026026491380e502be0e9475c8ea1049e185c3a54813872e1ee40fb81cd10260e946934813a91e3a121c0c3970f7207dc0e68381291e3a221c0c09901ca0e940af8eb481cb0ecc0b682e3102500a62c887470ba612f408985bb00520b8c1d28d2b0132204c0b64029872e0ecc68c80292402057c6864029868a00a41c080e503c24d0268cc15f1a310e0608984bd244e07340fb87bb10360e0416482d924a201cc6895493a90a16443a3948b0ba6066ca3c83970b76142ca4981e1024616b40c9549985b2220aa4bc5290a8d525614582cb0605524e0e5819f01ee07dc3db917310ca52342a385291a5e524622591a4a91f079465843ad8e8e164407b9479033e522c2e9819b1292480439083970b760eb4a46876b0f7207dc0e381cd0396523c658816ca91f0e84693c15f1d0d0eb63a3859101ee51e40cf948b0ba6066c4a4920111de1c8403283970b76523c0e681f70f761fc4a4883ad1a520a2c14a8d27238e3492a48d491075b0eb46955491872e47dc694548f9a5a0e84695548d808201f2a45d479290d522606c80ed09d1521e3a385910ba6059c28d81e511f94c8e25c9322a90b1d1ca41c5910bb10d3618f834ca90307840c8547f8fe2231aa3ec06707d600f2a3dc09301223772881c2d122064a8a8efc2d323bd4e4e01d8039272548f60e5923d02a551e63a3859128ef42142ec547585960c12a39c1fd046151c641a877aa8df0164112946d8d3e1812a35c3730d3a4e2aa34c7430bb1101e0828406a8cf0834173912ea8cb13041e6927ca8c733342069461802a006c8844ce18856338297fd2ff0d49509e34d9426a8bf12d4354545d80d601b419f51dfa372477aa2dc58b0b5a15b2a2cc2ef0481515e25184d887ab1b4c2b6857107aa4c7243bc4c30905213e2d1817d224a21da30fc84f0c3d515618f858319a20de43d491690699514e03393b8a8a31d0c38050e5a1ca155a9aac59926aa0e72a27c5511dc9498e1669262a89b) (q (ReplayFast.packedGroup 6 0x1234a2b49b785b6093c91549a7820211147d0499f899249f226cd1a709b1266625a9134931b3ddc808897b8032102a4b8c9711ef23ebc1238d8a92e325c412782491a9925c67ad82551ab925be86081df06bd0f761ee9398926b07842af819492471b641ab868e923f04bc0c848f39aae247c6fc88f31aae247c6fc8d4a923f355c12982550492356a479c24d1a8d232602d808a911f157469543118276223c853426388961812071c9c71a92038406a809d012e026c72080e3119226644d389d1124611d448f896f04c623cc705893f126a0a547e983111ad637c249ac8c91c82038c4cc89c713a211d448f89710af637d43868d490db6450a48fc923134e027404b80310042247c49f814f11e60294977491f86da413c60548c99a9223240718e41138e1c342a686db01c2035404b809b06260af49228219131a26644e8869510a2437c49f914512e123264db8653123e1a7c04b809b06de0b0c16288c9053e179407080df006200cc8979269089e056c0b648c986de02649f288c8923f352448786571399038e071891f12f6267c72089c701c200840198653124626241f68935262623cc4b7934123d6058c1d2912f044a33e4487534193a2266423a8923013a025c0528e10923f247c071c6530d3e26dc71980e2923f4d040a481351a920e5c72089c70e1a1b6c07080d5013a025c04d891f062224fc4cc89d1124623cc2bd8475014a21447068e0b21be0a2419753418ca624d44dbc989133f267c6a44935932626dc7274931926a24c24e3c9bd1a9232dc4e3853b136124d629b89349dcf027404d809906c60d9c38f86d70ae13ade09d8ee692df248c1318999013a025c04d8099014a382c6ee847502ea25ba719c3ed1d6e3c424dbc71b01c70fb407180d5006a13ac14f927d08bd267e32d890e93271644727498f933e264c2bb898e933f15ec2c089b6923f38cc48f8afa931b4f644cf857b131933e66fc8cf8a64f00d40188508a617025c04d87150e320b12977c13b1b913d6636886d50c8d127e052849e9bf3093c12b82551eb137be0d18dee8bc737e42f15245812e026c34f924499f3025c04d8cf799f24bbc67b828919f54bbe145828f1a954b9638e92b9a1fa3602934c6f30c9949161b582c2a487025c04d8dbd1b720a246df5201833e07c28f8d153081947ae04d80991ad146de04d809924d135a61b483629a934d944ec48bf917e490c4e0426392462744131897099f333e46a482951ad13b3637985ed1d99455601d803906493b6e2f28edaa29f1c2c34a8589112544e6379930aa243179c01c8275064634240d090c1098a063c24151198d3e0fcc95c510384ea0dac8f590c3858a042c05b431d86ba1b6209bc31d026e0caa7e8c6e71c6a4ba27d0c07d1f37100c3b74f97906e218a7c3d24528713dd616682309edb1dcc8da4f6ba48a02024c0c0fb2872123c4c04f6982024fea7b3c05128553d8e08391029ebb1a742f6868a9eaf1bac9b64f0ba3224e8a782c5ed0d561a2a780c12325353bf61bc8bd1073609749724ee78b0e429a76ec37304bd1d5e18d87569db7519c3284ed987a6158c2454ed184e24302766c6ab0c8d227e0ba889e9d8b0bb47044eb98d3e181a75ac73d24e13ab635592ae9d53132c26187e295a707845694ea18de61aac3244d678456503a6abcea11ace355a750cea10496091c7ba4ea19ec609447d04e9780d201ac0378d1c9a1f07440e48d0e9d1b01a407f82cb0f0539f638d871d038138fe01d8033005a00941b68c1e902707e412888129c7316343904e2fa55e36ac8734df78232072c9934df38b16164c0c94de38e361c7c1614ddf80aa4f726d6c05f24dd35de03285189ae713e489c4d19a5de0d921fdc69d04ea0d8c1af86d5025e4a6c34743819a320e041fd4d59852a03e48614d538fda0c0269ac5950a3d34660d283fa94f706940ce8dda937f011c1df8491137e29c607a807e94470734082878694371ae42658736941f0bac14249db8dd608aca03495592aa3de47f882451f5d25564aa825304923e624aacf6b049a3d6a475c74127d61cda472c6170c3639f2442c885034606746fb48859bc6069476845e38bc6371a27ec4fd1b751fbe54a87bb804e022a3a4ce37033e391a2f1ce49033e38e2238c4b308e113f6717819f1c7d11ce6e28dbb1b8e12cc0fe8471877a10948a743fb9be606746ef43a18072056a1c0c1a31d990ae602c931483f301141c040d784ae020a051c04500f900a60fa87b90fdd007e2c8874707da17642e984bd247e3a342c880d70e8e1c8447780f728f200a4a458d35072e16ec0fc87b7227e1ed43b98ead07da3b7477388e50bb2174c25e87b322e6252490087491b5a14542b887bb0fe21ee41d083af0572007c1fd80a322fe1804442949513b63564166824b21710fee032868f079617cc0a18d18814703dc1fd83af003e44fc032839702860d042388d1903f6028a238c0f7007644bc75a94951d2d0fee05680a713ee27ec02084751aa5028e04f8f69014602a402091551a95028e8a9808f01460fec5368a2314e2098c239846f0a7a104c7b343fb8e1a11d423888eb14f6286c50785e30e9e1b6c37384fd12a90e861d0816c8573183c3b980f7072e09041fd8601110a52544ed82b91ab335bc2188d7293b73ae46ac48859aee3e6c7d084351ab50fee3b980f71d6a) (ReplayFast.packedGroup 6 0x24c1768033005a266407884a1098e12ec6e68dcb03b2111c08087809333079c6db89991b99527610285ef004a022ca738dc70c6e5272a73c025011610841068dbd1ba20b5c01b860f0966539c20894e929ca36caa74cdb705da05440e59011020604146df8dcb05220e940b454e7806e539497c54d78ac63efc76c52f98a5236ca180c20d1b7a08146dc8033005a535c321830125f2371aa6bc03b133e535c6e354cf841a36f41028db9007600cc01682d71ba2533c6768dcd0a62371c321899ea99f0b5c6e882cb1b7e0c04a6754e583c6056aa71c4c31b9953866a6885d0f35413622a8dce8e9f014c1de84a500de215c8a9943d209a10346d985250c1e373412181e51b7a024c0ff874f022e056a97acdc5077a4bd2a6fc4530f76420a947c33522c61f3c420852924a5484e07186170c2a371c9478dd085cf183c1738dbd05c236fc1778dd100d60b24909902ea9bb0e640fb54db85ce36f404982e11b7e0bbc6e8806b0592041c2548784a9b30d1c0c054d383ae01ac19a83a7107645bc8bb8017046d0e9e0088013074d51ce17693651b7526ae16482e105c636ec6e18201066a08dc88b89aa9947091ca3943018c86371c3188dcf01e6037406c80db01aa328c6788111297a372c6db8dbf05960a2412983010fe621746a64ca38c86371c3188dcf01e6011421a825500fe1d943b68ca30fe236fc165924585120c02651c1131b96328c25284a91b8e190c6e84ca39b6e044c6e580f301b20114307809329a6371c651924505aa0b5c6e18dd10c7619049cf8db329af14c4a6ac7311b994e7e0ad812b273d49160349135248a220aa69cdb70226372c02286371b9e111ca49876f10ba488aa67c1131b96534c079810f19e2044c6e58db7299e36ec06d94d71b8e535411e54d79b6e043c67881cb012601a40898dcb01e610bc3cf8531014637343b29173110652d416b94cd1b85535601d80dd24f9534e25184a529a33724a328dc6a99f024c0e582d3048e44d432784a70952370c6e694cd8e623742a65c5312949532617984cd298f022408a54c5884203cc6e5811108a233c406b8dcea98712a46e5508b8cde0a12692d0851b8a04440459257211636e46e38245228637046df883d05fa42bc6928dc2a11701646dc82451b7e043c6db82491b9e009c84594c1a0fe372a845d08b11294ede42b8853227e4eda845c4a3012a041422a849d011637147e2802723f23744a608dbb00da0b6c6e081611b66171c21b81cb2115530622a86371e861062a5fc021013a03540718dc91b9e022c22e8dcb08aa478c6e354bd80e2043c07854bba85e159c3ea836d033152e60cd8190a96f07341678882a96b024c16a883aa46b0b341698dbf246a36f2a59c11f20fd52b61e6907e9ebf49547af51e3a3c652b46df51e3a7b212dc7e2810f020a01bc25180950b8e3384429885911061ee416491e303ed52c642990aaa95b52b40e594afa33e36caa56c3ad00de025425181051106214ca55c1051a990eb616482cb059a0b446de8dbb075a3742a54c3a51b81529e0e594a582b636caa51c4a91ba152861028db929360094045845504225272a4fc5b309a1526e108821901ba526c22a949d889e1822a4dc03b2169525685a80dd01154be667692f8a927040403f548b820e1372a3cc60f047d4bd63098dc5084e3d1c97a865ea5e74bcc0455457a1fa36e2a15d1291b69503e1e083bf1b8e37149f2c44f1191454606e82e922a124060498900a7bb3ce46da53d9839649160e492451b654f1e04980951b7a372425c8f888d4f0444353842124ad1a9e16d84b30c364e8c9b686a6a7470934122824b1b9e36e467893650f8a372a9b2c2db0c3612cc0838db71a9a10ac42b885b22a621f420684110d4a0eec1e0852526c94db630d84b322a645dc206801b1f214c2608181cf05014a8e25e8071022233b40718dcf20a3117427442818c2a09341669161012602440098dbd1b6a4144118835b05d20a1c3e78281103a19bc3525161859a01b4884918b216645840fd820110fa36e41438dbd0d4a428c18a90cd0cde0d5c98449b78c2a06e44db521b898201dc30a824d059a3e246de890b0f9e2074352866f25c147966db8115039a33b46e141b98006004c0dc48959fe63722269d21b1b650c0e1688107094a01bc216936d112a4a8c12682531b7636e487f8db71b8607341818f47077600541e0878723ca372440e85c109a63734337931c86074db444a92a304a636e46db824d1b7643fc6e181cd020e0b441818287094a01bc41f915310fa20ec26980930cde13bc6de4895912a09341298dbb1b7243fc6db93998732370a44ac2d10c2612949cc86a7912a1a9a9ccc613085a222c32f536d8c260b4425288438fd2210c35353658cde372498e8dcca6833704977c161086633c2934cdb70392491679f8db4a33f05846e051438c360ef425984128053467c1cc81cd0051413e15990548c4f18b43134fd3889a47e2794c51b1b0e3c1a5dfc70b177d37862e385bd1e510e061c08de092df0dac4b74fa1816e0af20c2c58f03092efe386870f177d37e67e28e6a9beb37d473884911b9537d624a848d1b9137c61a3826a9ab70ef47a34d57839614a40ab4d4d894a171c21584dc9a97009c20c4d498952269a6a3c05d029d33e624689c70ce6274642a884508f12736032814e938f)))) (q (q (ReplayFast.packedGroup 6 0x36dc1c1879b0f4636cc0f48dc708a652220f4c02d1b76355c0f488128f47055c201d19f19e10e0e42094890806373c0ab8cf1005a36ec210845308b2371c6e2861724a6149429483831b99100e0ab8cf108ba52221c1c1e51b65082e25887a31b8d055e0168dbb00da071c1058dcf02ae370c0f181df03ce36dc6d98db51f06373407e80910706100c6e387a31b820bf48d28dbf1b8a0b34125804722651e8e25a84ad1ba23fe46e4440382ae370c0ef8db5012236dc07e81e71b9a078c6d98f83005a36ec0e380eb096214c48ea8da3260642bc6df82d30ed636f48fa89b71b710e0e210845708a237146e3804724c247520abc20b1b9e00b46dd81c701d60b640ab8db303ba07946da8dcd1b6e024407e83831b7e1e8c80087b3080540060168dbb00da071c80088831b9212d42588dd11b8e11447fcc3cd23f11e8e1cb82908707055c6d98db701fa07946e6802d1b76071c12583990706100e2df81f68707055c6d98db701fa07746da809103ca37340168dbb05b201b40e387b30f72220c85c84b10c1e100c6e34157805a36ec19a81c707061e8c0ab8db503c2193e2938dcc870700b46dd833505b2071c07587991036442c327824b1b7e0a441cb83828c9f00b46dd8335038e03ac327921722c603fc6dc8dbd1b7e26de15283da8417082c21ac0fd1b6d082e105802d1b76093c0e389b71b8e185c21a946305b2370c0f48f6ba226020a4dbc9b71b9202541058e75805a36ec1278e751b9a1124041876522e644dc7fc8dc303c6077c6d98db50a4e3e0ca1649b7805a36ec127820b038e3fcc210844b1b8a011c4db8dd111520b4c6de868525c122a60168dbb00da071c89980911b6a07740ef88a8936f093c16d89b6944740dc14246cb8bda1a14324420b805a36ec12780ed01b2082c5118dd1018a39d46e684b11b8e1b2c3b280829ceb00b46dd81c703ca079c6d9864f1b85288e06280d1005a36ec0e384b51b9a07940f388a989a6370a409c3351b851b2e893916d226e03440168dbb0d96183c4858231046a36f40fd8017102636cc19a8dc303ce36dc6e685271151204e0e380ed01d607740f28db51b9a12b46e483cd0d0a1e16142848b068a39d2365c0c5005a36ec0e386cb1b86100c6e681e50c9e36ca365c1e71b9a100e2568301a8ca3722108c1031b6d07a60e381e303be079c6d98f8323a237320b9c1e303be50ac6d9402d805a0844678402d83d205cc6db80fd03ba36d40f18dc3005a0364075807b0eca1db48bc87f1225e519c0fd82051b7a36e49198265241236fa0f4c0eb008a515a0b9c2111b6636dc678802d01fa100c6e891fd040a08346dc8dbd008a01ec3b2876d226e1fc41808dc303d248cc0b94301838e077c1808f8302a9100e0168812842300b4a3380eb225e083ca508dc7042236cc2948ad0842336f40f181dd03ca370c6da83671b9a0d1c2928aa4805b00b46d9919f0d9500b6a338dbd012603ac8978025048201ac06c86cb011636dc21082110c86114c0168dd11b96370c16b84a9020a171c2018a22842303ac897802501b21b2c04584211b6e519c6de8093040a36e4120860f038e371c10886311b9e094c6e08dbf0a521e146e58105094a10444c6883d05aa42bc6e1815503be3e0a3c2c0eb225e009406c852904821904045842128ce36f404982051b7207ec307806b01da42146e28291077a014c92983a510721d347c184eb03c248ba108cdc701d644bc01280d90d96022ca338dbd0126084412081c71ba212cc16b87851db31bcc3234785884236dc22e8dcb0a5204144c646cb81d6090476c8dcf19e201a40e3860f0c6218dc6e88dc709661b2c6d981e303ba370c6da8db705ba024407e87848d9733c406c80eb225e08146dc82511b7e0c4c6788dc104a236fc1d286cb1b6d3b669098cf082e7373c0b98dbe9be31494a1f85a7133321ec41e48138d420364075912f28ce09041028dbd1b72024c16b8813133252746784813a8ce36f416b809301d644bc1028db9004a09040e380d91026022ca5084211b8e12cc294898d020a372c842845d1875204e67881e9226a373c25986371b8d1b2e0f48dcf19e203f46e181c701d601a487e9467048236e46de86370c62371c6e884b3296a45cc0fcc433014505ce07680d901d618c436583130d72090c1b7817283d333c407594e903f207a46e88cf101fa370c0e380ed01d601a48c78db9008a5164897946700f6183c320864303f636f43b2917321ee371c16a94b522f232cc2588dc91b9a3b640f0866f1be236d20fcc1e91ba203ac6df8cf104ae370c1cc82cf01fa43f46dc804510260a1c1448dbd041a41a4121827f1b8e183c3428cb31b9107a667880fd1b8603ac0f48dbf04ae231c3f690fd22e607e46dc41e999e203f40f48db503c23dac07594e729d30954a2b54e79b9a12d48c78db9226a519c0498dbca4370a9418741e99ed6071c678809103d2371c30984b3086a1d44909d1fd04aa08146dc41e982a205c40f480911ed603b43508cf123fa00ec1088205041a36e493e82550c8a44d487b84af29ae37227b5c0eb05ae36f4106912e8c2301dc07180f11f120b2417682e31b7a36ec6df8201242608c43e7881d0c2219cc90d8dc88f03184c21a8f6b082100b632186370c8a3744a4e8dcf21ee33c401693ad1b6500b61028db9008a09541068dbd05ae) (q (ReplayFast.packedGroup 6 0xb6c16c82cd05a637446e18dbf1b7a0334a5e8cf120020d1499f835b06a636d406890cf1b721cc435c8045048e37343968cb30a0e122c6e491f527ae2702659c60f01861b6419386271b8e373c65989591b9103466dd82d91b860b6c6e894d51b760b4c6de82db1ba21a146e4866f05b2370c800835b1b6a0d141668dbf005a00c416480cd297a33c46db80d1022e00e42a889c10f421e9c8b9884708f600241e08dc7263210846ab50019b760b346df802d00620b2406682d91b8600ac07882d31b7a00dc8668309072903366dd82db1ba213146e484cb1b9a00ac8008dcb05a636f416c8dc301a203341648117006e1ac4142834506b636d42a889c10f4e21fc2d285c11b6d400616d8dd1005a12fc91a4ff98e5a3fa634186d8845301a425381e90451274625484cd1b9237d43f98673077e27427c1c1cf239d3dae2288a949a9312a425984af1b96371c6e4809d116133d625482dd107526de3b288370ece108417e845108ae370c6e38dc505b20ef44db8dbd040246e408b8cf505ca3744259861b081933d64db8dbd05fa370c3b587b90eca45e4016829107b60e5c1438db7236209940e683451b6a52e40f749b785be26da472c24b28451d3e6e3842111ca183c30d8dbb208a36e43a790aa91cb371c1de84a5084210348a9885721551efe6e28dc7077a1294037809d084207a401684c319ea37446db87bf00e2043ca5e9227245a0b8c6dd8dbd1b86186c0e691f129691efe04e8cf51ba2371c6e28cf10f7e183c47247bf894a07a43df4cf59b8e37146db802d09860b94a5e8cf1094a07a4a0684a500de07a465287311b7a370c04981cd05aa08a248bc1e9122e35346e3491788421fac8558dcc8fd737142e387eb08aa245c6788dd1008e35223f5c3cd0842171c2668469291612a46e8895921121fac2b18db9133e18fc852946e922f10842e381e9099a132403b82f308aa18bc65d8cf1022a37149fd876b0ede1ee442e87f3013a4794676939903ed1fce0f484cd1b9237d425184d68fd71334264807705e608643f984550c5e32ec6e287eb0136027492182bd1bea245a3f5c4cd05e61faa3f9c4cd00ee0bcc6e780e30fe61fae8f287ea8fe7373c12980e3084201dc2278dc50fe6370ca648cec8fe7171c0f484cd118e1fb43f9888b10ba197c26f860f28ca37d23f5c4cd05e633c408a825119da4e643f5477d899200b417294bd0042038c94b8dce81cb149c0368095039e129c2e381e9005a0b343be878719ea3ddc0cd887f01ca36d2692c10f239511c66db845d022600b403894bf1cea37440458027096e37143e28db91ed636ec0fe8471152a371a238cdb7115237340e78471233e36cc2988d249ed7044c22e92f29ceb0b948c14da3848a09346dc87c51b9d355e07e807c91cb186c4724bf58ce61aa24bec2d7276123969358dba9153044425e84391b8e36dc038802d1152373c071843101e223946df810312fa4a8c17782eb1b8636ec6de81cd0732071c30b890b0f961ee48ed497d9b7e373c0888dc71ba2421492b8db904a64bd2472c071097a04440168dcf01c603c46e3922705ca36ec472864b038e2ae2454c111097a10e46e38db700e200b43e28db9115236fc25b94bf1b8a03c49138dab077a10941728dbb1b8637440e6941b233e36cc2948d24915342143e28111097a10e46e38071005a37141de842512fa372404e80f11b820eb46db810305e636e40b08db3039614a454184b31ba20bbc1758dbb1b7a0af412288a895074044205497d8872371c6e28425075a36dc0818095095637040b08db3039614a44c648a985122a0a21cc417004e10e46e786a30f77009c94b8dbf075a36dc08183cd1b9202541e28dc5007200b46e58df50946171c21b84d712fa214ca5388828873105c1e683c51b8a1eec6fa8dcb087230023ddc41702221eea409c02d05920b44a5e8dbe838f09241268db90fa636fa0abd10b12c100b60e38cf1005a10840ab8dcb01b2232421b8dc4838f00b40ab84451b9505ce9fd8dc4805b00b46dd81571b9605cc2538dcd03ce370c0f28db3066a36dc0f08f8303d2171c5fa923c82e7055c6e581c71b6e05cc6e181e303be079c6d98f831b9a149c0aa822d0f3505ce0ab8dcb03d205cc4098db7005a36ec03681c705b21e0c3dc88a91b6607946e685c103ee2fd606c80eb072e0e641898dbe915300b46dd806d02ae372c0f48813038e0b6441d9177066a08dc00b87549027055c6e581e9005a36ec04880c91b6a07740ef81e11b66370c6e6852729a50c063b7822d90ba42aa114c83b22e64fea0f4c1051b6d05ce30781e91b8e055c6e5817319e236dc1148455089e373c6e285c7060207a46e3946502ae372c0168dbb00da071c0758dc91bea0efc26b885710aa214c418884511062fd423c82d3059a36e43378dbd1b7e081c152827e845307a46e380ed083905ce409802d1b760b6411682291b863dac0b948138c1e07a46e3802d1b7603b44098dc51976373c1278e75000622a2409c1571b9600b46dd806d038e011c9fd88a90eca08ac89b8883012200446da815303ba36ca180c09506011e8e03e80090819169e2e085a68707108c66a41e982ae372c25281e91b6607746da8091038e00b46dd806d1b6e04140f18dc305b21e0c43d81e51b9a14947f441e99b6e055c6e5810529c207a20abc15719e2) (ReplayFast.packedGroup 6 0x240430786b8861719bc2f69068845300c4015802d003603c407980b51b8608ec6dd806d025236d4048812d0256033401c83371b9e0c2c6e390ad0842113422884551b8a372c67880471b6e07246ab82290eca3734441873129450c2e018802b005a006c07880f3016a370c11d8dbb00da04a46da8091019a045c01c830b1ba2186c9d184b31b7e52f40898cf11b6e372c0e48dc10f06462c3ae8405225a21f46e4834503021534354866f09150c2e018823b1b76006c19b8dcf016a370c1858dbd025604b43138ff90d710c2e01c8129025604b400d8031005600b4078823b1b760cdc6e78627133203cc05a8dc300da36d404880cd022e1cb436c87311b9a07543c18787225a21ec423830b1b920cc63408484861707546538ca9078215444e0847b08ee05f41a486750ce2162429785a8803702d46e1823b1b7601b40948db5012204ac06681170062329c65480dd09420cc400d8dbd06a615cc6e3830b1ba21e2c26584c51b9637346e481d50aa210ac1e0878310761e1c8969153108e27040be84ef287211ec23b83490c321874295430ba74636fc6e08405074a4304185457386a608ec6dd8331003636f410084a101ba02d46e1806d025236d404880cd022e131c26084c91b9a37246e881d50aa219cc3c391c9108e0d1494e940f19e2092c6e084051b7d0d4e198801b1b7a04a46da812d06a6371c26384c1099237342b98dc91ba215443398e2515ad0d4e1a98dcb047636ec198801b1b7a0804250806d025236d404880cd022e329c65488c11ba2132c2628dcd1b9207542a8842b07821e0c41d8787221244b48a988470c3218744e0817d287211ec23b83490a5714ac33892369183080425081291b6a03347c8861b0f9e240442081d509de37341e084c31b910d4e198801b1b7a128406e80b51b8608ec6dd81291b6a033401884bb0f1612f46e38dd11b9a186c0ea8900866302d46e1823b1b7604a409681e90c8a372c6e884bb097a12e46e3857306620d4c3d1c43519e10d4e6da81e91b9612e46e484bd1b9a154425d8dd11b6e040c6df835308e2192a1a9cdbb03d2372c25d8dc70c362b52198d3a31b7e0bf46e0401ba4d2128406e80b51b8608ec6dd806d025236d404880cd0f06462c41d8787225a442c8a98847066237441a984c10972371c6e5861b09de006c7c893a31b7e52a418944ef894210ac2064353825236d404880cd094208ec6dd806d0f0644b43c388470662374441d9153022e00dc6e48e25050a0d144e08dcd098e371c30d83c126821032198c4a1022e00dc26484cb098a371c6e68dc90aa227041e08352816b08ec6dd806d025236d4048812b019a045c01b837703a613bc32288c1225a02d425084c9099613143c38dc71b9a3724423855113820f041a387a308f502d6460912d09de19140948db506ee08ec6dd812d025600c401b80b50c1e0c9c3138dc71b9e0cdc2a783311b79153e0e980cd022e00e410083471202242c0c084ab0f8e15346e49159091619bc1354337805a09341278dbf297a33c2198c6ab04fd02d6460912d09de19140948db503a60ddc11d8dbb025a04ac08b8039006e266482280b51b92400413f90a11b7a1534a6c40b5807213bc8228645025236d404880cd03a608ec6dd806d025604b44cc918b23a6230440c912d06ee045c01b8ca7191609fc6de872b04020d1c65e82650db202d40c083370662176c34b854e991701b4337872b0db21a0c645504589de19140948db5012203340e9823b1b7601b401c812b025a26643c38847118244b41bb8117006e37348228dc90aa227041a38dbd04fe19bc834c47b078232ca822cdb5090a4006036866f0d0a322e6458dbc933326646e684b11967267c6e34999933e371c65984ab1b9123062778645025236d40e9823b1b7601b4048812d025603343c188c1094a128c6e38dc9064e5192460c039025604b4277876b025236d40e98091019a08ec6dd806d0c8a1e0c018802b005a128407888c11b9a1f2c1bb80371b9649440888dbf19e2092c4cc8dc709563724659860f121636f4342827e99671ae4340872b0db1266619394c51d49230625384b11b96371c08983271d4a53146df4645805600c401680f303d203c425f8dca89df04a46da823b1b7600ac018802d1ba213bc07981e901e2372c25d84bd0972371c6e68dc90aa2149432247a38cde09fc6de4645a00a266446044ef9ba219140948db5012203340e9823b1b7601b43ec8787108e462c43e80390f463734277861b0c2a371c6e7946508363dac6e4844d1b9615448ff8dc489df0334a2f866f09dd1e8e3ec80390cc6371c6e0823b1b76186c03681291b6a024406681d3107645cc8a9816125de1e8c67847d9896612bca6846458de61912277c1291b6a074c1bb823b1b7601b409580cd006e09fc6de8201068e13bc132826b1b820a1c33981611b9233c431e8901048e331c6dc46459ba204a46da81d306ee08ec6dd806d012204b409580cd022e00e401b86d90bda09fc6de8201068e13bc13586731b9218f43c1912d03021534850873a8c7b00e4250848489df024406681170fb2456489691c5030212cc257854d1b8e43246e4427f850a41d413f43678c7a191436c435388f60d1484540cd859200dc89780cc85a718ec9ea40d1a0ea13bc1b340cd81860b2408b8039004600ac018802d1b76))) (q (ReplayFast.packedGroup 6 0x36cc03580370c6e452ca33912f1b9e36fc6de82ed0422095c6e181d7045240bc1bc87f128e9100e0a9860f00fe006c6d980371b6e072c20c8dc3066a36ec201912f08a6536c6e544198806006c6d98db7039608bc0a9802b006200b420a845308aa02246e58dcf01e207a417882e305da37446df82811b75100e01c802329290ff606e90b4845f08bc1fe8dc2845f08bc67880cf02a6183c03f801b1b6600e401b83351b7644bca6d94c087fb08bc67884a1007200ac018802d07fa03c41788dd120fe530a1fec089022210e46e584a71b990d4e19a82658e62370a117c01b00f2059a0b9c01b1b6600ac018802d02e5054e01c815324f905ce6d581131b86489c19a8dba82a7006c6d980cd022e128426384c1097637346e48dcb03b202540f48f77003636cc263864e80ff01fc2638dcd003636cc25081d90976372c0f48117019a13046e480950ea901fe01c90b50842054c857876b02e633c403f8dbb045e36fc10882651b9608449fd80d71b8a51146e7426588a2112c6e791e91b8908be01b802d04ca0b841a9407f82e633c40a990af0ed61e648858421019a0ff403f8dbf018a09920b9c1530f3621742108453089e36dc6e58dc50b8e1fcc48b8dbf04ca1df4a51407f8842033403f824f1b9e114422681731b9501fe117807e87fb092c472822f800e08ba0a9c01b1b66054c135c1cb1b6d054e00d8db3022e054a132c01b1b6601ac0668117007209ac17282e105c60b7c6e88dbb1b8636f40eb809304ca20ec0f48dcb216a11446e7861512c2442c3cc83fc86cf445c4b0426b803636cc0668117007200ac018802d01e222c4a5e80f31b9633c46db81cb02a61d54857809100061dac6da807d025e04c42108447215a373a114c2291b7e09ac1858dba86a735246e8864304790c2e170823a84d7006c6d981d7012601ac066833506a6128426384c90f0637346e88819137108a600d8db303ae01ac0668039045236ec19a826b0942131c264902f1b9a100c6e84229845236d4098812f006e0d9c185840581de08f2201c81b13710c2e1148db5025e04c41b3830a86a7006c6d981d7019a00e419a826b84ca205c1c24265a2ee4a9c4b04229822e006c6d981d7045206042a6826b04ca36ec19a803924fa183c4b087cb10320dfc6db426b898e13046e685511b910996066801b1b66075c0358265205e21f401c826b1ba20c2c3079089064f2fd46e4426580721284132826b8c8649f2132cdd1095e42246e44229803636cc0eb809300d6033401c87a1225a45cc3c184a1016a36ec11482ef1ba212a46e582650832421c84184511b8a33c42208dce84cb0bbc6e884a91b96128401c86371b9e41fc85a8cf10842035a114c4a1007200ac018802d01e249f43218dd10952531485a40b58f4a206c8e987a122ee080419a8265045e0be48c3401b807202d46e882291966006c05a8dd105ca36fc1778dbb04d60bc46e18211019a37040b08cf125de020c3bf8db684d7092c2014229803602d46e882ef1b760bac6de820105ca36fc10882f11b8603bc0948db5025a04ac066860f064e189c6e38dcf049a153c3e68230816b08a400d81291b6a0244096812b019a02d46df82df05c236f46dd826b0f8e0d4c307890b233e33c41278dcf080a18cc6e344059b7601b4259843523890d4e135801b016a36fc1708dbb00da04a46da8229012203343ec91c5233e1e8a185c03924f909ae0948db5003602d46df82e31b860b7c6de834705c236ec100822901de033408b803922b2449413581810cde19cc2a6848b1b9102d600d80ef025a04ac01c80b51b760c2c6e3836724f90c2e05a8dbb0422467c67884b3006e04ac096830b1b8204a46da82290122033401b823f0c1e4bbc3a8430b84ae373c11f86350e9502d600d80db004602d412593a3049a33c46e388b51b9d02d61088229003603bc0948db50122033401c80b51b9a12d41858cf10662371c1a9860f0c2a413420c43539b6e01b4108918b0fe224046de82e90693231c6e143318422186c8598db926ca1a9c6e540b5807202d425484b3095e1f646e58dc71b92183c54a9437295a3dac2108dc519e2373c220876d111a197a05ac06d042208a400d81291b6a0244096812b019a00e48c587f1221602d46e188c71b6d0c2e114806d025236d404880cd1076006c07780390616371c9a0936c861749f485a860f084248aa05ac0ef01b60ba46de82011f2202d46e3422982520cc46da40b5805a18446e7863324f9006e6db830b1b8e0d246e480b51ba208ec01c801b09521f6431e8dcb0bda3dac750401b825236d40e483530692372405a8dd1045200c4015802d003603c4079823b1b7601b404880cd022e00e401b8783231644b443e89010d5236f4337878486a70c2c6e383491b92183ca32430b816a37441148031005600b400d80f101e608ec6dd81291b6a033430d84b306150d2605a8dd1045200c4015802d003603c4079823b1b7604a46da80cd095e0d246e3861b061736dc0e4830a869302d46e88031005600b400d80f101e608ec6dd806d025236d4066803924fa183c4828331839236da185d34128c502d61148031005600b400d80f101e602d46e1823b1b7601b40948db5012204b409580cd022e00e401b872d0e621b646e681d50662372425685510f061e1c896884713820d1418582851b7a) (q (ReplayFast.packedGroup 6 0x10942948ab4819b12fc01680cd1b76092c6d18cf0826736ec066c2ef0c62253a060c43f086637146e3862f197502d61e28fd280e7373c25f811300e613a43188dbb08e233c4307842108ae37140238dc105fa36dc6e180fd1aae0b643b289b7224e328c6dc407385ca044c6e784bf005a175c4a78dbb1b820eac17e8db71b860c3c0e682d90d3a13a4210845d08ae33c46e280fd008e01f44db8db9058a091c916807309a501fe2588dc708a2082a018c1131ce900ae00d8033004200d404e80e31b92373c2558dc70c5e1144776401b807201fc6e380b51b6a006c25084b1095637346e485670905006e6db80c1005637440c0818f1b9a06e411d801b1b66033408b81cb1eed00ae0c78dcd018206e411d80b51b6a01fc6e3801b1b66033408b802b006200b40998dbf24b6372c6db81cb0f3e33c4a5e84c31b9202547bb413380fe371c0a98dbb0c36063c6e680c1037208ec00d8db3019a4e8c1358132818308ec0a98dbb00fe371c00d8db3019a08bc06082e71ba2186ca698dc305c60ba46df8dbd274651cc4858dcb0f9e210480291431b9242046e240c181de08ec0a98dbb031e373403f8dc7003636cc08b80c103d208446e58dbf02e60b9416f81591ba236f43cc861b02ad0b9e11d81531b76006c6d980cd022e0bc41758dc31b7a075c19a9246845f08ec0a98dbb031e373405a8db5003636cc06681170ace372404a822f05ce37441788dc303ae4862173c22f016a36d40c78dcd0ace37242a6823b02a636ec03f8dc7003636cc066861b29a640346e1867305d236f2117c0ef0476063c6e6801b1b66045c06081e90422372c6df817305ca0b7c0ac8dd11b7a1e4c422822e847701fc6e3801b25f1054e11d815305c236fc108801b1b660bb46e181d705cd08be05a8db500fe371c2a68567118637220dcc02b006200b407981e901e212f46e5418f831e36ec1858dbf0422006c6d981d9006e08fc173912e831f006c6d9818f066a0cc46e1418f831e36fc03f8dc70372374430d8327003636cc0ec8531019a045c11783a722dd0cc66db818f1b7e01fc6e381b91ba2186c19380b51b6a006c6d980cd022e37041d28f391b7a024c19880fd245233c2198c1d90a623dda193c07f1b8e006c6d9811705be0b8c6de8dc3066a0d9c95e41b9831e36fc00d8db303b201fc6e38531019a045c17286451eee060605a8db5007200dc04980951b7a06046e4418f803636cc0ec807f1b8e14c40668117042236dc0dc8dd11eee00dc04980951b7a37240c782298d0a283a0dcc211003636cc0ec807f1b8e14c4066861b274604ca0c7c0b51b6a01fc6e3801b1b66045c1a2835b1b860cd495e927706fd06062628685050a063c2454133999a518420940b580fe371c00d8db3019a02440c08dbf042202d46e684b1260502d605a8dc30452533205ac1811b7e04cc6dd801b1b660cd405a4181845237440998dbb003636cc0e8809100fe371c0668117005600c401682e50c8a060407881131b961294981875506a637320c0c2291ba2006c6d981d1012201fc6e3806b019a128426284cb097e1e1c6e48dcd1b9621041e085310856102a05ac0b5042204cc6dd81b900fe371c00d8db3005600c401684a1094a03c46e5811119e21d646db40b5842208a46e881331b76006c6d981d100fe371c0668117007203bc17882eb1b8636f419a8347016a06e40c084ab0a9a3724359848a845304cc6dd801b1b660744048807f1b8e033430d84b3064e100c6df8211066208a467883350832370a201c32700fe371c0998dbb0c36006c6d982df1b7a14a44d5432780fe371c0998dbb0c36006c6d98117005600c4016832701e607a4108822f01e2372c6df8335097a12e46e18dc11b9a37241d292a5117d0c9e03f8dc7096604cc6dd801b1b660744048806b019a462c88583271b7e4e8c1988f9119e2001c8994327803636cc0998dbb0452370419a8dc300fe371c25981d1019a024403587871082462c43e91c5224a186c08b8039005a0e941ca83450d520604337854d245233c4189829101ba372c245920d1b9108a603f82291b8d08be03f8dc7003636cc08b802b006200b407981e901e2372c25e84b91b9a228c6e441338266054e01b823e826700dc898860f1b8604cc6e7862b0c62054a114c4b30373006c6d9809103a2045c066875482a701fc6e38dd10966006c6d981d1012201ac0668117007200dc1858dbf042244bca3391c5231603bc6de912510fa0d1c0c0854d1f7e122c1934133803601fc0b8865302660bbc11d4133a7be3d6432386d3026501fe00d8db304d6006c6d9807f045236ec6e083351b86100c678822f02a6183c03580cd0072008c0158031005a10640dc8dbf11620e946e5839503d21bcc99f8435049e091c6e78db90c5218bc36c8dd1026236d4048918b10fa1aa4337830d06d6433a21ac0390062006c6d9807f066a370c06681530c1e08bc2018cf1083200b46e081b91b7e0e944588dcb03d224046de8f391b6a0244884922b03fa10846dc9151216906e62018cf1045e054c30780cd007208441258435099242d421081b9245510d60668211045e054c307840319e2092c4808dbd003636cc03f83351b8637448b0843501220e5c9ee443584224584182801322d61fb220cc2e305d236fc6de821104962402114c40319e208bc0a9807f0036) (ReplayFast.packedGroup 6 0x36dc038802d01e20b2417782eb05e236ec6de8dc3049a08040ac860f0462063e8bb87ed118d05666db807f1ba20bc46e181cd05d636f4049877d1b7e00ac6e782ef1b76093403682c9042205646e588c70fd2220c2518dc9079a267a03fc02b1b9e038c038801b00fe183c30a86131b76371c1218dbd02b2372c0f484a9041636e402c8205204600f406d83bb078a0f340c78dc51b92108467c420b8056373c03f86131b8e18546dd860f0416036ca4d823c841700ac6e7807f0c1e184c6e381591b9612a40f486151b76090c6de82d701c636dc016818f0842113c6e285c709ba274442d84c10fe2489c6df82532489063e0458f431a95056608894de80ff00ac6e7807f02b2372c842818f1b76082c6dc824908e5082e0ac8dcb00fe371c259802b1b9e42146e28427077a103441f910b031e36ec16d820b0d4e36fc8cf8dc11b660cd46e182e31a49082e088802b1b9e08d44b0824d049236f46df8db9038f0b7c90d418f831e090c6de802b1b9e49ac9338dbf057a36e412982891511063e03f8dc7096600ac6e781591b9642146e28427077a10348a9806f0d4236dc00d802d0c96063c0ad8db3231e519c87f81cb1b7e36f46e182112969063e01581591b96421461d418185a220ea0acc181139601fc6e3802b1b9e10b40f484b300de038c6db8d4d10ae21748a9840d08220f0429285291b9237346d981590986204c3c3418180fe371c0158dcf060636fc087842d03d212cc35080e31b6e00b432592271a9a215c8a9840d08220f0429294e31b9101fe015818101ba01fc6df818f082a1f4c4648c3a831f060425d8dcb1b6e131c6e685c109a2325203fc1810982372404a8db7098e37340e784bb1b9617040f484a101ba0b4403f8add1212105426d88c91f8901fe17980dd01de00ac6e7824d04a636ec6dc807f082a495a0c0c02b1b9e038c038801b0302063c6df824d04a636ec6dc8059040a00f41e283d128dd063e0c0802b1b9e038c4098db700e200b4087922d297a489c6de82e31b76024c100919f1b8601b40e38db3039a114c19a8dcb046e07a48bb8cf4830300ac6e780e3005a06046dd818f1b7e043c913418f830236eca508db7031e37348988dc3039a0e641058dcb0952372c48689091ec5063e0158dcf01c6204c6db818f2262370a0c7c4b51086231a0c0c02b1b9e038c4098db7030237340e7822f1b8608ec6df8211031e231a11dc1811b9a36dc0e784b50056373c071881300e200b4087922d1b7a242c48087cf03d220746e5945f0ce652b46e4422f896a00ac6e780e31b6e00b49848dbf05c652f20c0cdb727b200ac6e780e3102636dc0c08dbf0422063c4638dc3050212a46e5820b88a610e20c7c06d0056373c071807100361fb43f49177199608c47eb8dc903f636e41e68059007906060158dcf01c6204c038802d021e48b4a5e8dbd05c6370c0c08335295d060648587cb10321f1c422810f003600b486283851b6a0d14403854d0ace3724257940f1189039616684a5085a185ca45885722a645dc3ad40cb819636dc0e582cd00da00ac6e7821101c601c422191cf1b9a10e4044844f01ca12a42518dd11b9233b43f58dc328fe216a072c2cd00da470a065c2cd0056373c04a80cb002637241e684c10886522c42b9177254e08c2015c02b01ca37440c08dc708aa1eec8fc4181830236fc1d6919f1b6600ac6e58db703d2054e25281cb085614a40a98015131903960c08dbf075a00ac6e581e91b6e467c6d981cb00d612a40728dc71a9a14a49db41538856054a072c455031e06e46dd8455112a06046df802b1b96467c6d980e51b6d06e622a86371e8610720c0cdb7297e06e40c08dd0837300ac6e58db7005a1df40b98dc723c637220c0cdb7297e060425b8dc50056372c6db84551b8e1d3c8f18dcd0f7e37220c0c4b71b8a467c6d981810a52149c6e3818f887237320c0c02b1b9610dc6db85c7095207a48cf8db30396303426884391b8e478c1de8a831b92130c409402b805611c46df402b8056117408887ee80570eb410886530056374422e919f1b6636dc4548dcd096a072c6e386a30a62009402d90111b8a450c1de8dbb28f2104a0b9c4c505ca52f20accdb7005a073c0e48dcd1b6a130ca5d85670b71055e2e38db682a7072c2948a82826712942119294819b36dc25284cb1b9a10ac2e0948a8183371c6dd82cd00de07a4250801b005a4d946e884c5099637246e68095078210ac060883b22a6532c20540c1839e36da03fcdbf042213242608dd11b9208f4102820d1b7236f41298fba80e7179c305402b8266373c3178dc70c1e00ac0888cf100e636fc25f80cd1b76092c1668db70422030404192630eda01fc3f883051b9a0e6413241338056044467880731b7e373c25f8dc1019a36ec1258db704220304041876d0fe204cc22884571b8e37144638dc30e62373403f81cf0b7e37c2099cab90cda0d040b38aad151e054454d839906320cac3759058819b036c8f7402b897e373c01681331b9e37040398dbf019a054c67882cd00da36dc10884bf005a0304041876b0eda1ee43f8815708ae37140238159118e370c88a80f1005602640e48db4805712fc01680f1278e00ac899415985e20d220abc211097e00b427688f911ee16ec07882f11b860734a6e41538d46117424e802702c237148fc8db31b8e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a4419549018e3623e638a85d891ef1d041c5815684b7464412d48e586e629f210bc273042d23162018650887310e41ce48c38fde42544ed48c183c206523b1c3790ec61fba45fc6e7207d22d636d8c0291631aac3f148a98dc6195c37c48a38cce360244bcc6b0d2a30c244ac373148120862ee8f568f330d0c0b4434d8dce0de418f907906561fd43ff87f7100245a4459882116960d348c6839d07360b34854811d020605548a68798911b025c15e4889847a090c17082bc908f1a545a248438d2a2eb2420c039004e053a41fd3cd26a1098e2288262903f05d46749188903320643db481da1ca0d3240dcb1b142604ec5b24819a27e190240bd0d31399204e2c0858914e91fce07b80aa8fdf0de41a647ed8fda2ed23f4c7e916c11fb6513813b16491fae305844d0c0d1fa6512813b17651f6695987ac85ab0b6416a8f928f9f0b2c675456b92b215aa3e6c6d10dae288a3e5c12b29c9103620685708f93050c0a5803c8f8f4cec87046438392190a245c5ed091514ae2c6852a8f870724a21437f808e0dfa0a9c10502a50fee1b583fa8f7f15ec6b947bb81263a3206bc0ff01ad1e9625492fa86fb03ac1be47a38b0e358a3cfc58319a11e6e1258ffc8f2712ac68344d38226134a3c3c74709f51e163a38f1c8eff138c2684383894a0e0a3bec11319891d762f68ea08eb703d4a464759808229c23aac4b91d4d1d4e292943e8ea30674a1a407580ea50ea208c73f08211d3e2c68da68e971a6c3a946dd811e51ea0ccc1dd03311b0e0868cbe8d77164429046b587224fb2354c07127f11a9e38686ba830f0db40c346918dba1b0a33ac6f1257d19c62c993ca8cc31b7c44b437d871a0df217dc4b305f5197e1b4932e831b16dc0c6464f8896069a11dc56704751916031881e8c8703dc900464183a23b7a2fcc28b0bf118f607c91808c77077c7c4463585d61a1466f46338b4a21d43d94427884e356a318c631086610ac2128d948c6318c421f84371b3d18c681d84451b2518ae74a901a8c4f16443a185ce8c3b0bb412045ef8cb217ba30cc6eb1acd18462348f4f08cd17be3768401284916a62c8857391fa32c428d42378e8e164c1b88f25046d153e1f385188a5f164c2ec452b9d624c8c6d344fb8b22174a277c65904563f0a276c5d9210a059a269c4bf09d912661228d58854702942c4906d0545122e35587e30d221a74838447b8bda17bc142447382560c92238ccc7205511068aa811e868f3e4c1a38fa2840308048ef4439a1de0cea21ac6e7085b1b6c8c940738d3601ca20cc04d07be51c40544415839607c2209c63128b1104637985b10d6a1cca206c191032e07842b54403823e42d21d9c2ed1d550eb63a38948818b151c4318865106e1edc20580cf018a07c21d5c4b10b7e14942058f970a8d0e9e3798736874b466439b43858972120a1bfc43f06cf50c48ba8d5686a7101c8878f8a8693046c7bf4337895a3e72198c1c100ba06fa193c36b04ea448401792de8617048c0c9430580ba4a2a181c05d016d0bbe08f841a85cf0b9c1778d3d048e3caa177c251048a34e2173cf231a6e092c78f428186b61592135c69d04ea0dac16242658dbe41f212fc373037d08ee0f09368846f1d1c1b883b2846b0dc41b48190846315ec34a8475093235ca066c075019908be14d87c90651084634f860a84171b343678e1a83d31fe497b418f823a3b1a0c0c69d04ea1a3a0b9c36d04bd0566081818082af0dc41da4133820a13ea00dc10b054e3f8200ac01b002a059a072c0db225d03361028f5e819714ec2a08bde805b10847f9401b803600b40ad40c18972490203fc42f292500ae12381fd008a524c10f87c30ed900560ab860f002a00ac0f48dbe805700540ab860f0196371c03f8dd10056373c0718071003600b40608dcb097e42140788dc505de0bac17884271b7636f46e1824d251e5292060c01502ae183c0658dc700fe37440158dcf01c601c401684a5085a030417780f1098a03346e48857078247c200ac02b1b9e036c0878dbf01ca36ec00a825328ad00560ab807f1ba203946dd86410c7600b400a939f1b6500560728dbb0056373c0878dbf0222372c0658dc7085a129407981570c1e01bc6db80710036072c0ac948b10ae216c42991530fe210340998411118e00541e08dc51b86220c6e4805b299e4ee20acc15700fe37440888dcb021e36fc079860f0196371c0158dcf1b6e17046e68159059e09920acc1cb085a12940378159106e220c00a840c82b3072c21684a51112198429d9011082103960658dc70056373c0888dcb021e36fc06e80db01c60cdc07241578196371c0158dcf01c605646dd817301b603740878111066e36fc6e580e582ae03920b9c0cb1b8e00ac6e781591b76185c03f8dd101c636dc038802d018205cc6df40c19b76032c03f8dd10056373c0718071005a063c07884bf0182372a0c7c02b1b9e09340658dc70c2e01fc6e88db705d60bc46de8dc3031e242a0f4c0cb1b8e01fc6e8802b1b9e038c6db8071005a05ce01882e502e60c4c6e580f11b920e5c0f484a5085a132c1e08dcd081a073c2e0883d0f7207da0acc07f28b23742065c0cb00fe37440ac84c901121072065c07f1ba21df46df802b1b9e190c6dd824d02b204446e58db7233e36cc2e380ca82b301fc6e8877d1b7e13240158dcf01c6) (ReplayFast.packedGroup 6 0x1abc07847e38d5a39cc26087e299cb33943f14f4f8b6e4b740ef920a9e8716cc2e94e2986da38a20d4c1a90ab53cbe520858918013cae50d873481a310442c886f326ce1b4c36b85012636100c1138ecd16962a6c1bb84f701a13c966df851a947b28f42c4858317fd28f651e85811469384e0c18e629c2304547104e0f9c263844247848d1c1d384680984951c21384e709902109224052791c5b30d721ce278fd3bb100e16cc9174f1da79e361a776c8071d113b7e99e80f124923a3276ec6df20ed3b666138ecf8a763042714c1490b2a1cfc0e285d920aa4cd2691c595031638a4691872725113b1e9a58b389d8309cc3474ea1a4be0afa326c64d26363a768aa8402918b1b4c36b88c48ce316543388d8702924cd42ec85d300c215946a64e958da2266251cca430a6e28e2748c4f703260c8c9944dc18b5a3702746c5931b7126e6372842c80e301c44dc4c8b80e2322a322c0710c891f2603887c8907f01c441f463b80e218ea11bc071046d3a2e03891409cff01c4a29403180e200c26d4c0711b5123ae03888ea9c5f01c47174e7580e251f260fc071183d398e03893f69c4301c49f5418780e2061a70dc07127710e1e03883869bfb01c49cb4df180e24cfa440c0711101379e038922c9ba301c47c44dc980e23a2a676c07119d936ae0388daa81e301c40784dc380e2419a01ec071007936fe038905e9b7b01c4831435f86be34226dcc73f0bb133967f98650996332c46044cdd80e21bcc20888ea941f0a1450782e90e69336e2f693e2996b3b343ae848ba112122a2cec6cf275e32ec2ce4cb1984e14dc6084b37821a13a259acb350a6e2cda393c36b0e4d309636a87310d152f6613a8bd9030102f605e87e700be01ca60dd3c1238108ce6e183d9046630749ac8c08981f0db489e49ab91360f662c58dbc8467370c7338dc31b7208cc6e480710dde163427f8519029644ac4d586d907d64cfa1afc07107b108ce6e1823306ab16346de42339b86163427f8c0f04660d7c60d8570846701c46e1912b181e26ac2c684ff1b721c74119857106aa1a3a119c0711b72370c2c68719031a0dac38e912b1b7e303c4d5814b09fe3fcc24087c9267e44e413d86d90d161cb4658866d03f62bfc1a1830d1992337466d8cb519ca334c19a824d0465306e0388dc32256303c4d58db909fe0d7c60d86d906ba068260dcdc306be1d3c3958e2486bf01c46e1912b1356052c27f8db909021f2499f827b0db20d7c3969426981f1c2c6128c1b0a76303a6e7c6ab283d37362d68f509b8b0e4435987349b7f36fc6e285ad1b8537163868dc51831372e34d8e389b931c2c6114dc59b7237146e3c341266537166dc83690e821c2c611869b1c72226a6dfcdb91b8637046dc838b25ba36fc44d4dc38e1a30626e0d3250d9e162ca094dbfa0a61d3a49cc6ab127136f62d68a9a9b771a743904db98e1e2e8a283c0712506388413885069b6f17b4355868b0e2a24e24eac35b03290dee089922680e30dec03883411e5d26b62148fbc930f0c6409a903e80e301c44c349a386de1d044a1495d9aca35541228d7e92a71a74345407180e2257249dc5910f3901c64a981351346275403888ad0fee37fc49d40718dce1be43298070934727544d18537135936d62148f489b6716347314da7848e3a726d1c4a50815367e2a684829b2715340be4d73817206ea6b3c69f1db92ef61bc8bbd17a135360df901903750dee6a6898680ef1c349fa407180ee01c41bd48bf863222fa6a6cd670cd635326b3d15f1a99358e1b9869f2715080e34a82029ab71cfc9b04d59a22619026a6c3431e5d352e0e781f09a9345ec6bc4d3d8d564b4a1b2c27b06c934de03293528e4f1a7413a8e2706c61b5439087271a1134b627f90649a4b1b641ae8e869a4716d49054d0f8dc61b9c54f4d0d8daa1b4436b864d258e3d62683c6890d1e0bac74347cd85d21f32583c66b07da1c0438a87171d810cfe903833e95ff17ac10286068ec30de46b3876111512bf657e8b070a6e2bfa67ac057011533c667881a3033e3932678c015033a37f2675c58b0b221422674ce15034a3cf2668cf550b8e416a666c05b089e022c1fec3c5089e0ff256ac85709b90396102805915aa0392662c08f012a379a65ec6d91977158c26193ae996714dc63e4ca986d60d7a653c2f91631328e251848f09ae469c0554c0d8126023c04a8e0a95ab499c6068ad499171f2428e4c0d8cce499a529ca530b71300e287805107c52fd60828f8297bf1cfc9f945078a0e141401e4bb597362fe41bc8bca95ab2b541028bad8bca51ba529c73f0e69291e5228a530a6e291a5b2c5370a822b3a58dca790d2a294256ac45b24b2499c22785fb1db12ae625484dc955b145484c4a9b8e7e174a547d02b139a182a541c181098a34224f3c58113cd29c6830934f193128963a893d7122d288e6878d23039634320ebc69d0be609cc34541d383a607440e581d71d9d074e51181c903a63a42511cd2d1cfd284e1b5827523d9274636f8587027643ca409c81314a2160c62449c1898a50624dcc09b24f526de0ef8359123d26ae2f885f30f9126661c5898d86d20d7a4b0c5bf0b7a3d4a072c0e5011525660a081ba8cfb1b4c33e8570929f14a4a1c490b921606ea48bc04301fa01ea486c30d1fd9242e82b81989213024c165883a920b)) (q (ReplayFast.packedGroup 6 0x14dc4268c550e25213629b858518710c461b8859327a606fc79f81671286377a176cb1515190076176801d01a2194c4268cb3003a0bb406883110ca621362c888f91c650c463238b7f05da179432983110632204c46c8537109a299a46cc6db159a225c38987ff25d24bdc10c8eb91605213629b8c551d6d204e1ec8c8e86231b6c3298b81143a2e645bc870b0d2a39b4188452b8e820e2c1d342ed98d2204c068906107da0bb462686530a5633747588c8e8a573214176c0d110264184a108b1711b10b4e5c985411701007600e82d305da14ac83c42ed90260b4e00e80d1148e0bb49a1801d05a61334068865307da3ac464786db162e33744528ae7143a2de45cc8b8d109a02948a34a4798d20b4c58b801d11b3034432983ed1d62323c66e8648803b2dfc00e449b9492291c2c483e38afa30aa188c9d120be0c4200ec2d301a2108409b801d196504de3859380803b224458b84cd0db622e445287131002213464d87ff06324ba462c945d009e2974a0a813718622c0c4d280a511b2086c24d83bf003a20d41f14a5794ae296c2c28a4e94af161c2c48c2e948f292452b8a4699bb1b6c38983190ffe40041944cb3a58a2d3252eca5d0a6e299a64dcb810a6e2e2232bc9eb0cae29da642cc9b15452f7e27084e31c4233742d98bdf1b851ade56d853b15a119268338b9285db1cfc2c880e30ca62a6c2d98dc30d6e4fcc17686490c961b4ca488f108b5b166454d452b8b5a14aa169c2d3190a0342634cb5b0a762d4a169c0d10ca64f3434f82d30c8f3e0c32b8cb318d10b4e37985e504c6191c68690f11b7a0b4a6c0d33116b5326e32b8b94990b1a7c5674c5598721a546404c1382de04840b64b8786322da25bfd03b1862162452e46498c961924a48937e95a70fbc03185208a9f36fc28d854f0f91078e0f281e30e6d29ee36b8ad289fb13f453d8def1d912dd6387870b154d1936371864c95c74b849918464957f2e3c2a08b7e93cf279c55f858313c10e1e1b48386956b4bb45394a17956a2dd42c48a16956b161c2c28a14947b31542c38c128c9b1b943738b8681a3034432a456b8af61604642437b8b160dea161c2c3057d147e37a889a86f71b342b540d181a24194071865306f6165434f93cd0a3e4f6c6fe437ba0ca194c06893cd01c6179488c8dbf0d3e4f6c8318be9147a418c06886530bca3ae410c82330db64d145b992e90ffe326c38940d18c9a41946c090631e5e0dec841906320ca194c55a905704661b6c45c880101a24d121bdd0631e5e420c83180e320ca194c1bd8ab50b22415c84386f308221cfc54d90050b660ecc2b98bdf01e20f5c2c882330db61764266811115c6059c28a936686f719343a3837b20ca421c0a4904c8c9b418c7678c1c86f72ad43a390650b22194c2f280e30de610446e0864d210e2a6c1f585b3216a191c35b87310bb20dec97283b4a10f16442f286531876148486b917f21f24e9255ad06321062bdc8319057147a2cec11986db0e261ffc97b8ab4a107418c5b9507d9f22399a831c65b20d936062f2859101c6194c8318d8727b6360428f86cf1bfa081498d5079a0f229442bd8a6ea0f316242be8c40a0d316b4834507596f2162450e506d8a7a2b42831c14920c64cd2834c9b7245d37061b487470de60e2c32f8dc1264a1cd4748c1e11d21419e29d8b88a0cb4b2460492c90cb62b32831c71d120241543ea505f8432417a5e4c70f0e162f2282fc3d71875416e9c983f4a0b31c2c5cc505798461a5c57b504d8a5e41549e950458b0a2de281dc5870b0a29425becb7d0af62dd2817c3eb1bf915ae36985ad0ad63732810c3731285267e4cf86630e65406ea1381a10d62120a80acacd0cae31a2809ce6306de0ed2808c84716c1403602f8063038940162f290f1078a4c6a626cc4d0cae513264dcc230d2a3002626cc9b0d2a3132800c2190c113ff65ee869915e131ee2c9874721b5319e34f88ee8aff15fc6338c648aff15fc63d4fed9b7e2fa27ebc58518813f4e2c589429f072b34631c53715a1315655e858913c5304e2c289e0962b195c58a4bb180762ec2304c6090c1a1b4c86a483f8d3e20fa5d8c039004e43e434f8bb082ff036c0bf46558caa2aec32b8c208cab196c32a8adc96cb2d947c14be98f9222ea28fc02307e6147c7e94ae395c62ccc46c8a028a3f194c9ed80e30c0a1b4c366851e97c315046094bb181c6194c4408da90c092ebe1f69312959f0fb47eb4ac7959e2ebc29d8ac6959f150429b8c750cae2b3a46ec23d273a2372563cc630cae2b1a5d7cc550cae2b0a55bcbaf0a762ec2531cbe90a6e2f8252cca6314b12ad655a853b156d0b0e97382c29faf194c9ed80e30c0a1b4c2f58c8a9fa7038c329860d0c0e0fcc6d44c5b8daa316c3034fc58b161c827e1c02301713efe90584c31f213eee19880b91d111a36a19868c9f3b05a40b6805725b13e4627f858d081a048c2b84a578af6295a7c4c4ff0db13e0e561853b158d3dfe1e293189eef453c03b8a569aef35dc28d451f8c8a147a7b1c4bb08053d7e0f380f09eb313e440f42a38d320a8a40fc57d103d3d5e39f8f431b8617627aac58b0bb2174c2d78dc29ea71cfc2c98e8d1e86370a7a8c36b28090e1e1c38c1e9ce720045a54a398e8e055a51bc13b207d0ee63a383b8846f35ac11b87848d5f28e451b46ad8d5a) (q (ReplayFast.packedGroup 6 0x4bdc3cf87ab019604dc5b086e7003a1be445687f7063240fc09a843513264bdc4f447aba82a2b2a3cfc6e70196007437c88ad0fee2d8409b8319207e04d421a899325ee1c3456b80cb16c20c6400e86e7026e40fc09a86f9115a1fdc9748c0b115e21243e7843513261eac2c68ba918e605c45178c9723360a543cf499396222c342a08b010b1a393c98647cf8db62bbc5f88a310a82160c5f18bdb278601dc0528bed0b1a36cc72783d7274e2f4a3afc09b012e42c21cdc6e70df222cc41388ab100222b440587f71fa20c6481f804f06f22f441cd875f0f9d1fa62c5879c826f1b9c00e86f9115a1fdc51580cb16c204dc4c98a5714b2505444b86e7003a1be445687f716c250546ff86db1c8a10d43f48b4f06d61cfc7e94a59819628ac53c4993826e1b9c00e86f9115a1fdc0658b611bfe04d44c98c810a7a308a09bc01d01962d8437386f9115a1fdc09b8a5914b6505444b4a5b819628ac52c8a730a82296a09bca2b0196007452c8a57026e10d252cc01d01962d847e882190dce1be445687f71bfe04d434f8a3714ab4c3464b4a3787da182c369851c945f299429d8a72945b31bc29d8c04945728ac3ccc6e7003a1be445680cb0fee2d0c3cc4a2b9456032c9654a2b9456032c635869f0dce007437c88b3104e22b440588af06e605245d78b611fa2086477e8c4f145a315429d8c96945b1b6c03b930d1786348c6434a2b81962fda514c7dd1ab9280e34a8f7694030c6451b498f962e10b2450c2191df9210e895898e8bc32cd42a1853d1691032e06586e7003a1784421801d108f1c2c5a68537167e1a542c2843490871be445686db14c6210c423914f140e14f45014847967e14f459948438df222b438586db07da3ac44238a010859178600e870b1b0217847638baf141628a22f0c545145d032e06586e7003a1be445687f70bc2210c34a8897282a2942421c01d0e162dfc21a45e1803a032c2f086e70df222b43fb8dff026a1c2c7338993108641e421a48438d2a315429e8c008bc31b9c37c88ad0fee37fc09a8fd104321b6c2f08a55229e50546148c2c8bc3399c2f080d107da393c28e871b2755178637386f9115e22b438586db0d2a453c03b8435037f160453540d181a2151429e8c3681a32fec29d8bfe81971b9c065801d0df222b43fb8dff026a1bd40df80d08403315c29e8c0881a31b9c00e86f9115a202c3858843162e302c21a80d104022bf48ab8ab684031b9c37c88ad0fee37fc09a8fd1009e0c64455880110161c2c36d8d871cce13c45d38fb711420de43f78bd1280e17843af811b0401210e00e90610dce1be4456880b1fa2086434f88b3104e0dcc77e87f71bfe04d418c88ab10021c2c6c393351cce17241f98aeb174e210c2164a29908e10d2504c847085928163ee84b7058d28065008a050af62822500d14f14b11a5e27c8c2a8197032c00e869718b924ae3798ab50db11a5e51580cb003a1a5c37386f9115a28a429e8b2b145a2ae45eb46978b220fb47278eb11e2204d40a586d30e161b9c37c88ad0fee24ac34b842d1bfe2cb4500492b87da084410c8221250a24ac2a74a29964e28a455c8bcc965b15f45964c5d96621b9c37c88ad0fee28cca0a8be49457032c00e86e70e1628ac62e842c96e30dcc34f938e94c7298c594c71906da19c2065cb2901961e6409a86e7003a1be4456850b0fee37fc6e14b29803a032c59487998dea06fe2c987991e7e06fc0dd87190ba617640f290190046056a594c6e7026a05248ad8b2894c7164c0a48e4f037e4cd479f83f326724f22065cb7114c62dc40654e33910208425b8cbaf16e131ce27f8c7324152d0e5a18b609ae71b9c385842c96971a5403b4aeb9b7e1b5c6b98271044e4b5c6544aa7a5d20074553875f25ee2baa553ca8b177a2a9a3afc6e725d21d7c1228b4a9bdf0be45854145829a05146d44dc3965614dc59446978d2e2bc262ec69517b930be617807718b936f634a8b789ae736fc138908e9a1b106c1e785188bbf03d42ef4ab98dbe453a283c73f1e850a4e1498506820f041c55c47618dc61d822fcc0f50bf1169e25385a6989b130c6264c1f820a307a55ac6d1156933e63a3852e93ab077c4ea4ce18b2651a25ecc36b17b13376335820a955b0f24556467d8e3619f2662c09119891f361ab87cc89330b3424c4c85894633e23c0c4b30f011ad607586b48bbf01342ef484f83aa213a634c103296d04ce0e781328b4f073c2d34c4d87a6535a014c1030051311e9e78f28987f1a748814c2b8dbe4bc260fc4a519c11d16387874497c31a6c9cd4b41a676307a575c37915d529662be8b4094ab29642a08a54918b1b3c4624b159f2212140768f071f7d2ad636b906928b52a4e36c92550a2a4fba31ec08f0c792a4600e843494db2a44536857b149d2a462be8589187d291e9768ab50b12311a47cc355177d23662c993d302463a22323c647262503462c28be0810f2a442bd8a92803b021c068801d175e4182043c01d010e03445c488d90a6e2e0246cc1491325213638a8719057d204e2bc8fd68c8f05243a3852f210a521a043c01d01a22ebc37a88f9003a164c06886db0686191c4098cb30632021c09a832b0ffe213440985e50ca630c446c857b07b2317a043c79902de3cfc043808904be35ca47cc01d01a2038c3a3852f062205245ef8646909b) (ReplayFast.packedGroup 6 0x521c479813515822a8c54b89eb151a37fc2c4829d093d26ae2c8816b17f601cc34d83ad290a4214a43813511224e0c449d03f22b60c6c5b4449b8a822d6a0dfc6f5093501de4578077115a1c2c8a781bf11251fa651d853d14c11b2e55f8545269519462d980f082d7032c0398a3d0d36390437a86cb0ca20fc40b587e9284e29cc3598b3f14e11fa606586f504de29c459f87e882d71b2c37a8a710dea28f406586510d36179c0398e41160a09cc440926506860fa422d845709a22b249c489ab0db204ac0b549ab825a05aa163c71f058d194636586f51356032c0398a3d0ca209ae61f806104d52afe5a8853d16711b2e51e80cb0bce446461f8bc3157e1b2a580c1e101e1194693286f50cda1a6c2f38650947b032c51e926514561b2a51ecbc30402032c03987e724ca2fec37a842108ae116c1a18a2b061a2fdc51e8bcd1a1e10b46698cc3195e33246508b0119c530b6589854515ed2c0614a802a95971a6c03985e7180e434c56586b3160209f45174bc38196499403986f517850d3e673834f063e2c7a10bca2b042d30a631790891c4930161388a7284ef09dc1c34bff8e8e3f125fdc65324ca00725fbd26500e6116c1868d749597509c712827d01de390a39dcacb15c10a0e39d828297e31aaca134bed9c822b0a5f1c0bb0bb12f7e11d905296bb260c6b082451af52c262f68ce49597329c5fc46cb8bce1a6c37986ab0d9633924b7c96f03252b1661c869916152b0e35986b101e12af63a088d9161239f23dfcac315962af43df8ac495232c5c5ae8a9105a52f6e61886991605194637986ab157e22c4844865097af40dc5074bc98e820e349f94ab7956e10b2548cbc915212afe35594671eba2afa5e9c25d17a311ac0d0492b95ce1a645bc438f8e821bcc34e86ab116224e439a84c3071e16e21bdc4ff06f624aa501c6ab140628ac72545d5996e2f7c2ea46cba84e389433394670d952e5e3338a02887307b421c4b8b97a22e2c3748b9697a31bac3768c7e975316445d44aff8d3608fc5158afe979b2a3434c8ac097870fb43364bbd82b6059a461c17511852ece3a08e1107692eae0768190974f194c3a5801c97331d0407580ed071e3c8a5becaf516312d3e1be8fca965b1cfc3558f5d1272356c1378b2c94cb1bcc34e85ed127232f445849f59ff629944fa4b49a60214425a1d2ad0d712cfe38c8f54966b1a3c34486b31f952c1680d83c7034122165828c33014a297a3a4c8850e920052599c3050bb12cb62d98394965741cc8838734964f0e547954b1190ee1cca39dc27d219a03ac07786b314a61cea584d3bb100e078439c4b01804e009435986b104fa120c3474af9832a077c0f0873695eb1a646284aef8b6e061223ec47d14af1ac434443e3987e0174135407f94ae292445688af07c50116022807e95d749548eb4ac98e5621dc3444a59890634ac52c4201a592080255fc5ed0d561bcc8388db70d160ecc9954ab78dc61b9c55f49c39a7e270c21d8db4956b3a4c94f8688955f2abc818842b20592abe212843720692a9e0c5858f0a0a12042b84a73a1860afa536c0390b1a12042064a598d621ce2527c2e11c1126a6052913a8887293c224843d08863652073c0e713522612214c5e319e610a4442801514b2067c71b4a6b9d263a947124a65887610bc7fb4a5b9bea37e47344a599c8e10a47244a4f949e10fc21b8db0949f3664222904894972b6c26a8ac0948f3fcc7f18e249457519c2099426932728ac6ae48a79a36264c4538d1c948b16444774a379ac210946af4617946e185430b901e946f3e9c3098fb09463409c80b84951c2928be0398e1b034128ae7d3842f1f55280e7f9862f1c4927ee6cb91e11b410bae175827c89fb08ac27e49f7a29644c41da428f9eb6380c1478f92935b26b44fb42a5854a314a4fbcd651abe108c6b049ad935a10ec2178fb8935b26b47e049f59af2108c6bd49e981fa07da4c9c43b08523afa4c2c0e722f9212621f84330f2209447be4813897a174a3e7d0031b150fe608983f88f331cbc1da462b8c561e647698d888f570ce47f192ae876319941d8479f89aa31423ccc9850846360a324c81326f115ae2b58c3d0aee31121f1ca0307c6291221ac4350b1215ec4fb443593ea15f457c439b89fe31cc1e38570826f15f42bd8a4a8197032c5cc839b019641140658b81019604dc53190750737032c00e88910e1636f42164297a6fa2df209bc6490197032c5b08319003a04dc373903f026a1be445782970db610d41cd879914ae399c536479994c61e647478bab0b0a2eca3ccc71126f630ba21acbdb0af616242c28bed14624f145f14137826e2c5c0658b61003a3f443cf821d0dce0c6481f8799086a1eac4f4813b15951eae0658b6106320074373903f026a399c647479f81962d8418c801d0dce04dc81f81350f320a5c4fd813b160216447278b090a7a2bd23ccc799052f0a5c065813716c21b9c00e86f9115a1fdc4598827115620044058aa70f3d0e6e37386f9115a1fdc97488b3104e202c5de839a8f3f2bbc97b8aae852f032c09b8c0b148e032c09b8b610dce007437c88af063240fc09a88ad10921fdc974821918161f3c3cf87ab0d320a5c00e8ac92336293a3d5c693162215045808a370a8a415a3cfc0cb026e2d84373801d0df20c6481f8135115a1fdc60584351326)))) (q (q (ReplayFast.packedGroup 6 0x21ae3698c4c9097337458348478b263b7a40fc0d5202506a62be81a890270efc64247ed86ae3092262c6b91436131426586cf21751fa61158c948f7f09d41fd92788f0b0e2c1b487618e820ed2348c6ab1ab50f8e13a8c3f04d60f8c01180271b661a4436a896f1c4d1a460c08a83090518b613a8bd91ad23d442628e128c1342140b185208bc3138ca6345aba2aa268228fc371227914365258aba899b1cfc7148670893f03ec651447f8b5611fc3a7449b902617621bdc70d0e1628b203fc6db0df201fc216434f93062d746a842d3a0fa399c75883c716290a762ca814d0389021e7e18086852f164c1b88fba81a34e2454740878b262364776401f810e007c14b80d1175e2dba14bc29d01a3034404382d281a3007c06880cb0b26319c04383d9052e007c06880cb1ad641645fd8b1718f60d3c21686e106f64fa47a943f187e20fa40c344358bce1332068c08705a62fec00f80870d36034434d801f04630db49c740d197022de44488b690b0a1c3c21693911255021e06880870462126c3738bfb191e10d224dc49b003e08c424f80ca886b10d4a26842c893f163c4d1449b803e08c404380d117f61b9c58b8c0b16ea10b421acadb0b022b02118c07324ca1bd4118808701a22d92043c49b010d051688c902e810f007c0688bfb07b20514065834f010d0dee3c28cf9097a1d1c2c98d7d09d228e408687311579021e5df80cb0f0a166458b86e714c61be421688ad010e21ac8ad850d0f7d05161ec801f0d364994039938f028a0db45318aca828b164c22b8db881a3007c0688435093e147c2f08bfb06f6359c985814507da1b9c37c88af0c1218b21bdc5950dce0dec4c38e4e86f71b9c1bd8c2c828b16541088145230918b636d8c9719122d2c62445e1886a03443738bfb130e399a28fc01f14c610d2266cc291a79127e37a843524ca01cc118c3ed046110d621a906109372dc400f4435899a126c24f84351521126e266801f093e032c21a859318f61d1c67c850709360802266c3d920c110d600f849f0196302c1a7cc7b086a0d3a24fc6f5003e127c06886e717f60dec57e449f8bce499451580731c821a6c2c98c7b06860c345fb8d750cda434c603805b210a1f744648e1b007a28bc06d85d91c4a0f2438c862d1a4a0702068c0d1003e0a745d786ca853b298c00f40d181a22fec14e449b8622138c0a08807058110d66b5859311ee3d5c9f482df1d290d3e2c987471afa23da14ec84716c10346068807307da1bd414e40d18dea03441a1926514561a6c00f834f169a150459e8b2f11462fdc5ac802f0ec22c8a1a7c69b003e4e4437a834324ca28ac5fb85e081a3007c34d80d1169a1d04a0440d1803e1a6c63d849a80ef2b9434c8b44803f007c64d801f16fe01dc5fd80d118d6225c6b940d18dce01dc5fd80d10df222b43fb8b1b282a4042068d2c5003e01dc5bf80d117f60d3a068c0d114f10d3e3738a00844f2c7421640d197f635ca03bc0d117f601cc00f8a17163e2e0493280770cce2e543718a1d02760f5c113889304d624aa113c8b50d224c3a0b5c13b22365052068c01f20c22fec37386f9115a202c3fb926500e601dc22b83f10d36390400f816b069e0c64068931f044e0dbc13588ef14e6224c12e87ed051a13441bb85b10b66398c888434f803e2dfc5fd86e70df222b4405926500ee199c03983f114561a6c0b58b5f152e2844115843506de09ac5398bff164a09745ab8175069d10d65a28a11017a2b9434c80a5195610b203bc077003e2dcc2a18b8087f3104435586f3116237347214077803e147c37a92650cda01cc00f90d3180e05ac3a3807704d60c94532407780ee2fec37386f9115a1fdc00f80d125ee089e581941513f90346566941513d501de2f0801f97f6007c06883ed00e6089c1fc8eb120ce01da113c6e7044e03441f68eb100e6007c5fd86f9115a1fdc24f84cd0dce1be445687f725ee2c5c21a8b0d0859127e37383ed1d6201cc5fd8a0b16c22d54504422781a20fb41fc8073003e2fec68786f9115a2a5c24f87f707da01cc5fd8227099b08443699410893f2a744ee8ab915410fe63338c3a844f1fdc3738b1713ce2a5c6ff842d026a1c34385822680ef1b6c5bb83f9172201dc37c40d1803e2dbc00f80d117f61b9c37c88ad0dea127c00f84cd0c13151476744cd94ea2ae414e8c96893f007c36540778d2a01da1fcc6e30dce2e3a1bdce3525ed0a769328231940619b2113cdb315ad007e5fd801f07da01cc7888eb1112241e43698c8f0422263a00fc59102d61d1c00f836f1285007e0b5801f07f2521200fcbfb053a05ac3a3859117c652143c384bd09d20444a438135093e26ac9c185990bca1bd400f860913661464758871d09e21b3c36b83b5080637041bb8731220e4b4c113823113fa2c3c40f8aec8463087467b832f10921fd47398b72803f2fec14e816b0e8e16445f194850f0e12f42748111290e04d424f89ab2706036c2668599269a14541eb8b170de60dec6e08e0920f223cc17391890462007c3fd88d11871127e4488aa322b62a5a118d1890ff6212c29e8a21093e08c427c881f1469127e5fe87e9093e2bca510cc171eb228fa479c8f317722ba45d28a21176e087468a48f38a7a2e845ce8231173d0a764d5816b0dea19b458b8787290a133425e84e90c12036c08883d70482) (q (ReplayFast.packedGroup 6 0x3d6c14383991f263f2c1038fa3068a0c540de8ee485ff1d9c3b98765106e02ac7d881111aba043470180411e5a044c7cc80f301b20bfc25a8fa704061a1c22b8fa50ea63eb457180a7223e17e4143863495c7066c0cf8ee502464772343c7670ee645cc6ae806908ca2b8c84086851f2624242fc8a2d033e159c772467fa5363b9231acf5b0c6a3e4a25acff3079a1d9c3b9876522f202ac7d881111aba3cb40868e0302263e6406c845115c627043378f93059617e4145819b033e09a477283451826064217fc1111aba043470181131f520bfc7d3820308a2112c1ee89bf1f490bfe3b2883701563ec40888d5d00d20434701808f1e5a044c7cc84ab287231a42928fad04c71cc47d141eb8eb63572055cb271f4a044c7cc82d102223574034810d1c0601040478f2d01e610fc6ab876501563eb425a81cf110502ae0798113022204347018f2d164e3e946ae8041087e355c0f5876b0f721d9c3b9917300d23e6406e80db01563b940cf81c90bbe17e405381ef1c623ea47c98287073212cc65d8fcb19be3e8c7d383570d0e19fc1e68263215a1812055c7670ee61d945938fa502263e6416881111aba01a40868e030082023c79680f305fe31a44418fa303963a7c09480ab09223ea42b3942f0332066c2fc835b1f2502ae05580a90516066c7f28f9285ff12cc2578fa7132a3ea20f5c76d0fe21d9c3b991731f320b446ae80691aea3d6c8de83c3223e0a5472984910336067c17f8fa91dca07ac0918e31253612d47d64b2782263e6416881111aba01a40868e030082023c79680f329223e9c25984331aae1d944418b2583963a7c08880d924992c8e79f8e9e963b1cf437792af1d561cd258dc85324452c5687c8cc70a11280650093cd0cd6301a586c21917f5294e6e8807114a52c2695b8b62960f4fc43fa90e322d2333c5e98ce687f72f641fd905296071a6436f885095fb09745e8855a95ef03f488e4af395462a5c56c8acd13d613e40b54aed943e04ec5c14abba04e3f1c812849f1c2921de2b3887694c712f47af4a4181263b0a4c4c19f1c29230e8068224904318c410146c1a4060ed2119cd1f0f45080e1018c27040208cc5208a63183a080c76c423384662cea1aac7130d8210b2119c203184e007c10c882106aa080c613819b003e08647978c010db626241198653003a2dcc34d92e927b6437c428869915ee4f3456587c9250244847338cb490433f445b94355840632c2135c02f04d601ca19fc31904560cfc97b420396760d545d182031b8e2f52101cb7304062bdc8af86530cca308455d843984561862101d15f06aa2e8c39e869f1b1a15d41b5843918122dcc18c86df0dde194c3328c2115762084a0a8a41227a00bc6008c19184613d410148218dd608ac1b587fb0fea221c400833b06ee1cd43df86a11042308a21ccb7306320d545d186ef0e7a457c55d86530cca308411586eb0c322bdc34f8ae906d6290471c86b5112a24ec1bb8439183922561b587bf1e55186697b82f91e150d565b986ef06aa0de44614355a2be199459d8355157630843778619100620143fb880b10464e848a28af704321a7c44a88c39d462f5244acc1d073a3bf40f6889486ab1bbc1aa8e9b17a90d565b98b3b068a1bbc55d945115da199457b8c211ac6276c52088c310060d543fb93f118112bb65b98b3b0dde4bdc10e82f928a21fec32986650fa241746104ae98e7a359a3dfc02f0f7d2b9600e8fd095af34ac84085ce9597088c110803c88e70824239449981fa020a0fec1fd093209147ba4abf8cca3ae2539c41314e50a5e1b5874107160a5c3df4abd87da01ca55cce9d21692a860a48b290fa90aee02f90191b5a0aec2e644e781b6139a54ec62f1fc528f6251848d216d0d661ac8f7a92f744dc41b8531096225ec8ea49c9808e01f47b480fd1e65267e95490a4930728f44c1899f048a2d742948d12933f35442948d109307260c128824b1391047e08f899e947b28f42948e991b4e345a548cf9505c646a2073c4431ec6039a547cad1151b37bc5f54a798d562c22539d0e707664aba536c849147a10946bc4a6581de48424fcc22b13f129864d08482949704442ec42ef888618c437e82ee947f0b8c8734a3d96ba3dba399c73d0dde1ccc59348c3948230845b98ba31186306251dc61d28b2439a51ac4bf142d1cce07685b3142d0ce619c8fe30e6528be25f92ae945b3e9c2588fac944309c499b4a1b9402279c7884a1796864aba3a4c7490bc6108c505ccf11dae33c46f48e3c94134ea49ce90e694071d2421285e2887710ec6d749fb8a320fac3e4443b93f610bc21d903c94031a7c2f582210c15279e36991191b7d23de85288f693bb16447f68dbf07d614624d9cd2d061622ea4d5c69b18f5187e2ee861e8ac7158c2dc49878a6a2b420a6c595029a34dc69a496f99321604628479f99321e7c61348f7a06e29ca477cde11f1922362c185770a76298215ac2b5003d0a76059829c8c5b026c44642978c5a284a0c3c8ef030d021e14b8087100d23ce092832491df09ec5a0441f9052107a09bc1371912160c53748d98072064a468cc710a76322245ac31b170d0cf66fb833c8d23153484445d59b9e2cb2245c6911d9a1d742ea838b091522c645a86bf0d8a40fa451c4ff14d90e6e2c6839a91271634639447d8be211f209bc577026d) (ReplayFast.packedGroup 6 0x3eac07980db008a357403489c9116e45cc701810b015a02c47cc8d25132a3e4c7d484a3121101160cd80011f4a3cb431a80ab1f5603cc08781091f32380c24a86ff008a1de43bd87f110ba1e947d887311f460e648fb40079f323cb47d183af243900061048d5d0212380c0878f99001e3cb425a863501563eac07980d90b8e012c0cd819f05963b947d48045123e128c24f834506ba000400391d91f25012e1048d5d0212380c0078f2d096a02ac7d584070f7a217406b804b078a0f1c7d38fa9091e307a06bc0ab1f563cb400784b5080e1ed43b985c7041235740848e03021e3e6407984cf0152035c24783c71f5112d60e681cb1f460bfe3e58e9e80970424701800f0da21b5c06a804b00923d6c72981250d51082603c820902d90b2e0d284de8413003c06c812b02b5035e00780db01aa0a1c14a828b1eb63e4c10480671be209f205ac54d0169011600786d50da21b5c06d82870516011205ad1ff1f5101166928f92801f02d41658e031e5a02ac7d5810b1f3203640228fa7001e3ec41688153249a3a7a007c0ab1f5601147d384a50596380c05a8d5d1e5a042c7cc800f0c6a035c6ab800304c601a46348b1a81af02ac7d580451f4e12941658e031e5a171c0858f990c6a1a1a022c2ff1f4a02d46ae82cb1c063cb40558fab0b8e042c7cc800f0c6a03741e290b5089a3ebc1ee80d70eda1dbc3f8885d118e041c02242ff816a35741658e031e5a02ac7d585c702163e64007863507ae02b44e4876f10ba041c51e8fb11f520f347f986630c5e11a2165cf2d016a3574020800f0c6a02ac7d585c71aae1d9c3b5876f0ee61ee442e86431dca12d47d282ff091e0b2a17fc63501563eac07980d9236a02a426b8e5309460bfa25ac0b51aba010431a8d570ede21743b3877301563eac2e3800f01b2125437f8a3d236a12d226fcae31ca502d6007863501563eac07980d90212380c79685c7016a3e9424a84df033606940cf8e531dca2b8c185841f9f521534251841f23fd137e0848e0301563eac05a8fa5092a3cb42e3863501e61bfc3bd83fd90ba137a05ac0b507fa3e9a05ac1091c063cb400780ab1f5616947d280b5091e3ea41e38d2b10ee1534772819f03921e9c3a8817d1ca62c9608e89c08f4f1e9c42e94aa816b02ac7d584a51e5a0424701800f0c6a307c42b885522a621143b991b51ca602d4004840b138f14a44e0c15d1d3d02d60848e031e5a46d472980f301b202a405a819b10f3067c2a6875986163b922d2cf2d0212380c0558fab092a307c42b9153106250f47b38e9f02ba394a19bcee505973a0c7d440b581e603648da80a90f2612d2056c1091aba3e9c31a80f3008e01f43b2876f22e621740558fab1e5a042c7cc84a500de18d407989c709ba3ea42dd823b1dca02440e48c6902b201167d187311f61003e0558fab1f5a16f47d6800f1f4e01147018f2d011e01bc0558fab0c6a2fd405a80ab1f56129c31a85a51aba043c7cc82cf05963e8c7c98b2510ae21548a988450ee602b47d483c1091e50e419b84770a623b942a68e9f06b60662056c0ab1f5603cc06d868510f20f0c7ad820719be08a4143835b0eb202b243cc49513820f1c7d245a5839e02ac7d584a70c6a03cc06e89a110ae21e426b848f092a3ea47d28e430a9a16924d0c635134102d67d880b51f32043c6ae8f2d0c6a02ac7d590ab10ae26868b9875a8f37153472140b5811e01bc0558fab0c6a0b445fa8f2c808b003c7d38fad016a3ea41e081091aba02ac7d58fad0c6a1e6c0228fa48f37011c51e848d10ae20c41f040459f520254796810b1f3201bc0558fab0c6a01147c981eb85962fd2022c10b021202ac7d580db03d601141568cdf0c022f82022cd5d1aea01147ad41eb81563eac253863501e63e6a05ac10b1f3202ac7d584a70c6a522c79681091aba02ac7d5863501e604cc0858f9901ba0b3c16882cb1f463ec47c98685090a1cb44d0400f9f5a003c05a8fa9079a07ac701810b0f3507ae7d6800f016a3ea41e681eb1aba043c3cdcf9905a20b2c7d889c11f2507ae0558fab094e18d40798f9b03d51d660cf8ee483d718d43ad40b581563eac2538635164e215c42a9173106221143b980b51f32042c08781eb1c0502d631a80ab1f560b3c16882cb1f463ec47c98b2f1c061e6c7d280b50eb20ff46ae479ba3fe1bfc2a685510336275477247598f361d62597c6350212357459780d71f5d2cbe7d8863501563eac05a8fa5008e1234596c3bf07c12c9e31a80ab1f5603cc26b848f1c06042ca458f98801f02ac7d58fad094e003c701810902163e645928d5d1e5a02ac7d5863501e604ce034885710a645cc099800300f92c9631a80ab29163eaa007c00f1e591a1e3b7885d2915003e04780ab1f563eb4253863501b61a1c414813300d200040078d5d021e3e645928fa9091e127c23c8287052a0a2c3378f5b19be3e4a592c0691aba02247f946878c6a02ac7d580f30eca214c26b8495091e3e947d48ff3089e52346ae463581563eac06e8421086e10ac7d291711f4d12d672982ff95c63ea2055c0f3021a04447018d5d008202ac7d882ff062a01f217fc0ab1f6204446ae82ff062b10fc22484331f4a3ebc05a8fa685ff3cb4592876b0f721d9c3b9876522da04446ae8f2d021a380c0898f9901e6036c17f8e53034a46f440481ef0bf2))) (q (ReplayFast.packedGroup 6 0x54c0e582c902f61ecc429915d29160e5c9148f9882f720dc89b840b00320552041c08302d904ce082875b0ece1dac3b987b91f6a190c19b40838242020c44c8fac81073eac17f8083033604cc74f815d1aba3cb42109431045a1ef2099c08303363eac17f842103b2149c0bd8d5d026644dc0aa8f2d000a0d9a0bdc08303363eac08e8fa505fe10842278fa707063cb2041c0831e5904ce2108101094e16f48e640839f5604747d282ff01063a7c210816d089e3e9c4bd94b081073eac2de82ff084205746ae90ab039e041442b8859026645cc3dc875b0106028c4f48e0305ee3d6c8ce8f98823b3eac17f8421023a3eb42de84a71e5a05ec74f815d1aba3da41bf876f033621741ab90b682f7129c2de85270b4e041443d887f10b21ef426b83af08290476796811d291e3a7a08ecfab0b8e041417f8421023a0d5c0bd8ee50246078494d841f032505ee08e817b1f56171c3218e0300020c0a0bdcfab023a0d5c17f85c7020a10841fe87bc823b072c7d585c701ae066c20387b70f6a454c89f91250ee650f437f8fa71c06131c0d78ee5023a44a40bd8d91247615342dc81e71f46479c1bc8be6875f066c1ab4383820a17044bd87b308290d5e000849506030c0c70142ff81ae48ec44d42cba5563b9213ec7972871038e464816c81af035c071816c84c7149c20b8fac81c7038c0008cf48287000421b84451f4a3574032808a81af035c7d58143088a08260ae8d5c8287035c7d580e302863e9c1318fad0b7a05247f9820884c7148c75890bc84133ea47d6874f182a4b0ca27414381ae3eac215820301c7035c7d580e304c63e9475882091f4e11844e38142841311546ae8f690ede21740d38a3d21123ea20a1c2631f4a038c21080d71f56142c0a18fa708aa35741048f688287098c7d2842101ae3eac2858383028620f2131c0e30842035c7d5850b000214541f3845b089a35747d382631c06361c18142638eb61dac3b787b910ba098c2928fad1e5a171c3218c1f1dca123c43b8fa884c71d6c104c76b0287219c0d3854681c7052421080d71f56142c00080e31f4e117c23384a5197e05747018f2d1d3e03ec2e3949710ca2b52071c0e30e121c1c104871726fd038e0a4814302963ebc07180d7026a0004664940307da36a43a58303211204dc41f801d162e383c5a38c5916f508260a480d71f56000465f844f1c0635740208e811f5a07d625385bd134d069e2e38f2c81af000406b8fa503ea069c8488fad1f4e10942928c1083eb035c7d2812f1f520efc2858001084205241818e03009a12441ef882d106a20dc3b7875b1aba114c0ae8fa7129e3a7a0f5c4531ab904be000810881af000406b8109897213aa06bc4e5084200043278fa70a163ea406b8fad097a13aa06bc3c107563cb205acf970a9102ae21980899f0e1d6a025c52918210116a488fa6801f03ec26c80a8800f125420c4001800e380c0848d5d02163e640008fad1e5a02ac7d58635008a3e4c00782ad1aea0c0424c404580d2024c0f5400f800e380c0848d5d00d2042c7cc80011f5a3cb40e780ab1f561704253800f0daa1b4436b80f301b6084c13e8d2506ae3b947d1809107323412003c0011f5a3cb40e780ab1f561704253863501e6011426b88590f7207c40258e531e5a001c06c819b033e1d62022c0ab1f5612540228fa4809702ac7d580011f5a3cb42e084a70c6a03cc02481a500963e9402293730151011600380ab1f5603742478e431f51001e2a68045000e3b940448e03015b067c79640898002003c2a6800724163b94022819b1e5a067472981251a8d001e022819b01563eac0008fad094e003c06c812f136e06447d1835d03b63e4c0038e030212042c6ae8f991e5a1eec2e083990f7227a2003c00f008a066c4db8fa3025e03640c8835d1f2600047d681db01563eac25380f3000e3e640878d5d00d22684a5a4007801e01140cd89b71f4600047d681db01563eac0798f2d0b82001ca6e4045808a3cb2025c49526e61bfa022c0011f5a073c0558fab0b8203cc0f8800780023eb40e780ab1f56170425386328003003c31a80ab1f5603cc79684b500023e940038d5d1392011c3b287670ed645b43b987b901123b9402286ff281607c470185bb021642fc7cc854d073205f47d1811d05fd01160008fa50c6a02ac0038d5d13921dbc42e876b0f72003c79684b51f5603cc0258e0302163e6402290bf0b76041c0fb8fb10732098a022c04b1c063cb40448ee5033a394c0078125000201147588d46811300047d286350156001c6ae89c90eca20a4022800f1f5603640978193253602d2025c0011f4a18d405580071aba27243b28829008a3cb40078fab01b2067c1658ee51f5204bc0c9854d23fd001e02280011e5a003c06c81091c06001c0cf81a51dca394c097819300ae3ac40a7400780023e940558fab0212380c24a810f1f3218d437f877b10ba1e947d88731021e011431a8089000d01160008fa5001e3cb425a863501563eac079819b008a043c0848f991c06125437f87770ef61ee442e87a51f621cc47d183990b8e07d2022c0451dca066c0008fa5001e3cb425a863501563eac0798d5d1392011c45b87650ed6502c701916d0f72042c0f88f990b760e6485f8fa30a9a1f2c0be811d1d3d01160cd80011f4a003c79684b50daa1b4436b86350156) (q (ReplayFast.packedGroup 6 0x16ec00092c31e5a3b940ae8d5d008e03f403e876b0f72190c180404b80823e94212808900020c0c701804b1f5212440568e9f02ba35742ef875b01561d9429288291f5a1e4c79681e510f102b60258fa90956000404483031c0601047d28491009a0ef4212852919aa20e441783e08097000404483031c060fdc00285bb015a3a7c294804b145a3cb406b8f011dc9035e40c8642815b01047d28425011205746ae875b0eca20dc3a98fad285e0472025c08900823e9421280050b7614a466a883d215e219c320854b1dca007c091902a808302240208fa7015a3eac3618e0301ae3ea40258d5d02a602aa025c0e300823e9c0568fab08b205740258e9e81c701047d380ad1f5610cc09940d7815a3eac0208fa7210a357421980ad1f5642146ae80890d86380c0208fa700ca1d6c3b2876b226e1ee443380d70a16053c09081231d3e3b94294864081af022400285bb292e151c74f85250242038c7d640ad80823e9c0448001094a10ac056885710a645cc1818e030eb635740ae8e9f1e5a14a40e5817a815b01047d394ab1e5901061e280411aba113c0ae8e9f04c602b47d58143182102b60208d5d078a41fa020c04129223eaa020c0d71c06010405683c5000a16ec084848f1f520274260908925c2269c00084a709523eb47d885af0d5a49f2084c4450eb61dbc42e876b0f7203d404480050b76135c25384a31f5a3ea4071d29b02123b92056c08900020c040908e9f02463b941e280050b76045c227844d089635747d78fab015a038a08bc1211d3e048c77281d1022e00142dd826302aa44fc3db8108831f3eac7d784bb2159035e00080890605028e04480050b760d5c7b491fb216d02260028e8d01463e940448e031e5a06bc77281c9000a066c2dd800101ae357402380fd03e21edc8b9807d08423f6c38240d78002035c25d845309d1035e7d380a31f4a0ef403780891c063cb40d78ee5039202440db805d0336001400080b901ae05e41598fe70b9a3d6c7c98fad00a607fc3a98839164a1d3206bc2870b7600047cc810303e21edc8a987c10ea63eb415d84bd0b9a3d6c27482b100a611747c9895503fe087a051c0891c063cb40d78ee50392066c00280a32922035c099d0851ab9035e7d385bb01fa07c43db87b922e6035c0fc8f5a81af415482782ad05763e647c98a2d0f75028e0448e031e5a06bc77281c9033600142dd8fab020a07c43de885d01463e9c25280d71326137206bcfab01463e9c2528f2d000a16ec0cd81050856063a051c00101464f946ae40a38112380c79681af1dca072400285bb03363eac08281f10f6e45cc03c80d70932028c7ad82610c020f7206bc4451f550226002819b0b7602247d280d71aba3cb40d38fab088a03d43ad81330ed63eb43dc8d4a834f069c7728f2d01ae35740448fa5000a026407a819b0b760004a488fa708661d6c3b3876b0ee61ee40f89431039a3eb47d184bd0c7636ac7c985f91f31069e79680d71aba027c00285930b7600040b8864303821edc38c91730eb610844ff852e81c7074402080f5088e020c3ad848f0eca1dbc7d4916d10ba36442a68e430942137206bcf2d01c63eac00280891f4a035c0cd85bb09a204bc7d3842b094a063e4e081cb082a14a40bd87b2825f113c29140e381123e94000845902ba038a044c08901af03dc796408981123a7c06b8209023b3b9400285bb087e1d6c3b587b90213190c79640d79646022604485291f4e0014026819b0b76042405480d70eed04260a8849509223eac7d494ad02d902260028237009a066c084883d0eee022437f80a91f4e3eac2488fa92112153408e8ee503a2063a08ec4bb033600044ca8fad1e5a0dfc0f584e88213066c00285bb01af1ee420a8f2c81130ef4212804d0b7650f4207840b28723eac30780cf09663ea47d88f2d099e0a1c3be8f99051632947c940838eb603d42d04005810604bc0448083000a057408482ff08ca12ec06b8ea71c05035e002815d02120bfc6ae8fa51f520efc21080f5092232e2044c00502ba35740848fa51f520efc04182ff084211447d384ab01ae380c3ad849101121d9429288291f5a11dc25e81e50751035e7d482ff010611447d384ab02123e94000800502ba35740238069012a108404b80d7033606bc7968ee501fa355c1bf81c90eca3eb444184bd03ca0b2407840d780ba035c90280059f52020c17f842100023a7c002845108ba3e9c6ae8529023a022418040059f5204247d282ff0842001402e805700c6380c6ae8971137d001674f808305fe00142948fa708a605b2002ce9f1f5204247d2808305fe10840d384531f4e50e441c883d0ee642bc3208ee5000a066c0d78f2d1c06013407b9194800b0bfc210808308a63e9ca1c883d215e04247d28f2d0396055400281d90922483c70141d985fe1084a1c8839105e04245968fa4834f3a7c7d481091f4a0bfc21080d71aba011c08e80810eca44dc32082ca81033574040875b07ba25c48ce8e02823b04247d2804705fe10840cd85df1c0606bc7968ee51ab2355a084c083000204247d482ff0106112c7d384591aba108408e86c31c0602240a9c52502a5047617f80831e5a112c7d38fa908b23574210819b023a054e7408fac823b149413e943081073eac0d3811d1f4a3eac17f84211e5a0414041844f02ba3e9c74f8529094a) (ReplayFast.packedGroup 6 0x2d43a94089800a394c0608fa50986027c77280831c0602240138055090635742a6843f0f863cb2044c0c11f4a020c7018001016e066c79680051ca6027c772811b1f161e340e483531f5602240f281168183027c0418e03000a000481c888f04be32fa056c11b033a46840de409f8106380c00080ad1f5a027c0cd86392535027e04f8fab015a3eb426185671c863e940028e5301823a7c08c8f8b0f1220dca1e814e818302b47d680831c0650bc0609394818b20c442b8c1e8183020c7018055015a3eb42b381990252130c0f0809d0002377c8b380bb95860d7a056c09f1f5616f40568f2d039e04140f887bd10ba00b485540ad8106380c235809f1f56028c0cd920e814735740808066813f020c701846b0002027c7d680a30336483c6ae806701fa3cb2051c0a30ad200040418e03013e3eb40568185241e1b0c7968d5d06fe3e92056c0a30ac2001473380010106380c04f8fad097211ac7298e8b015a483c05b80bb0d864b9c6ae80670046009c7d2801f01fe0644242850f14be3e641b5869d211a401a056c0a30002020c701809f1f5a12e404e846b03123cb40e780ad090a03046ae80fd00cd030633782c900aa377c01e828704de07ec0eb8f9304ce4e3409340ad8b7e001472983bb078e0f347d28fa70a1e109429280c4814700040418e03013e3eb425c80051ca6390c84484831f4a3e9c1dd8f2d0a1e10941d5409f813a159c0f08877090e00e401385f1100e02e45618d08810700147298001013e012479680f7034a020c0038fad01463b942b381e121023a2c7d2850f015a3a7c6fb85bb047502b62b3942f03320db43ea817e81473cb40418fad000a394c0d280070236072408b81e501121e347c5811d1f4a1ed484091251b2502263db8142810711ac04180051ca603dc0e781a50b7e001c0f881210f6e3e948a987530211020e6ae80f500cd01f69708ff3089611443a540679f5200147298d5d0086019c0fa8faa80cf000425c806709d501ee21f820280cf00147298d5d0086019c03d8765106e44dc43a94411d3e01f47d287531f4e42242a68f3f1dca2894796407d8b763574840854d0b3202740028e53008600040608d271f5e112c7d38a2d0a4a1e042d18fb103b61e2c7d140679aba000403380c11a4e0f744b8844b04c23e9c70180ad01123b92033c0051ca6010c7d2843f00fa1d9441b87531f4e4b841e68f6b0e95003e1438f5b052a3e6404f828f05be00041874007800a394c00381191d3e046c0514007800e3eac0028e530092020c1e3802d001e35743ad88bd0ece443409f850b02a6054403383f50c02119a0a9cfab000e020c016800f1aba22f414392e102a2019c2fd81531f320a2c8e38f9282a71a6c00093e082a30a1c04f800102a23f84147400f800e00049f2800e81530f1c8d19088801f3eac7d3800701060f1c0078f2c805b10ac0168fa68107001c7d580fb000a394c02480011f52123c05487750f1a04fc0418d5d02a610844644153800e001472980491f563ea424780831aba03ec054877b10ba128c00084d70a6626049f28fa681071114041401989aa080a003cfab1f4a10dc7d58fa5000a394c37f87750f1a03ec2878f8b0032001a007c4a5000a394c024842b001e123c7d480fb0b8e52ac42c87b903e2190c0e78ee510ee3eb20a8cd5d1eb63e646ba91f2823b0014729819d023604747c58d5d02423e920a1c0011d1612e40028e530f4206f40a18f991bce0b8c1a34143800a394c08d81c90f4205f42a680011d16049c7d88143029f42247d341438392024403784b302b1049e17282f11f32038c7d14121878e016c22c91be823b001472981c9080e3eac07e943106923eb47d2943721023e9c2a684330f85045e0028168821352b47d340e38206492a056c5bb1e5a023c258806f000a394c00081cf01ee069488e81f105921edc745913f03ba3a7c29893b48113001472985bb034602060028e53023612c4292884f0a9a42047d280538ea64d747c5404b891e0fd40308e02808f001472981e503c23a7c7968ee5033a1052020cf6923f628f2002c005011201047d280531d3e04840238fab06ae04740ae8d5d021202b2023c04b1f4e01047d28089000a12ec08b80e30b22146436786d70a0252cc2018f6b1aba1084023808081c7014c74f812100823e940ae8d5d087e038a091cf111081045e0008089000a0c0c701876b0f72014c74f85bb1e5a190c051cf3f1dc9014e0258fa700823e9404480050b76000408b8039024a049c0918ee50286014c6ae804701463eac0a780810ed61ee41818f2d0c86380a0a7c4bb08a242b2051c0531aba045c0258fa700823e9405184a906663ec2029c1170286048c7728005008200e401b804b1f4e3e940448f2d029e3eac2688357020a054422a8faf0666198c7d8860f175a493c7ad885700a644fc418888b07ca190429b865c82a3012c7d3800509a2131c40a414f822e00e4025907f1f4d050e09381250072012c7d380411f4a108421b843d031d045e0a8804b1f4e01040448005022e357402b814f0b22146436786d72966047639f9482822f01e40b640e381121d6c056cd471c0502ae0238d56809701047d28089000a16ec212804b0a16164428c812701563a7c294949710c620dc89b897b287219047d6867f1f5102ae002804b00823ac47d284250112))))) (q (q (q (ReplayFast.packedGroup 6 0x380c0058fab039e00b47d480010782019c7d285251b4620f43dc807d080d019e0168fa90782002c0078fab0b820414256848d09ae215c02291531b4501562488794801f0014729802d1f52002c0078fa500aa3b9479f811680ab046c0ce85511f16465c3a840458a4a002a007c00b039e0014729800f00d63a7c02293fd227e42bc3db876b00aa0b2406181ef072e42146ae8067122d0116298804480d742140358ee500e201560168fa900aa42146ae80690842003c00584ad039e025457b85bb09c901c609481dd0132001400082c901e212fc7d882d105ba0b5c7cc8fa31f260a441ad8fe506e2006c485406b9aba03f40028e5300d2003c0168fa9001612b40e780950aa228943a8912d22da1e0c3d982c903de0e5c033c2f705223e6202ac00f0016073c0028e530b7e04cc023c043002f355c8ba92a0801f0014729819b034a1b0c701400b805a3ea47d6800b0956128c7d38fab001e50dc7d2400f9f5a00b47d4800b09563e9c2518fab095e3ec400780051ca6005c6ae80431aae1dac3dc8767105e1d948bc80cf0942000428783bf07be1244237846d1c061f0c04b8ee503c201c407880311f26049c7cc819b1e9a4b9c7ad40179f5a00b47d4800b09563e9c2518fab08a6045c0f283a11529003e21085231f4a10f400b400b9f5a002c00780831f55003e0078fb100160c546ae8047210a3e92023c00f1f62002c2108425087a3e9c00bca9d1f5d002e0078fb100ce3e8c0e68fad005a3ea404a80051ca600040058d5d008603f46ab80810ece1dac16782d50ee61ee47cc8071002e011c0f08e030b8e3b941538fab033a0d2482a8fa48017003c7d880671f463eb40028001013e002c02a82d5011201c2005cfad005a3ea40028e5300d6002c0378e9f1f4e028c7d5812f1f4a143c24680a8814701bc7d380051ca650dc2298a951f4a3cd4287897e813f3eb4002810501ee040c7d58e031f32025c018808983ca05a202ac00f1f62019c7d181cd005a3ea404a8001238a220c3b987b3002e380c02a9239039a00b47d4809511061ecc41d8831223a038c20385bb1f323eac269845901123e9200bc1cd000a394c0d280071012038c0f782871f320e5c3be400f80ce3e8c0e6802d1f5202540028e5305ba005c7d2809f1c06012407b8007001e04cc040c0690145003e00b8fa51f5a10840078d5d08660202007c09f1c06001c0028e5301ee005c7d280671f460b740e68fad005a3ea404a94371f4e01bc21891c51f5e1dcc3e2800f1011027e7d68001013e108404189f31f55027e0338fa305ba07340168fa9012a0014729809f1aba01a402180fd014744046ab409f802e3e940338fa305ba3eb4000812f1f4e01bc04f8fab097a1164274409f839a00b47d48095000204142e3911d00fb066c65f401780ce3e8c16e81cd005a3ea404a80051ca60f5c287807d1aba005c035800b00de3a7c7d380a31c06027c054848d241e3eac99a845312fd02a60168fa9077e0014729805107be20b441988290f1e11dc09f854d033606749618ee4814712440694017805a3ea404a80671f46073416e807d1aba00147298017013e380c07b84911eda471204fc4210fb9005e0168fa9012a019c7d181cd05ba01f46ae83d7002e041407b81031f56380c7cc8055243e05e47d78089105a20dc2138fa708a61f4c3064089805a3ea41df80051806394a00bc02d1f5202540e682dd00fa35741df80051ca6143c028883b238a332c3c6883122b21ecc1ef84911c0601549078ddf03360a1c0718f8b1f32005c7f3897d1f2501f6034843f01fa44040554067800a05bc0028e5300fa3e942878fad005a3ea400080671f6217146768e0301321244069811b1dc9019e03e8fad03ce000403384bd1ba200048288f9305ae00b47d486731f4a3ebc21e80891f4e114c1014089884e184c97f407d80ce04cc033807d0866011203ec0fd000a394c0218fad03ce000403384bd1ba23e4c6ab87670ee601f470181a5014e17e41438f9905c60f6a03ec767221a1d948bc917301fa0014729804300d2079c00084bd1ba23e4c1bb802d1f52025c82a86c319da298c6d5828703363ec42a982c91f3225f452082691e9a005c0e491ac80cf00147298fab0b8e019c6ae8043134d019e0038e031f56171c0828fad005a3ea40028e53010601f47d380671f4a1234062809e80cf3eac0008fad000e380c04b8ced1f62020c08285c700fa3e9c0168fa9078202247d7845b00cd027e2468f66811302247a34067800e019a044d15310ae52aa03ec001012e33b47d881e7005a3ea4263807d01e2374416482e31f263e64083885b102621f47d286a5078a113c4ef4083884210dc2158fa50103148c7d3407d805a00042e281e71ba2154a033c7dd1c05014e7f38f92800f001472981a5000d00b600280831c06019c02a802d00a63e9422780a880a7014c0cd802d079a130404f8ee501123eb40ea80051ca6046c7c5878922da367c0be40538106380c0338055000202da016c0831c06019c02a8001016e02247d68fa70a4a28b403380051ca6027c772811b0336014c7d281211f5600b42de8c11109e116c2a68faf1cbe185c32584d118e9019e0448fad013e3b940418e0308d600046ae8067014603fc7d58f99097201f41308fa7086602d40cd9231010102d629280051ca61b0c00f8fa50a1e) (q (ReplayFast.packedGroup 6 0x12f4608808701aa13a2043d4850b22141c2b98f9d0c12521c0a5808700762772043d4850b22141c2b98f9d0c12521c0a58787097a1d1c37a84171fda021c1da872f071a1cc400f90a521fa1454462866d1309021e3a38d7c8087055409b83d9191e021c29b88970085021e37a8169010e007462b8a67027622fc5c44087840205542c9873f0bb2408409b801d162e021c04c8021126206946a6408782aa007c7a98087019504be083806a810f164c39f85d909c6174c2d890210a0e0f6409790f900c622740a7808682ab418400f821902aa14ec5c98ae516b505560f28137003a05545c28d7318ed05560f28137003a1514608940306f6055411341e583ca14ec62a41e5803a2d6c5c981051fa1066628185011596007a0aac199003d04de09b83d90c92055409b93131652007c301893a82ab41e41ec813782aa04dc2a2853b111a0794608413782aa04dc2bf801d1cce04d40f28b5b117e2dba0f2d4030afd05562bf93c50afe07942ba801d03d229546c3814909e21b3c36986d70a02140c2908b5b02aa007c5658601019a302c98d8bc51fea15aa0f4cbaf0afd07962c085770a764f1461a41dd8c5e105c95741d985ca28fa0ebcb69178e13f451341d5848a353a0e6c1cd09464a620e6cf4909563d2a0e4c7911a9106f618c92251bfd069e1b98dba834b04d445841a3a1be22bc9748b0d0df106762c99020830b061457041998432041a0c7c5391096080a08cc1e502ce1274290851d0e3e29ea040c08104060614570884b023102060408adb0a722b420c2c0810d6d04665668ad1010214cc56d4081952e2b4408c808115c2032c34d8aa30a6e2b3400f82191fa22b3c29e820282031d0408040719c8201c20bfc3ed143505f61b9829c82431d1c090417b87b23c7a09ec579027905e62f28abe82db15e49e8416b8c9a2e2a0b4c06b16c505660ef835882ab210c2bf41539d2223020a8c5eb042d053e07082768287116c502413f94b21222099c6cd159104be3a38310825310d43ae41278b0e05aa090c0d9103d02065688a970e862a8c094817101022b342c885070b52049c2c88a9b0b322a8c37683d915b213e48af83190dbe046c4f5857d0e1a1fd4871882b0aaa11ac332890f0b221bbc0908aa90e86046c4f58add0bba2b7c42581a10e4e080c19c827b080227745f1814b0bc504a61ec8ad909f22a5c08d89eb0afa2a8c0948acd15e650543fa87fd21c61ebc2ad87a309222b02094c4f90e8616442838a9b0b5216642ab886d21be049e6ff813509da1aea090c11b13d60f6456c857d15460464558817506f21fbc40690df152e4fc45668ad10b2213e42d6881c8237046c2c9873f02422b3427d85b30ae605240b44121823648ec6318ae0823704641a1873f023619c456693630241046e08c834326c6046c36b8d87159a04864c3820282370db408c834327fe16c42d9890f15a21bbc39f8593265a3d5c4238203029214d456641198232046c3238acc823304641a0909282332b8408c906d0405046654b811b159a1e1ca4284bd0b2204644f5890f09c62b0400f858904322b4c2a7803b040e0e1c3a28aa882372b446318ae10682431c29a81168233046c08c411d88d649cc3fa411b8e8e164c2c8858b13d62b34a258adf15b22f3404b8101155104666338bcc822f19ac1014109861a3fba083c6db06a9041610c801e8207179c0c091211cfd04061b7838b0f7d018635586f30016018207fd2f713462c6207ec4f7063901c6038826a81ef087412d931e81eb0ed4179825881c70e9c262873881a70fb45d340cfa7824972062d2af146a1342061c7430dde52241d2403380660084790822481831cdc3e586d8816b4efc30340ab82763972054cf0913123cf2051caed1641027e2f4860a812f05d4583408987124522041cb1f04562a5a040c53500fb4d8c10140618e821aac5e489390de60182038c5e7030208841119121090200f2035ccb316a601ac29d8b5a80d701ac448938328022ebc1f694030d261a6c83c8ba716aa10b2035c06b16be1b8c5a28b570e1a15ec49f938307da286c5d38077085901ae75883ed270501a634d83f90e95019e115800080c3179434d8bf119b63aa48388e871f961fac462405394d21004521402da44200b2025c69d14ad011636f81e8808700744dc40419fa22b9a016c741061e38849c2400f84821bcc704400b8e8249b2003c96119a100060008f2c800b0d6c9d940018002002c0e7800f1f56001c08285c11c0601047d28cbf033607c43db80450016003c7d585c1020a001c70180411f4a00040298cbf0336018405c8067012e16640168fa9000a394c1e2804b0a1616543a7825f00d23a7c6fb8043145101a60cc81291be237f45658a2080a7003c0038e0300ce014c0348a2880a7002c0078fab0b8204140168fa9095a073c04a84db00823e94033806b008a3dfc7d882d100a63e62022c00f1f563e9c215802d1f520f048a9800f1f5601146d1406b801e002c7d585c1020a00b47d48857212d014e00780071c0601047d2806105ae014a020c067001e001c701800b1f5617040168fa9008228a2033c00b001e3eac2e08105005a3ea425680051ca610840338fa500a20efc24684d710ae20c4a14406780ce3e9c210800f000e380c0058fab0b82073c0028e530002113c6ae807d008d019e210800f000e) (ReplayFast.packedGroup 6 0x158c7424013800a08ec96e92ad03be0e52002c73d000600140098017036606d40ef872105423c742bf40178026000c002873d0dde024404a80931dea2cac8668e8505d2009400b92af0d1a0a842bf80b909fe42fa00bc0950122024c77a8003002643341038ee1042a41c4774873d0dde2cac00287310cf63c6c60d8ed51dfe09142df89068027000c002873d0dde024404a809321ce004c77a8f0d20e22cac175867b21b23ba41038c1b1dc23b5477f8245073223d2009d2dd0006001439e81b3036a159439082a11b0e15fa002c73d0dde025404780931c163314595800525ba439c2b2867b21b2341a002c73d0dde023c04a80931c162cac66290cd1d0a084c1408e231d5a047c8dd8e1d061a375c2988e0d151a240a001c095011e024c0018013000a005c0148e0b198a4b7495792ad2776056401b81311ff20a12014d347002e004c00180290dba1bbc96e815914c100a600280130d7a4abc00bc0050026000c048808f0126005c0f081e7198a377435e90e6802f004c002800326d21bbc66288071ef6159401b86d90b72023c04a80931c1603bc26584c708f6005c4e540058006023c04a80290126382c1388275198a00140c1801326e100a6009802f208e4c4c2bf8029132d005e3b4823d1c09004e00183730b1e004c0c581c080270dcc009857f0e7a0a8489e40138b1e000c1b984ff0dde1cf47a78dbb17ae1b74606823b0749000e1b98091012a024c00b873d0006004c2c7913d1b760ac4150893d1dea15fc3aa934707363bdc9448ef1026a124c13b89668027000c00b8373050e024404a8ae90d3e28040098eb50bce237405d82ad00e64994335814309ca39dc55a8d3100863c64774802b1dc102ee50080130bce1a7c048809303422c143aa90890c0a3bc477b8ef30cd602ce211820280271cf43778091012a024c9a48a0f1de9000e39e8017016202cc1b98287017e004c00180c9011a024404a80930176031c9a48ef5055a0a9c77081791dfe090c7748245043e1f046a940c7816202cc1b9858f031a303c14982b10b6a0d8c1c880f08177389c13a832306c60e4c05d404792c649fc49440178e7a005a014c091012a024c4e789bb0d2a1a9a00bc1af036a0dcc0d387210562005c014857f054100a62908e67208d005e04a80931e6e0a842bf85c31cce26442bd89b48023066c13380bf0022031c0488095012616ec3a18593002e0dcc9c58029056206c477a81af1cb63cdc08d85d90842011c0f88d710f6e11643c68f8b1fbd06c6a358074805351ac2c980290dba30340db8c0d0e864d7c24385ce80eb0f649a440298b262a6c0478095036233141b9938b055e38041548e0d050e1d0c79c8e17198a078404780950b2616ec0cd829d1c0a37ec24d85d9005201d412881111a010a762dd819b012a023c12280291bf506c61b9859303820dcca3581b103164d7c2438627053906c6a3581b1036f159c9ff41b1a59e4b6c403401784ce005a08dc5930e8651a424d8b36802f33840d8811b09c6164c3a185bb0336174c16081b7035e005c22e81630e11005e21080170ace1a6c9af40178006031c04a808f1bf6005c68041b789c60b0438e87d51bbe49bc01185930e86174c0f08bbc8363046c2c98743271633842e981b70362078479d816708ba457a0dbc5930e86174c1b690f5056606dc6ef926f004622640b342b39396024404780931bba33148388ca51bb637b430d86151bca11446f5411b823624f2147c7ef1249046e08d938b05420acc147938b0d3649d44cb857b13750ace08d938b05421d0c2dd819b017e000c0488671056649fc18d880d21be201415a894712e6266c37683790ec60cf46ff42b5840614d44d742b392d216144b3411b8e860db433882b3023625a44b2853512d50ace04880951232245493f880f10e2333c1ec891a8237024404990eb043a046a14ed38b05420a3e4d28585132d0a2e97e8cce84fb333c43487a284ef38ac93f426f812202546678bcf133509a62c1858111ad099e4a589d684c725d41ec897682fb140c27f8501046e05f401e426191424ba212fc14d1be1096e5a088d906c508de01d869d0be608da12cc09b044908de1398224845b00f46f88ed0844f0ca40b442258d16381c34742179aca171c69c41ad97f232640d68a7c829f053c101420989ca2082100c5f50db107fe2df88ee83f307e420b41fb889a105a0fcc4c70cc619a484f41f58e1a1a5a0f7c6e90dda2a7a0f5c377037907a603694988107020c5af41e59cb210dc72a41a58bda18bc8448688829f03a487d8442826f14d4101412f946e10fc2198fb88133026482084331b350266212843f1b49022620d841d00761012043c4850819010e6988f19085e3c52016c13702aa010c065802d010e02242c889a2811323e4372801d131d021e021815501961e1c3a3859106d20eb404380eb011207841c482b50f8d021e0aa80430196521432380870b221824a438099075a0c2c3c282b50cbd02662c883ad1d62180c00f408781964ccc043804302aa032c1b783b9056a24ea043c04302aa032c3c39485001a3a046e490850e3a3c4435d86d302961a8c302402d803e032c016804302aa0da447c8137003a086462a812e805b010c0aa85910f3a141c0658787290a12f43a3801d010e138c00f89b11c420ed4731802d0bfe082a043c787290a))) (q (ReplayFast.packedGroup 6 0x1b8436686d10d9e02045cd8c8304560c64023834300ce1874a33926b24ce003ca2c823f1952254c42680eb01de1ce401b803b176a2f2c64f948102b649f419d8f031faa1774757900b100614b47e440478dde29f45cd83190de63274040822b0dc2023c1bb838b0e5e0cec0de8bcb1006011c95b87f7193203fc2c680a2811f0dbc3a086ef0de632745cd80810456320c366808d192613e44d1869f017e326404780b90432327c97485dd03ea1fd205fca7d0b222c246368dff024e1fec1eb87d10c0a182c32980be818f1bbc3a08a7d01022e6c58c821d25ee0ed462887fb05e60edc4d440bf843203d205cc6ef07f629f45e580a38dde16ec0518219011d028e8a287f521c6324ca0b8c82811b028c04680b8817718c42308202811b1bcc04687410d9e055c2c78aef060e36ec73185b501c502e61ec86ef0e82028c53886d10b1a38e46dd82d3076a0aa44c640a387b21d0405190611b96055203bcab712563f4403b40a38dde1d04051818501721a8439c869b1c4a157439040b98de61bbc64e83d902d22e6c6418b1925ee1fec44385ef0406500c53840a38de61bbc3708c9d16c62c640c28b9b1906327c11592f7067e1c2c2ee87fb0fea221c61584f30a5a31b431194030cb24a0204ad2e901460cba043d0f9198e021a049c8b5044d02468a28b6700ce2a92047c6ef0de61b344d1869f0c163ae433683ed0b2d02368f5870280e312f458040478f0e4ada021c1950326008c12d402b87160dc43a0829704ea49e47a880b106c60784561402987fe1024608401784d608641948011862e001603883268007000c002808111221be432d8ba704060fb44d28537135d001645687f7127a257c001810525d1000e1338979000600a449040038102000c10e893c80070be400b89d700060244047809305361f843f290df0f5e335c02187a300560cbc4ab8947026a004473380048087005c17c808f01260a6c3f287af19ae1f7c87189d70006024404a8b5b0e860f6449b8047199e06ac046892e80570c64047809305f208741174029800602540148043005602e447188e71196237c36f859b179e13e4436887321be204493f88d3119e235c974907b04320f8c47640b993ae00ac021802904ce02e405d89b512ea335c0f687ad0f521ebc86f9169104a49fc4b689511bfe0e7409a837725ba4dc48af90bf023102ee13389790086275c4e2857d0122025466b81ed0f521ebc871882526aa156205cc091012a023c49b892916b624cc0f684f9035100ae02180290006099c0488095011e00ac49b892911962d6c49784f503da06a2015c02b008600a413380b9133a31944b9826f10d2335a05cc091011e1e8c05c87ad12a2437ca0a40b981220254047827c8057010c001802a808f24dc2be88ca8087010c014800320f1010e4eb873d0052000c04880950542010c2c88d8d1536166402388730ab224dc4b6808d04ed011e150804313ae1cf42c88d8d0052000c13380910f62204402380b924fe0a3a05cc091011e234c04681aa8087024404a80430f5a1ea486f90e3017200a400188e3126e267409d8dff12a1010e001804311e102e6667855b09f2266a021c9a50122023c021408d826a0012021c7a3127900a6046802913ae000c1ec873d124e2d6c1b580b9008624ba046c02913ae000c1338091011e023405d873d017e031c4b1836b017225cc3d1813b0fb1031e04680bf0b060a844eb873d017600a4048809519ae07b43d687af21be20946ff9415073a04d41bb92dd1cce25a46c6855f0aba3b5205fc3d901760234048808f017e1ff43d787a318ca4c4494881aa817f0f646ff94152622319205dc3d912ae275c39e808d0052160c15080bb0b1a36344a040bb928e14cc4a6408d8052275c00188d307b21cf41b588e7011a02e671c82690541023600183d90057239c01588da805300a400b402b8a66237a014c02b00520f645ad931104ed00a60158091011e0f645ad802918c900ae0158091011e335ca2a87a922d249fc49240438a6624ca015c54d0006099c048808f04c623542c1892924fe203c3d787a303564c444b94029846649fa00bc00311e100463a189c4800b1644a4186bb11761b0c84085d309ee3312001c9d704ce004400b89bb000a1cf40018091012a1c340158577054205cc04686df0086244c4a28029128d02363868091012a2444496892f0d320a2a021c0050e7a000c0158577054205cc38680431232262c34c804511fd010e36f873d005615dc3868091012a333c436887121be229449092f70d3223ea015c091012a24744ab8b5b132215ec150817318ca333c43690df25ee241a014c69925a9005e002818b0006302c553836d011a1bbc39e913d0cfa0a842bf84ff04be3e22009c6f125750016001809101261bbc39e80050026005c95780291df23b2c36e809101261d5477b85c1138900a63428b2a802f004c00280030dde005c01490e70086024c0488eef0dba19e43408c1b00563b2a021c5ab263900ae775839912f100a60098003000a005c014873103ce4d1c37785b90b1e0f5443586d90126024477d915507663b8c33a89cb28ca186c7794029800a000c00980170e6221ac04980911df61b74014868b0e3a0a842bf814d09ce02e2014c091012617b42f989cb28ca3bcc30d93a91dc5005e9a3873d0dde2cac34290e703ce) (q (ReplayFast.packedGroup 6 0x8841c7807f20c206641f686d911e6147203fcb6f0d9619547e840778fba1f4c6f1405592b23dec9c3404b8d6211f4588804a800f001c5d3801f04321b84015801c800f003400f80070612071c0308b050059001e006836f0e820ed400686cd000e1cb44a9802c800f1d04006802b0de6007c003865306de097410c83b506ee02e40aa806a800f003434f802b0d9a1bcc00f806106fa448c1b781ab0d120ab41108103134651b496890811cfe120c06e800712b2165c105808b029d001e006869f00561d0436686f3003e01841be912306de06ac34492d128da268c09f8377111e420412e821913aa359c05c8ac7000d00ae006838b23d600ac016401d9c6a024a006c00d00c21d0400f801d005a1a6c2f38b350b3a16ac85282832035011e663899f162a028200ec741001a007c00e8047181637141c5932500c2055c85f830e808f007c00e800d0e820e2c39a932523d60da403081532196197c86886d706461a6c4a485971cea43e4645401d801a1d041c58735264a0da403080550b66054c86590d10dae0c8c44e82b9177900363a086d1003e064400683690716432c03f86c10046011a006c19100ee1b8436686cf00c200340d48025004e04145f4801c8353007c3668061005a1a6c87c91c70449064600f80770de601841b889ab0b264e3c02a900d1732064493782b711d21cbc51c4105803e01843a08fcb277a081c175838d0d36061a03fd1c71331007680d8bbf2036041400e807e81271bd4049407780ee06a20d5c72d0ec101de03b86d10e820da41c590cb003e331c360804680ef01dc0d4c01f005a01845a790f9203501de0d4801f04321d04016869b281215fc37986d100c21bd48658bdf17c205ac210807d0e1a01da0d4c01f005a1a6c36680610337194c5d380b5238e2c120c8c1c112b607120c6c73709961cd20c3c1330e7104862088bc9071614ac8f581210ca1060e73183090b6623aa049c09300d505ae515866d0de629e2030c3d900c24182043cff91c49018600f808700c2180475840878b1a1d044a486031d6101862c689a30e82007c0b580610b1a13fc87c8cc7010e2eac44940618e82007c0b594030b1a268c98383d909ca13fc3a58061114629ac98a8cc7238e509c395920b0322036446480e9040505ae27f851f0c063d920aecd2f033e33fa0accb2104562a620aac6f502d61be44558801115a1fdc8a2853b18fa2a948748b6682631a7c2f3912104ea068441f88e0823f4bdc79891ae82331c3472b40c58dde1cf495780c5074a04645f6411b86da061a08cc10d1425038e3dc80e2820f10cc10141058d26089458b41038446007a07fc1070d7e1b148b240f5a1a6301c192400380064472071c0030f0503260018882817f000c8c540b996b61d5c5e240b38b62294a051c57d22d2438c0ba8afd19cd02164f389fb0a3500c60188e2e809b2b645c6808517de0d041d8804d1919021604280a318bd02a632c843881472d5c5c6873d0dde457c9388653191a2b64375822b0c322c3c051871f01522f040598a6f0d6a04ec0f58894816701f46b1853f191102a634f89db100620143fb880b10460982051c69f204236345378bc102760de40de4085971a26f45ab873d0dde01f42108ea317de457c9388ad90ca6323451d86eb04561864587869f18e21eac2008539191216446c68bc106f206f47d9813509ce2a4445d8ba90d7623241a78503159501f6042807d19250216042820301460da40548c710a6e317c49d869b005901561c58741033a0152054c01f04322e345ab8c890152150462f40a981a63f42051c8d1003e31c401685370d36179c62f8a45290a2cd487c8384810b02145ab8bc117de080c46888910e7e028c00f8219228a1d143ff86491166034c37c40a3937a31045e08699161e05fc0ce8c5f14de04ec29b834d1719021604282030196390400f821916ae2c3c5c68c4106323f4434c80d3174e317c32483d7160a1504482813b04f232247a98a6e810b007c11082190196040c5d38b571fa22e32015c38b00560fea033c667091501561b489ab1472164c1528e3f1185013651d8066807f0db49c540218b56120a004c7dd1c2a008406c80dd01e6044408790271fe2028c042805502ba00fc79e8eb30b8e3854026819b01520c2c7f9854d204a128c247800910aa425a004c8450ee611dc00487f2809b072c267804d22e2405a02ac021010a028c79e810f02221f74732805519d2385473288090eee1ee481385c7080e073c81485231fe6405c21b8aba814740740108111204e023e215820280ab3fc470a803f850e0a541a591c71ef1008604588c900ae405c732808f2052008480e83bd0a1e10941d58f3c8043023c814808b00ae00fc46492570fba008480b8e650a1e385479e8ce9039e16fc3ca84cf00aa28c400f8287204a422425d94471b662212010c08b004e008485a408f8116009c04784172039023e464901700e3109410140218116015c3ee81bb033603bc04580571cca232480b8021004a1f7470a808f203a028c8138071097240a4812849101661dd48da8f3c8167454c3a940a3919202cc80b408f8006128407790171c2a130426484c709764094814902714620efc07d86ff0ee220a423c866f1fb20a141ad900f03b607a4a338000811b3ae4719866c808f064c11a808c801f1b7c37986ef193a) (ReplayFast.packedGroup 6 0x2ce10194690b2218c48698817177901a601181d912960c4a011c6ef00460af40718069153602be1ec85b3016501a601180e30e86292c3a19271015e138c4a580db0c5a008c07182bd07b21bbc3a1869f1b1a1ccc58e868300e601a407a90d315d502be08a802380461c6c38f82bf0c5a03fca4f80af020616c426840af8c5a008c07f949f0e36164438f82bf0b26483c07483d90dde036c05781050212439c09192c302b600dc095812d1fd209fa091c62d0046164c2c8920f01d203fc057810502cd04260848166820b48ec8af920f0dde351c0928104821348ec8af86ef0f960416335820305320bba081c0f11ba24dba07fc593241e1bbc08683050b9648bc957878b02cd03a63a19270816f43d4101841122be0f6437786310c5e0694314863721ce23143e686d880471d0c0ce862d153616cc2d880e901b61d0c59985b3241e02dc0118bbc81d303c4086946881cf04bc1a78a6d109210940ea40e38e360b1a065d2af0b621eac0ee863722e2231409140c783ce0f640ca83910ba102e695785b121ce079c1ec86ef0d363894a138dd109ce1fb453040b587b2013203ec3430e760422004c011000f007c003802d0406418c03e86f5001219b430080e51d6204a203ec6f50171001e00380cb00fa139400f80b50c020fac2fd8603040603a455a80c70fc645c2063d0b50c7e1304712407d803e02d430083eb0bf6180c06386f5000e032c071847f068642d403e40b5818e007c10180b50b22146475886cf0da61b5c28080e70bfe00b4071ce41044a081c4ee40c7803e0fcc03186bb016b139400386f50406032c1a180b50e9502e60038342816b18ac055cb97148d025697b808080fb080c03e8007012a1bd41a18008812b418c101407d8f9e10c42248d84809b01346498081171a007c5ab82191fa2196c03e409386862432048c03b04f6406a034c23700d101fe1b587be80d316440424053807e302a023c32106c900468308011008e1cfc2c981a70059011e01683d9001e014c2f38047003d014e01680110d3608c200ed3050aad0046035801d003e086400883d90db6014c29b854300fa1c3404986e70129014e016801d003e086400883d90db62f6c03f86530dee01a4559842100fa1c3442881a3170100761ec81be80230074008806a803b007400f82191fa201aa025c22b14190076016869d001e179c06880070dea1cfc1a185d5003e39041ec8653174e195c0988b0515f20ab41c04011800e00b42ea801f043200443ff88b3172a1bd445481848023451419783290022206a007c6ef02d2014c025873f01220674007869b0462007c3668b350b26086400e83d90a862b5c03e8ba70af23f44050c92b01fd0246029801f0432012c003800f003a0f6437792b50de61b843688a492592108403e870d0a6e31f404a8237000a08fc1a180910ffe22cc4548ad0812b007c10c809303462b1442840939256274450c40538dde012c1ec8c43001e1a6c3798c9d003a1cfc3668aff0126291c336874b24ca02d41eb8b050432471c0ce80950ffa217c5a4813b15da1abc02984ef13d9024e007869b00960f64049807324ca0fa422b813309a1024e02583d9084201f4377800f0d361cfc3688093271e0284396872b015600141b0927908e2471c0638f3f00b20d0c0b240ab8096003c377801d17961a6c9c786ef012e29f2050c04b001e1a6c9c782190e7e0f64a138e2504ba028439c837713aa086437786f3193a1b8405580b90fea025205cc80122d20a3405c40ab8dde003c00e86d1000a432c2388a7d06860c3439d80aa81732aac8748b6a814311ac025800f0d364e3c00e86ef0b3204f443690df0129024e34d873f07b2024ca1382ab214643e40c340938e3e39043598f56801f00b402583d90dde1bcc64e8c91193e1774377804b07b205a43798c9d18c22e6c61587f5001e2c6497b8ae0801f1bbc0b4873f033a003a043c4010c3d00763778c6d003e086400380cb0d36007402586ef07b21b340cd816900ff3f445c0401d8de61b8403f80070196018400f8219202a007203fc6ef18d9019e2c981a680c31b343688cef0e5a3422025c6ef14e100ae38690ec801b05a45e5889f14f9001e006801f04421d041b7806100ce27dc09480670bca1bcc03f86d9001a268c3a0804b000e007c0158bc9224601dc208806122ce1644111905b04420dbc4fb819d0d3e16ec1cb840304064c9c4628183076a378c16193ad0e624a340798e97114e10ec4d689f51386072c1d182cd01c607da03fc00d13461d040258007003e00ac0338bc9224601dc2c886f3033a179434f80d108e6059a033c00d000e1bd4025866d00c2268c2c8802b00ce1a7c0168e3b0bce1d2c4708b0501ea021a033c741001a1bd4025866d003e0dbc03083b50612071c0168b050e95012e016804b00fe003400380671c820404030842100fa268c00f82190b221d040ce836f0efe134497384e11c420ed40e3901b007221040cb8aff010201ac04981d70fea29740518097259901fe72085e7001a001c00f836f0d3e1d042d885b30b9a398c5d983b5055a1cc44a9404b9c82001c006801f04461d041b7807f09a216c42d98e630f32012a03fc6a308b21d2a025ce41000e003408085e706de1a7c03087410096060c0108e25076a1cc42684007800e00ac0068061005a179c720801f0432)))) (q (q (ReplayFast.packedGroup 6 0x2fe2029c00718a1012e0038c4a8093001c53e4043800e327a020c007193100fe0038bca8077001c50f4039800e297a01ac00718d900b600393e68047001c5cd401f800e2c62008c1890099002627f804c800f00240038baf0021001e004802d000e390400f817f0021007e035802d000e008c00880d3006a22b43fb801700d6007c10c8023006a22b43fb9145177614ec5e240358c9a1be2003c06b010200d410e8011000e034c1f68eb11fa241e405040358046007c10c82ed008100c636c8a8303024ebc1b5818104ea3462011c009005a1a6ca008010804313fc28086d30d3a09640be401d8d3a0afc06782c480071bbc3a1801d004600e41e483cb0086421400185930b22172c4e680c102cd000e8af801d0086115c101802120aa4214011803b00ea00d437793930072000c4a583d90e8616ec283849b02b600c40b3803f099a26cc27480db225e02041a78983151a0b9c21989ef1a52035c67d403f939a17f401f4043804600e403a894b003a527c0ad83d919c2064c8af80210e86520c4e687e702ce116c10192710086287404089fd14ee28cc0548a108087282c21585e2804701d400e874326c6008c670949f29060fd402d80b2804700748af86ef008616cc011815b11fa04ac10040238046010c00e915f004242149b1894b0dde059c02493ef099a0dd42fe85cc80930f6455684bf27de13a406a93210f91010e00e908526c6252c3778743245e030c27d839321a64fbc5de4023a6c64abc2d990e700ea0074001915f2476252c01083d90dde1d0c10180e91476008c021859319c251dc82a82fd017217d42fe805300aa2cac0ad804919ee10cc1a78080809301244c18b0a80932a1c29a8a848087008400e90e7255e16cc011915f12961bbc3a18049003a4abc01185cb07ea016c02140498bea17f4068872109da0dd41a888fd0db1010e95785b300ea02ca011c01d255e16cc873915f1296008437787430b2213342d485f50bfa1c841ba8351152613b200ed15f0cd60f640268023129600848af804321ce00743be8203153a072454784f90006104c07386a126d6194c386874324e201cc0f786b901c2012453f8a8115162a2436f8319010d008e02586ef0e86008a025c203008648ec17e8003003a1d0c04080e724e228ea024c01d0392000c3778049021a03fc54d80af0096017c03b828908663df203bc4331fb9017e21f804b80be012c14484251add017e6a782891ad901260e4804900be353c14a8cfc80bf012c14a842519fd012e2128d50809310fc2198f7d052a3862021c01d22be527c2688ce1017601dc54e803901962ef200ed15f0dde1d0c00e8455004749c419c401da2be007422e81110e8627fc2e58a2f09d10076001894b00420c3400e802300be080a011d4690e3e164c2c884d100920f6401185b10042377c91d949f0dde058c2f0809114a6031c021401d8e8651a42ba85930b2213442cc804907b2008c01b80211202377c91d8003009a1c3493893630c16282410181630bb6029c048817100964c1400e886d01062c2c3308ae68097020410e8082804700dc0108743013249c49b18a09040627f40538023043a012c50e4099a2be000c02f811680932404001809f009102468af8a03022d01268af866b07b251a42c885092476527c6f985930e3e00846ef89010406058c50180490045017e02f8f81084a3e1202fc42b086e3df2024d15f0406008403c80030ca6252c377874324e201cc30586d50bd640cc50480a7144e27f40248a1d063e08ac07b8a0c8047278c29a89e48007457c01086ef198e43e4300800300ea02ec15c8ceb28d1000e011802122be4d8c101894b061a18042ff874324e243e466383d90dde1f140bb81c9000624ec2e6938b245e52240c9847121fe10a409780810093012417c8a32809327e44f84003a2be1f14010894b061a4d8c101860121f21d0c93881770392008c2ff8cc71ba60f64377871f153616cc2d8815b090613a406d9023025e012496086b90132059c32290990b762a840c98003010101268af80210bee17fc1ec8b35012222740b34023a2be008430093630e8649c402f87dd0f5649bc05d400384963fac16d8e971446008c02480bf000621f490a815c809312bc2598d9c804734ec6a182fb1a8100860108049255e172c3a1869f1b1a4d8c2d890e71296139c27440218092008c1ec86ef0e8612fc05685cb24e24d8c34f89431b1a0aac05b8021034102de25f923f0d7102b63a1804924761bbc91782fd129649c49b194890189012603a804880ef1d0c0fc40758e8649c49b187aa80930124011915f00d3180405d405184960202024c0232476457c14383d90dde1d0c2dd80e50f8a51a42688901293e164c2c8920f133e49c49b185f70c020ce410187d324ae01dc068816101b603cc0248345112a284c07e873100ea1d240348051085610dc7a08ebb1e1e3864943880880a3029c028806d1e26412c8218f451d7a074416d84af0005014621280510a1e3c5c0568f48809303cc06d894b126a2c7427382290e922abc0e98069143a0124053c0a71f7a10947e040a7885610dc7dc404980da0b6402483351baa10dc6ec406983ca296c50a89e104562932024c049014e133c3b881cd0191008e01180690216044c08780dd01b2457c746946912021c7c162866b120202cc3d59171016d) (q (ReplayFast.packedGroup 6 0x2c2eb8110802302dc022803a801f0014003800f012a003402f836d008602d404081690af61c2c36f8b03043a229486f832920de21c4364831720d5003e002830d003e05a404080490dbe0874151803125d63302005cbc901720f6c67c400585e61e140414001800200fc0218005005e05a405b870b000e00f2002c005008604d40178169016e1b7c3858007114a21c4029800b021211d4086400b86d61a7c49d40058086001c01781690e16008a000c005007e1a7400081690dbe02dc030870d000e1c4c3ff800a800b00fc72085e7000a06046e79121064203840464007800e02d4020807d0125001e0088693000e021c1b9938f14e1001e00787fd10be1ebc3fa8011006a13d40298087005a02640b487110d26012405080a30a2200fc03a8497020202a4003879c801f004401a800f010e00b40b480170e7e019c024800b012e00fa00bca71002300b404381690d26004400b803f063605d40248077271e012c194821900fe01ca025c5e700d61a4c3fa90e3021a11ac34782730095005e2f3818106d6005c235893b021e1fd2008c05b09f200b42f3808702d21c4404d80110302047400b409b810e1a4c2ca83730f3a2ebc04d4011807e016c27c802d02d2012407d8169007e0c6c02d8087005a1a4c113832b043204d40399265157a02ac04d83f9002203f404f409b81ee0102049c03501230024063851900ff016c02083ed01ed01f6299805a80bf00340178c0a80ab041c7a4404f9a8a023c6a040478ebe033410682391d41008e05b80230142316201ecc59004500e601c8cff01fe387a01cc08f020e340a00dc01b1e2e03fc697401b811e006a018c0a5061a020c018401d810e014c36f801f014e0074040830d01061a6c10e8745007e000402480bd014a00c665682a2803b020400f821d00a61a6c00e803f0002008c02492f70ff60edc4d482f30f09007600f821d014e021c3a240118d3e00441b5893a802301ac0298049007e02d40ba88bb016a164434f86cf0da6279c281817b153632ec78a84751d82010a006c69b0001002e2f3803125c609aa003c007010e00b40b4800b04ea00fc0068a71018a012404b8034801b021c016800b04ea00fc12e81690e36031c00680108037041c6994011a4ca2af40b5400d800e086487581750091002e0168087000e1c7c38d942703421ac4359800d0016031c49d86910f3600448f6920f251a02ea008d229200e02ea006c5e70039002e38d802d0bce001c00794270d661ac45f881a100d6021c38b8223001600fc018807f00fa37c43f683930cda0384078877f01e9002e0438219001e00b40d0846b02d2001c2ba871f0e2e1c6c1a2800b01a61cdc2738a910585002e8a287f521c60d14007800b0b321cdc1bb800c801704f42ac81750071001e2c9859514e10006017836d271e302c00080cf0192011c390800700160274198801080170324067836d01d2039c394941c800f032c07080e6800300bc043870d01264ad41b6938f0afe00f4003801b0e261ffc005802f181611ac36a868f0486026c00786d712460c8418b809f0686316c000866d015a0fc498b401b805e0db49c78c0b08d61b543478785005e0db49c78c0b06ba0c8c005801a800f02443c2802f06da4e3c60593771ee200f423580930e1a15fc95a87130ffe02c41b083771c4a1cc456180f300460104003859f003e017c02a803502d2014c6ff92e904ca013c09c821b05ea2332058c36d271e01041b68093256a4e3c2bf870d114a21c40b8910500b50246017830d26ee0db4049800f271e1d041c5804d2649006e62d801b0cda06ec0a3827b013622048d58072807b0db49c780930afe1c3495a81128023046c01e87290021002e017836d271e302c78294490016024495c875c812b00bc00f4093805e007c017808700460db49c7802f1816024c0b486df0082046486f809481270db42e48595019e00240738047029a03846fe404d831a0ea2025c9e7012500be026802f0086014c1b6869f271e012c0b4802d06da4e3c08b404d82d200bc021802d06da033c0648943009a035406b87290e4a1c8c8db836306c2097413686d7062e1b5407880e7016211ac970934d03863b6c1088135013e086419685dd0ced013606480cf06da03a4008804d013a1b4c1e98114822f11d43858edd0219045634f822d159634dc30540e9819e03240744113a0ee0432046cacb01190446007873481f7028c3fa40f981f603e473040eb8e7a4b749b58f2b01d60ea2087d0e3021b01045e7805a82130024063851a809715dc2bd804a820b10c41014103887a080a07fc445040503f6200820281ef14e410140f58a9a165a026c56d009903a62b7804c81cf15c402640e18902013206bc5b7009903562da804c81a7157402640cf83160132065c505009903262c7804c818f163402640c58b160132061c66903b902fe11080be8173048405c40c1878a07ea05fc15124c902e60058dc0812705147b2400b8d561bcc00540918cce13940488083012502de0298589009102ce0f6811e815f037c773937080fb39040984007800e01f2056c00702b10036003800c8153001c0d640a7800e25ba050c0071611027e0038c9c8133001c57a4091800e1e7a043c00716f9020e003873a80ef001c4724075800e4272035c00713b1017e00389d280b7001c6414055800e) (ReplayFast.packedGroup 6 0x1dc03585f50c0200cc020801f001614541f587210db20c5c03d832b178a1fd44008b93192a276c01b404181924084020898318f100ce0098035002a058c02d800d00d201941eb803100ae0174632816d10c21ffc14c83170065017600685f527121804032800b029214541f587210db201ec02e8325002240dc06c806d1f4101ee6f8835100f501de034801321f501a601a8013002a058c02d800d0176011c034403180fa00c400993568063004c01a801502c6016c006800b00ee00c405d4077806a005400981630c0201dc6aa8f2703fe041c2918f8480ef005428a801301ee00f401a80570102058c03f8083020e094403b8fff0c6e0222041cd451afe09141cc8d651d8a363a03fc0150a2a004c07b803d029200d402b808102be058c1798a4f00ee34846a2821703da28645038dff066a1f6a03bc107048e3ccc7e085bf01823f32018c5190062140403b407d80264d6a019c32b16b500769ad8c788027020400a80130065004600e8010800303ac000407b815e000203cc1d9000101de061800080eb000400e8a7280e700747fe406f942e0002036c01d236501ae51d800080d31eac0004067803a0e92031d36b000101869b1800080bf439c000405d803a0dd202dc73d000101663a1800080af1bf400040538dde0002028c01d17c9013600e8bdc809700741894049803a0e52023c6650001010e00e8b6c80830074186403f803a2bc201bc01d17e500ce000866b109600dc01f820522fe039434f8db11762463c019403f803a000401d8db11aaa094c6bf82e1061a49749e68179111100ee0b18034806f00043358035006e00ec0b18d54806f000400e866b006a00dc1868040806f000401b80350cd600fc020c1631b6235941268d7e807f00d40b18048806f000401a884b0cd6058c420902b1b623594126846908ce35fc2fd80410df64e22009c01d0002005403c8029006e00fc0408043008e01244258a65205611a423386110bf60ccc0094049803a426c1108141110211a2023c03b1ec2093c7c74043803a0c3401f404180020074532909e807f010401b8f9f005200fc80440378052010400a80430002007403c926b22961bc401b820f0e021c5438c830d008e11a2021c001201201e404082551ee608148bf8bb110961a7c019c033053e010c231404180a2003c02080810002095c128866b1f1d010e202927c8083005404082f304ae010401986011f9d00ce000820522fe1a7c2fd92670de203449c4837300662202020c07908d200a63358000802b00049b18014804f457c0004015806a010473c80431cde041c685802702c238b472681cb0fba005425b8e6100de012472c82cd0c02394412281fd005218f2024c001093a036c33282408087009c87d801d008239e401380431a1618dc72c917114ca01447304043893a03748b84027800200d40208e791cd601c4737807b1a1606e472c80431cc20b343ee801501f201b437e80270116058472680db01ba38b40e5804908820f441e783cd1ce2296c0258e7b0c5e1ae40c0931500e5012e66584af0ee21f5c1e1828705723942024ce6b00f6342c04580dd00e242d47374027808639840208e791cd601ec68587dd002a01c473781b91cb2009c02c8e5103e607f2021c01d1cd6010473c807b1a1601c47379297004e299485a40418082040c735404180860104730801d14ca45c2021c1051cdd01060818e6b0102095c6668d0a807f093c040403d803a2faa01dc03500763f3c12a81631ac900ee01a8249048e058c6d84035a4760002012c01d00160dac34f875f010a0094110836b180900c600590fb1a19000e000800316b6063c5a9402f803a2cc2016c00126c6315c003802b81ee3192011c08f069d007e2fa80d0803b252c000400b8002002c8af4011874a013494983a88017000442580010e361c7c00e894b0ebe165400f80110016145c300814302dd007e38d86d30a0614042898acb0c15007632987170b22007c00e8b5b004300040408b13172649c43f48618803b007c2ca80210b2213942ca80c70e1a15d400e80f71615007600080810032252c18682f90d32336400e80f714cd00860408a51168a2de40598afa803f00042c8894b17d603dc5f9401d83da1c4c413839f01ee2a3a005c0010e2e1c6c38f800b0022252c3af851707d600743688df111ee1c0419286010256050c0b3401d800200448af80010dfa0802008cf110022005e000884b09c90046000923b0002147428c871702c602ec00792710f55003e4258000801700044a580271aee1c6c38b871f001643741f7851d00ae018c02e80e3058a0b7c1488a6524fa02ea005c0011aee164438f871b004e252c1f9851d00ae018c02e800b01c60b1485a82df2421003600087010de2053a005c0650411001e0018000800b01a40a74001800a16ec5388001000a16ec0484001800a16ec0b48001014e001c387831b214e04d436f88b921c6014c02d810d282e11d40248043003a29c40109374800b016c0298041016a15ec0b486df00021c3c00387f9000a007c0b4800127420202002c0410e7e067402080b509f2014c2bd800102d21b7c003804902ea21bc0508591153616640154001800200fc0298081001e002c002800702d20034386870b016a0074021400d803e1b7c10e82a30021002e1c587850e82003402f864719f2))) (q (ReplayFast.packedGroup 4 0x4d6a001c007004e2d6c000802925610006005800100b6000c81080248003014c0038013001e2ae40088027008e000403a81350076052c00b8009001a0014286801b00620052008c027003e014c009800f1572001c00b8001026a00ec0068009004607b400c40018006002c023800700a6016c08485210a36004400083f30dae037c05f8f24803f016c6b38002802703bc076804900c50006029805b0066001c00881e70001002600f8012800702040018d8700121c340038021008600fc01b802f0aee01cc0224021800e00d45ad805b004e194c01040358b76000c6c380090d9e0524989805b004e00d40088c0b0d3605ca001c00300b6001c01386530072008401b4039807a00e4533403d808202040018039007a02cc5c440419616001c589803980c203da01ac05b01b2078c24e816680330064026401d8056007462b403380ce03b4037403180f2012a015c1370055008e53a801914a1006e05d800700a6036482d800b188e052453a801b02160054286401f81fe013a00dc039033e006a00ac023069e041c4ae401380aa3512006c035002a004c0b1800d00b23a3426894831082205c20b80ba801b005401a801302c6016c00680690bfa005401a801302c6016c0068047002a01a4032803116b600d4009816300b6003402b808102be) (q (ReplayFast.packedGroup 2 0xc63e80010055000e003800100060014030802d26b629d2002c001000a01845b8801c8007000c04080270ca601840048001005a04ec375822b282a06f43fd8377110e017c35086210c4a1b1c0388126800b00040408003004e194c0038041001208ac30c8037000a0142004c001000e2e045c9800580c2) (ReplayFast.packedGroup 0 0x1840038027008e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39545 : (runProg 6 (evenMask 217) (s39545,get4 s39545 0) p39545).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6665 := (m.poolC false [36, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h56 h64 h76 h80 h84 h90 h91 h102 h107 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u108 := (R u44 Z2242 44)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39545 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,Z7718,(R u1 Z3 1)⟩,⟨(R u1 Z823 1),(R Z4939 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1773,(R (R (R Z5660 u56 56) u102 102) u120 120),Z1773,Z1773⟩,⟨(R u114 Z2602 114),Z6953,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R Z165 u12 12),Z3762,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1073,(R (R Z5058 u84 84) u91 91),Z1073,Z1073⟩,⟨Z1914,(R (R (R Z5811 u56 56) u107 107) u120 120),Z1914,Z1914⟩,⟨Z2757,Z7175,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4154 u84 84) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1205 u56 56),Z5273,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2117 121),Z6725,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3118 u108 108) u122 122),Z7351,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z625,(R Z4478 u107 107),Z625,Z625⟩,⟨(R Z1577 u63 63),(R (R (R Z5470 u56 56) u91 91) u120 120),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u62 Z2362 62),Z6837,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3385,Z7541,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z3615,(R Z7754 u28 28),(R u65 Z20 65)⟩,⟨(R u114 Z897 114),(R Z4970 u107 107),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1818,(R (R Z5699 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2635,Z7022,Z2635,Z2635⟩⟩,⟨⟨Z261,Z3835,Z261,Z261⟩,⟨(R Z1101 u30 30),(R (R Z5098 u84 84) u91 91),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1977,(R Z5991 u28 28),Z1977,Z1977⟩,⟨Z2825,Z7218,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4243 u56 56) u120 120),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R (R Z5325 u90 90) u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6759,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u126 (R (R Z3210 u122 122) u125 125) 126),(R Z7399 u80 80),(R u126 (R (R Z3210 u122 122) u125 125) 126),(R u126 (R (R Z3210 u122 122) u125 125) 126)⟩⟩,⟨⟨Z656,Z4576,Z656,Z656⟩,⟨Z1633,Z5528,Z1633,Z1633⟩,⟨Z2412,Z6866,Z2412,Z2412⟩,⟨Z3445,Z7586,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3651,Z7802,(R u1 Z36 1)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4999 u56 56) u120 120),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1834,(R (R (R Z5729 u56 56) u102 102) u120 120),Z1834,Z1834⟩,⟨Z2657,(R Z7070 u80 80),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z304 7),Z3877,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1125,(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),Z1125,Z1125⟩,⟨(R u71 Z2016 71),Z6359,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2941 57),Z7278,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4315 u91 91),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u76 Z1439 76),(R (R Z5365 u90 90) u102 102),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u44 Z2254 44),(R Z6786 u80 80),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7461 u80 80),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R Z702 u80 80),Z4660,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u1 Z1672 1),(R (R Z5563 u56 56) u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2463,(R Z6891 u28 28),Z2463,Z2463⟩,⟨Z3491,Z7613,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3715,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1028,(R Z5021 u107 107),Z1028,Z1028⟩,⟨(R Z1866 u108 108),Z5766,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2691 u56 56),Z7123,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4088 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5190 u56 56) u84 84) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2061,(R Z6547 u28 28),Z2061,Z2061⟩,⟨Z3018,Z7314,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z4360 u56 56) u91 91) u120 120),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1496 u125 125),(R (R (R Z5412 u56 56) u90 90) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2330,Z6811,Z2330,Z2330⟩,⟨Z3339,Z7496,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4910 u84 84) u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1735 u50 50),Z5610,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u57 Z2524 57),Z6923,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3530,Z7667,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3589,Z7725,(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R Z4944 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1782,(R (R Z5669 u56 56) u120 120),Z1782,Z1782⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z6972 u28 28),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨(R u76 Z185 76),Z3793,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1077,(R Z5068 u84 84),Z1077,Z1077⟩,⟨(R Z1922 u102 102),(R (R Z5820 u56 56) u120 120),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2766 u125 125),Z7181,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4177 u56 56) u84 84) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1222,(R Z5281 u107 107),Z1222,Z1222⟩,⟨(R Z2131 u107 107),Z6742,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7360 u28 28),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨Z632,(R (R Z4504 u56 56) u120 120),Z632,Z632⟩,⟨Z1582,(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),Z1582,Z1582⟩,⟨(R u62 Z2368 62),(R Z6843 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3412,Z7552,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3620,(R Z7766 u28 28),(R u65 Z24 65)⟩,⟨Z924,Z4979,Z924,Z924⟩,⟨Z1822,(R (R Z5708 u102 102) u107 107),Z1822,Z1822⟩,⟨Z2642,Z7037,Z2642,Z2642⟩⟩,⟨⟨Z269,Z3854,Z269,Z269⟩,⟨Z1106,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1106,Z1106⟩,⟨(R u7 Z1987 7),Z6031,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2851 u63 63),Z7241,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4263 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5342 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u44 Z2198 44),Z6768,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u127 Z3247 127),(R Z7408 u80 80),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4602 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1641,(R Z5535 u102 102),Z1641,Z1641⟩,⟨(R Z2427 u63 63),Z6871,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3451,(R Z7591 u28 28),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3672,Z7810,(R u1 Z40 1)⟩,⟨Z974,(R Z5004 u102 102),Z974,Z974⟩,⟨(R u44 Z1838 44),(R (R (R Z5735 u56 56) u102 102) u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2661,(R Z7075 u80 80),Z2661,Z2661⟩⟩,⟨⟨(R u7 Z309 7),(R Z4052 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1129,(R Z5152 u84 84),Z1129,Z1129⟩,⟨(R u71 Z2022 71),(R Z6411 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),(R Z7294 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4332 u91 91),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1464,(R (R Z5373 u90 90) u107 107),Z1464,Z1464⟩,⟨(R u44 (R Z2266 u12 12) 44),Z6794,(R u44 (R Z2266 u12 12) 44),(R u44 (R Z2266 u12 12) 44)⟩,⟨Z3317,(R Z7469 u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4698 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1694 65),(R (R Z5581 u56 56) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2478 u64 64),Z6895,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3501,Z7621,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3733,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1047,(R Z5027 u107 107),Z1047,Z1047⟩,⟨(R Z1870 u108 108),(R (R Z5780 u56 56) u120 120),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2700,Z7146,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z329 71),Z4096,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1169 71),(R Z5226 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2079 u102 102) u120 120),Z6579,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u57 Z3032 57),Z7326,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u108 108),Z4383,(R (R (R u76 Z595 76) u80 80) u108 108),(R (R (R u76 Z595 76) u80 80) u108 108)⟩,⟨(R u126 Z1530 126),(R (R (R Z5428 u56 56) u91 91) u120 120),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2339,Z6818,Z2339,Z2339⟩,⟨Z3353,Z7506,Z3353,Z3353⟩⟩,⟨⟨(R Z754 u80 80),(R Z4917 u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u114 Z1741 114),(R Z5618 u107 107),(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6927,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3545,Z7677,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3596,(R Z7741 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1790,(R (R (R Z5677 u56 56) u107 107) u120 120),Z1790,Z1790⟩,⟨Z2617,(R Z6995 u28 28),Z2617,Z2617⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3806,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1083,(R (R (R Z5077 u84 84) u90 90) u102 102),Z1083,Z1083⟩,⟨Z1931,Z5833,Z1931,Z1931⟩,⟨(R Z2771 u125 125),(R Z7193 u80 80),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4191 u90 90),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1232 u120 120),Z5294,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2161,Z6750,Z2161,Z2161⟩,⟨(R u62 Z3191 62),Z7371,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z646,(R Z4527 u102 102),Z646,Z646⟩,⟨(R u127 Z1594 127),(R Z5490 u91 91),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2386 126),Z6854,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3422,Z7567,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,Z7771,(R u65 Z28 65)⟩,⟨Z940,Z4987,Z940,Z940⟩,⟨(R u44 Z1826 44),(R (R (R Z5714 u56 56) u102 102) u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2646,Z7056,Z2646,Z2646⟩⟩,⟨⟨Z287,Z3861,Z287,Z287⟩,⟨Z1112,(R (R (R Z5124 u56 56) u84 84) u120 120),Z1112,Z1112⟩,⟨(R u7 Z1995 7),Z6077,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2865 127),(R Z7251 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4276 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1352,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1352,Z1352⟩,⟨Z2207,Z6773,Z2207,Z2207⟩,⟨(R u127 Z3257 127),(R Z7417 u80 80),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z684,(R (R (R Z4612 u56 56) u107 107) u120 120),Z684,Z684⟩,⟨Z1654,Z5544,Z1654,Z1654⟩,⟨(R u127 Z2435 127),Z6876,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3458,(R Z7596 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3684,Z7821,(R u1 Z44 1)⟩,⟨Z982,(R (R (R Z5009 u56 56) u102 102) u120 120),Z982,Z982⟩,⟨Z1850,(R (R (R Z5750 u56 56) u102 102) u120 120),Z1850,Z1850⟩,⟨Z2665,Z7090,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z316 7),(R Z4064 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1139 7),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2032,Z6471,Z2032,Z2032⟩,⟨(R u121 Z2957 121),(R Z7299 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z493,(R Z4339 u91 91),Z493,Z493⟩,⟨Z1474,(R (R Z5383 u90 90) u107 107),Z1474,Z1474⟩,⟨Z2310,Z6799,Z2310,Z2310⟩,⟨Z3322,(R Z7478 u80 80),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4712 u56 56) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1701 65),Z5591,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2502 u80 80) u108 108),Z6900,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,⟨Z3512,Z7636,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3739,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1054,Z5034,Z1054,Z1054⟩,⟨Z1876,(R (R (R Z5793 u56 56) u107 107) u120 120),Z1876,Z1876⟩,⟨Z2729,Z7158,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4111 u56 56) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1175 71),(R (R Z5244 u56 56) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,Z6713,Z2083,Z2083⟩,⟨(R u121 Z3046 121),Z7335,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z599,(R (R Z4412 u56 56) u120 120),Z599,Z599⟩,⟨(R u126 Z1542 126),(R Z5447 u91 91),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R Z2346 u125 125),Z6823,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3372,Z7516,Z3372,Z3372⟩⟩,⟨⟨(R Z780 u12 12),(R Z4922 u91 91),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u114 Z1754 114),Z5634,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨(R u121 Z2550 121),(R Z6934 u80 80),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3550,(R Z7695 u28 28),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3610,(R Z7748 u28 28),(R u1 Z16 1)⟩,⟨Z864,(R (R Z4957 u91 91) u107 107),Z864,Z864⟩,⟨Z1814,(R (R Z5684 u56 56) u120 120),Z1814,Z1814⟩,⟨Z2629,Z7009,Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3824,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1092,(R (R Z5086 u84 84) u90 90),Z1092,Z1092⟩,⟨Z1945,(R (R Z5850 u56 56) u120 120),Z1945,Z1945⟩,⟨(R u62 Z2792 62),Z7204,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4215,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),(R (R Z5310 u56 56) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2183 u108 108) u122 122),Z6755,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u126 Z3203 126),Z7383,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z651,(R (R (R Z4544 u56 56) u102 102) u120 120),Z651,Z651⟩,⟨Z1614,(R (R (R Z5503 u56 56) u91 91) u120 120),Z1614,Z1614⟩,⟨Z2401,Z6861,Z2401,Z2401⟩,⟨Z3428,(R Z7578 u28 28),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,Z7785,(R u65 Z32 65)⟩,⟨Z956,(R Z4993 u107 107),Z956,Z956⟩,⟨Z1830,(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),Z1830,Z1830⟩,⟨Z2651,Z7061,Z2651,Z2651⟩⟩,⟨⟨(R Z296 u102 102),Z3873,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1119,(R Z5133 u84 84),Z1119,Z1119⟩,⟨(R u71 Z2007 71),Z6269,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2874 u120 120),Z7263,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z450,(R Z4288 u90 90),Z450,Z450⟩,⟨Z1361,(R Z5356 u90 90),Z1361,Z1361⟩,⟨(R u44 Z2247 44),(R Z6780 u80 80),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z7438 u80 80),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z696,Z4636,Z696,Z696⟩,⟨(R Z1658 u80 80),(R Z5555 u107 107),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2449 u107 107),Z6887,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3472,Z7605,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3692,Z7835,(R u65 Z64 65)⟩,⟨(R Z992 u28 28),Z5014,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1857,(R Z5759 u107 107),Z1857,Z1857⟩,⟨Z2676,Z7102,Z2676,Z2676⟩⟩,⟨⟨(R u71 Z320 71),(R Z4080 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2053 u56 56),Z6513,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7307,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z519,(R Z4344 u91 91),Z519,Z519⟩,⟨Z1485,(R Z5398 u90 90),Z1485,Z1485⟩,⟨Z2319,Z6806,Z2319,Z2319⟩,⟨Z3326,Z7490,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4724 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1714,(R Z5601 u102 102),Z1714,Z1714⟩,⟨(R (R Z2506 u80 80) u108 108),Z6912,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,⟨Z3522,(R Z7650 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z141,Z3753,Z141,Z141⟩,⟨Z1064,(R (R Z5051 u56 56) u120 120),Z1064,Z1064⟩,⟨Z1894,(R (R (R Z5799 u56 56) u107 107) u120 120),Z1894,Z1894⟩,⟨Z2748,Z7165,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z337 7),(R Z4144 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1193,(R Z5260 u102 102),Z1193,Z1193⟩,⟨(R u57 Z2095 57),Z6719,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7340,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z615,(R (R Z4459 u56 56) u120 120),Z615,Z615⟩,⟨Z1554,(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),Z1554,Z1554⟩,⟨(R u62 Z2354 62),Z6831,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3378,(R Z7529 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z784 u12 12),Z4932,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1766,(R (R Z5650 u56 56) u120 120),Z1766,Z1766⟩,⟨(R u114 Z2592 114),(R Z6939 u80 80),(R u114 Z2592 114),(R u114 Z2592 114)⟩,⟨Z3566,Z7706,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3574,Z7720,(R u1 Z4 1)⟩,⟨(R u1 Z830 1),(R Z4940 u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1776,(R Z5663 u107 107),Z1776,Z1776⟩,⟨(R u114 Z2605 114),(R Z6961 u28 28),(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R Z166 u12 12),Z3763,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1074,(R Z5061 u84 84),Z1074,Z1074⟩,⟨(R Z1919 u102 102),(R (R (R Z5814 u56 56) u107 107) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2758,Z7177,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4155 u84 84) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1206 u56 56),(R (R Z5274 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2119 121),Z6726,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3119 u122 122),(R Z7353 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z628,Z4486,Z628,Z628⟩,⟨(R Z1578 u63 63),(R Z5471 u91 91),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 Z2364 62),(R Z6840 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3386,Z7546,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3616,(R Z7756 u28 28),(R u65 Z21 65)⟩,⟨(R u114 Z909 114),Z4971,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1819,(R (R Z5702 u56 56) u120 120),Z1819,Z1819⟩,⟨Z2637,Z7024,Z2637,Z2637⟩⟩,⟨⟨Z266,Z3837,Z266,Z266⟩,⟨(R Z1102 u30 30),(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1981 7),Z6005,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2847 u56 56) u63 63),Z7221,(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4244 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z5333 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2193 44),(R Z6764 u80 80),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u127 Z3243 127),(R Z7400 u80 80),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨Z657,(R (R Z4578 u56 56) u120 120),Z657,Z657⟩,⟨Z1634,(R (R Z5529 u56 56) u120 120),Z1634,Z1634⟩,⟨Z2423,Z6867,Z2423,Z2423⟩,⟨Z3446,(R Z7588 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,Z7803,(R u1 Z37 1)⟩,⟨(R Z969 u91 91),Z5000,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u44 Z1835 44),(R Z5730 u102 102),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2658,(R (R Z7072 u28 28) u80 80),Z2658,Z2658⟩⟩,⟨⟨(R u7 Z305 7),Z3878,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1126,(R (R Z5148 u84 84) u107 107),Z1126,Z1126⟩,⟨(R u71 Z2018 71),(R Z6363 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2943 57),Z7280,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4322 u91 91),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5366 u90 90) u102 102),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u44 Z2256 44),(R Z6787 u80 80),(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R u126 Z3302 126),(R Z7462 u80 80),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z703,(R (R Z4662 u56 56) u120 120),Z703,Z703⟩,⟨Z1680,Z5568,Z1680,Z1680⟩,⟨(R u44 Z2467 44),Z6892,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3495,Z7616,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3725,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1032,(R Z5022 u107 107),Z1032,Z1032⟩,⟨Z1867,Z5769,Z1867,Z1867⟩,⟨(R (R Z2692 u50 50) u56 56),(R Z7131 u28 28),(R (R Z2692 u50 50) u56 56),(R (R Z2692 u50 50) u56 56)⟩⟩,⟨⟨(R u71 Z326 71),Z4091,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1163 71),(R Z5196 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2074,(R Z6551 u28 28),Z2074,Z2074⟩,⟨(R u57 Z3020 57),Z7320,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z586 76),Z4371,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R Z1497 u125 125),(R (R (R Z5415 u56 56) u90 90) u120 120),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2332,Z6812,Z2332,Z2332⟩,⟨Z3341,Z7499,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z748 71),(R Z4911 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1736 u50 50),Z5613,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R Z2530 u50 50),Z6924,(R Z2530 u50 50),(R Z2530 u50 50)⟩,⟨Z3531,Z7673,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R Z7734 u28 28),(R u1 Z9 1)⟩,⟨(R u65 Z847 65),(R Z4945 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1787,Z5670,Z1787,Z1787⟩,⟨(R (R u114 Z2611 114) u122 122),Z6976,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨(R Z190 u84 84),Z3795,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1079,(R Z5069 u84 84),Z1079,Z1079⟩,⟨Z1923,Z5821,Z1923,Z1923⟩,⟨(R Z2767 u125 125),Z7182,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5282 u56 56) u107 107) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2136,Z6743,Z2136,Z2136⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7363,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z635,(R Z4515 u102 102),Z635,Z635⟩,⟨(R u127 Z1583 127),(R (R Z5479 u91 91) u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 Z2377 126),(R Z6846 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3413,Z7554,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3627,(R Z7768 u28 28),(R u65 Z25 65)⟩,⟨Z926,(R Z4980 u102 102),Z926,Z926⟩,⟨(R u44 Z1823 44),(R Z5709 u102 102),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2643,Z7047,Z2643,Z2643⟩⟩,⟨⟨Z270,Z3858,Z270,Z270⟩,⟨Z1107,(R Z5113 u84 84),Z1107,Z1107⟩,⟨(R u7 Z1990 7),Z6051,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z2862 127),Z7242,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4264 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5343 u90 90) u107 107),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2200,(R Z6769 u28 28),Z2200,Z2200⟩,⟨(R u127 Z3254 127),(R Z7412 u80 80),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z677 u30 30),(R Z4608 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1643,(R Z5538 u102 102),Z1643,Z1643⟩,⟨Z2429,Z6872,Z2429,Z2429⟩,⟨Z3452,(R Z7592 u28 28),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3675,Z7811,(R u1 Z41 1)⟩,⟨Z976,(R Z5005 u102 102),Z976,Z976⟩,⟨Z1845,(R Z5736 u102 102),Z1845,Z1845⟩,⟨Z2662,(R Z7076 u80 80),Z2662,Z2662⟩⟩,⟨⟨(R u7 Z310 7),(R Z4059 u90 90),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1132 7),(R Z5153 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),Z6425,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2948 57),(R Z7295 u80 80),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4334 u91 91) u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1469 u30 30),(R Z5375 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u44 (R Z2267 u12 12) 44),Z6795,(R u44 (R Z2267 u12 12) 44),(R u44 (R Z2267 u12 12) 44)⟩,⟨Z3318,(R Z7474 u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4699 u56 56) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1695 65),(R (R Z5584 u56 56) u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2482,Z6896,Z2482,Z2482⟩,⟨Z3503,Z7622,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3735,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1049,Z5029,Z1049,Z1049⟩,⟨Z1871,(R (R Z5783 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u114 Z2706 114),Z7147,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u71 Z330 71),Z4105,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1171 71),Z5231,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2080 u102 102) u120 120),Z6653,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u57 Z3033 57),Z7332,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R u76 Z596 76) u108 108),(R Z4387 u107 107),(R (R u76 Z596 76) u108 108),(R (R u76 Z596 76) u108 108)⟩,⟨(R u126 Z1535 126),(R Z5429 u91 91),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2342 u125 125),Z6820,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3355,(R Z7512 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z761,(R (R (R Z4918 u56 56) u84 84) u120 120),Z761,Z761⟩,⟨(R u114 Z1746 114),(R (R (R Z5622 u56 56) u107 107) u120 120),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6930,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3546,(R Z7691 u28 28),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3606,(R Z7742 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z854 65),(R Z4952 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1791,(R Z5678 u107 107),Z1791,Z1791⟩,⟨Z2619,(R Z6996 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3818,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1086,(R (R Z5080 u84 84) u90 90),Z1086,Z1086⟩,⟨Z1935,(R (R Z5835 u56 56) u120 120),Z1935,Z1935⟩,⟨Z2772,(R Z7196 u80 80),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z370 71),(R Z4195 u91 91),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5295 u56 56) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2167,Z6751,Z2167,Z2167⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7372,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z647,(R Z4528 u102 102),Z647,Z647⟩,⟨(R u127 Z1595 127),(R (R (R Z5491 u56 56) u91 91) u120 120),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2390 126),Z6856,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3424,(R Z7568 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,Z7776,(R u65 Z29 65)⟩,⟨Z941,(R (R Z4988 u56 56) u120 120),Z941,Z941⟩,⟨(R u44 Z1827 44),(R Z5715 u102 102),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2647,(R Z7058 u28 28),Z2647,Z2647⟩⟩,⟨⟨Z290,Z3864,Z290,Z290⟩,⟨Z1114,(R Z5128 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1996 7),Z6079,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 Z2866 127),(R Z7255 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z436,(R (R Z4279 u90 90) u107 107),Z436,Z436⟩,⟨Z1355,(R (R Z5352 u90 90) u102 102),Z1355,Z1355⟩,⟨(R u44 Z2243 44),Z6774,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R Z7418 u80 80),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z686,(R Z4614 u107 107),Z686,Z686⟩,⟨(R Z1655 u80 80),Z5547,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u127 Z2437 127),Z6884,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3469,Z7598,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,Z7824,(R u1 Z45 1)⟩,⟨Z983,(R Z5010 u102 102),Z983,Z983⟩,⟨Z1851,(R Z5754 u107 107),Z1851,Z1851⟩,⟨Z2666,(R Z7097 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u7 Z317 7),Z4067,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1141 7),(R (R Z5163 u84 84) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2035,(R Z6495 u28 28),Z2035,Z2035⟩,⟨(R u121 Z2961 121),(R Z7300 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4340 u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1475,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1475,Z1475⟩,⟨Z2313,Z6800,Z2313,Z2313⟩,⟨Z3323,(R Z7481 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4721 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1703 65),Z5594,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2503 u80 80) u108 108),Z6901,(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3517,Z7637,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3741,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1056,Z5038,Z1056,Z1056⟩,⟨Z1877,(R Z5794 u107 107),Z1877,Z1877⟩,⟨Z2735,Z7160,Z2735,Z2735⟩⟩,⟨⟨Z334,(R (R Z4112 u56 56) u120 120),Z334,Z334⟩,⟨Z1182,Z5250,Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z6715,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7336,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z602,Z4431,Z602,Z602⟩,⟨(R u126 Z1546 126),(R (R (R Z5451 u56 56) u91 91) u120 120),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2347 u125 125),Z6827,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3373,Z7517,Z3373,Z3373⟩⟩,⟨⟨(R Z781 u12 12),Z4923,(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u114 Z1758 114),(R (R Z5635 u56 56) u120 120),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u121 Z2551 121),(R (R Z6936 u28 28) u80 80),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3551,Z7699,Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3611,(R Z7749 u28 28),(R u1 Z17 1)⟩,⟨Z869,(R Z4962 u91 91),Z869,Z869⟩,⟨(R Z1815 u107 107),Z5689,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2632,Z7010,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3825,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1097 u30 30),(R (R Z5090 u84 84) u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1948,(R (R Z5863 u56 56) u120 120),Z1948,Z1948⟩,⟨(R u126 (R u114 Z2803 114) 126),Z7209,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4223,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R (R Z5313 u90 90) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2185 u108 108) u122 122),Z6756,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u126 Z3207 126),Z7385,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z652,(R Z4555 u107 107),Z652,Z652⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5506 u56 56) u91 91) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2402,Z6862,Z2402,Z2402⟩,⟨Z3430,Z7581,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,Z7798,(R u65 Z33 65)⟩,⟨(R (R Z964 u84 84) u91 91),Z4994,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1831,(R Z5725 u102 102),Z1831,Z1831⟩,⟨Z2652,Z7062,Z2652,Z2652⟩⟩,⟨⟨(R Z297 u102 102),Z3874,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1121,(R (R (R Z5135 u56 56) u84 84) u120 120),Z1121,Z1121⟩,⟨(R u71 Z2010 71),Z6271,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2935 57),Z7265,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z459,(R (R (R Z4302 u56 56) u90 90) u120 120),Z459,Z459⟩,⟨(R Z1363 u28 28),(R (R (R Z5360 u56 56) u90 90) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2248 44),(R Z6781 u80 80),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 (R Z3263 u125 125) 127),(R (R Z7447 u28 28) u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R Z699 u80 80),(R (R Z4639 u56 56) u120 120),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1659,(R (R (R Z5556 u56 56) u107 107) u120 120),Z1659,Z1659⟩,⟨Z2454,Z6888,Z2454,Z2454⟩,⟨Z3473,Z7606,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3694,Z7846,(R u65 Z65 65)⟩,⟨(R Z996 u28 28),Z5017,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1860,Z5761,Z1860,Z1860⟩,⟨Z2686,Z7112,Z2686,Z2686⟩⟩,⟨⟨(R u71 Z321 71),Z4083,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2054 u56 56),(R Z6535 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7308,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z4356 u91 91),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1487,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1487,Z1487⟩,⟨Z2320,Z6807,Z2320,Z2320⟩,⟨Z3327,(R Z7491 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z725 7),(R Z4904 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1717,(R Z5604 u102 102),Z1717,Z1717⟩,⟨Z2507,Z6919,Z2507,Z2507⟩,⟨Z3524,Z7654,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3754,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1067,Z5052,Z1067,Z1067⟩,⟨Z1897,(R Z5800 u107 107),Z1897,Z1897⟩,⟨Z2749,Z7166,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4147 u84 84) u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1194,(R (R (R Z5265 u56 56) u102 102) u120 120),Z1194,Z1194⟩,⟨(R u57 Z2100 57),Z6720,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3104,Z7342,Z3104,Z3104⟩⟩,⟨⟨Z620,(R (R Z4460 u56 56) u120 120),Z620,Z620⟩,⟨Z1564,(R (R Z5462 u91 91) u102 102),Z1564,Z1564⟩,⟨(R u62 Z2356 62),Z6832,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3380,Z7533,Z3380,Z3380⟩⟩,⟨⟨Z811,Z4933,Z811,Z811⟩,⟨Z1768,(R (R Z5654 u102 102) u107 107),Z1768,Z1768⟩,⟨(R u114 Z2596 114),(R Z6940 u80 80),(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3568,Z7707,Z3568,Z3568⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,Z7721,(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R (R Z4941 u90 90) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1777,Z5665,Z1777,Z1777⟩,⟨(R (R u114 Z2607 114) u122 122),Z6965,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨(R u76 Z178 76),Z3765,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1075,(R Z5063 u84 84),Z1075,Z1075⟩,⟨(R Z1920 u102 102),Z5818,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2761,(R Z7178 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z343 7),(R Z4160 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1207 u56 56),Z5275,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 Z2126 121),Z6732,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7355 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z629,Z4494,Z629,Z629⟩,⟨(R Z1579 u63 63),(R (R Z5474 u91 91) u107 107),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2365 62),(R Z6841 u28 28),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3388,Z7547,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3618,(R Z7757 u28 28),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z4975,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u44 Z1820 44),Z5703,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2638,Z7025,Z2638,Z2638⟩⟩,⟨⟨Z267,Z3839,Z267,Z267⟩,⟨Z1103,(R (R Z5106 u84 84) u107 107),Z1103,Z1103⟩,⟨(R u7 Z1984 7),Z6007,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2848 u56 56),(R Z7228 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4255 u90 90) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5337 u56 56) u90 90) u120 120),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R u44 Z2194 44),Z6765,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u127 Z3245 127),(R Z7405 u80 80),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z663,(R (R Z4579 u56 56) u120 120),Z663,Z663⟩,⟨Z1637,(R (R Z5533 u102 102) u107 107),Z1637,Z1637⟩,⟨(R Z2425 u63 63),Z6868,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3447,(R Z7589 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,Z7806,(R u1 Z38 1)⟩,⟨Z971,(R Z5002 u102 102),Z971,Z971⟩,⟨(R u44 Z1836 44),(R Z5733 u102 102),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2659,(R Z7073 u80 80),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z306 7),Z3879,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1127,(R Z5149 u84 84),Z1127,Z1127⟩,⟨(R u71 Z2019 71),Z6377,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2944 57),Z7281,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z473,(R (R Z4327 u91 91) u102 102),Z473,Z473⟩,⟨Z1447,(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),Z1447,Z1447⟩,⟨(R u44 Z2259 44),(R Z6788 u80 80),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R u126 Z3303 126),(R Z7463 u80 80),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z4663 u56 56) u120 120),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1689 65),(R (R Z5569 u56 56) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2469,Z6893,Z2469,Z2469⟩,⟨Z3498,Z7618,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3727,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,(R Z5025 u107 107),Z1044,Z1044⟩,⟨(R Z1868 u108 108),(R (R Z5771 u56 56) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u114 Z2694 114),(R Z7135 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u71 Z327 71),Z4092,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5205 u56 56) u90 90) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z6563 u28 28),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u57 Z3021 57),(R Z7322 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4375,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R Z1498 u125 125),(R Z5421 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2334,Z6813,Z2334,Z2334⟩,⟨Z3351,Z7503,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4912 u84 84) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1738 u50 50),(R (R Z5614 u56 56) u120 120),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6925,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3533,Z7675,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3593,(R Z7735 u28 28),(R u1 Z10 1)⟩,⟨(R u65 Z849 65),(R Z4947 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1788,(R Z5673 u107 107),Z1788,Z1788⟩,⟨(R (R u114 Z2612 114) u122 122),Z6986,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨Z194,Z3799,Z194,Z194⟩,⟨Z1080,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1080,Z1080⟩,⟨Z1925,(R (R Z5829 u56 56) u120 120),Z1925,Z1925⟩,⟨(R Z2769 u125 125),Z7186,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z5288,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u44 Z2149 44),Z6748,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7364,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z641,(R Z4516 u102 102),Z641,Z641⟩,⟨(R u127 Z1588 127),(R (R (R Z5485 u56 56) u91 91) u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2380 126),Z6850,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3415,Z7558,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3632,Z7769,(R u65 Z26 65)⟩,⟨Z935,(R Z4982 u107 107),Z935,Z935⟩,⟨Z1824,(R Z5710 u102 102),Z1824,Z1824⟩,⟨Z2644,Z7048,Z2644,Z2644⟩⟩,⟨⟨Z271,Z3859,Z271,Z271⟩,⟨Z1108,(R Z5115 u84 84),Z1108,Z1108⟩,⟨(R u7 Z1992 7),Z6059,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2863,Z7246,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4271 u90 90) u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1312 u28 28),(R Z5344 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2204,Z6770,Z2204,Z2204⟩,⟨(R u127 Z3255 127),(R (R Z7413 u28 28) u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z678 u30 30),(R (R (R Z4610 u56 56) u107 107) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1650,(R (R (R Z5539 u56 56) u102 102) u120 120),Z1650,Z1650⟩,⟨(R u127 Z2430 127),Z6873,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3454,(R Z7594 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3677,Z7818,(R u1 Z42 1)⟩,⟨Z977,(R Z5007 u102 102),Z977,Z977⟩,⟨Z1847,(R (R (R Z5744 u56 56) u102 102) u120 120),Z1847,Z1847⟩,⟨Z2663,(R Z7077 u80 80),Z2663,Z2663⟩⟩,⟨⟨(R u7 Z314 7),(R Z4060 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,Z6427,Z2030,Z2030⟩,⟨(R u121 Z2955 121),(R (R Z7297 u28 28) u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z484,(R (R Z4335 u91 91) u107 107),Z484,Z484⟩,⟨(R Z1470 u30 30),(R (R (R Z5379 u56 56) u90 90) u120 120),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2295,(R Z6796 u28 28),Z2295,Z2295⟩,⟨Z3319,(R Z7476 u80 80),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4700 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1698 65),(R Z5587 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2488,Z6898,Z2488,Z2488⟩,⟨Z3505,Z7624,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3737,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1051,Z5032,Z1051,Z1051⟩,⟨Z1873,(R (R Z5786 u56 56) u120 120),Z1873,Z1873⟩,⟨(R (R Z2717 u84 84) u120 120),Z7152,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4107,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1172 71),(R (R Z5232 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2081 u120 120),Z6655,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u57 Z3034 57),(R Z7333 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u108 108),Z4391,(R (R (R u76 Z597 76) u80 80) u108 108),(R (R (R u76 Z597 76) u80 80) u108 108)⟩,⟨(R u126 Z1536 126),(R (R (R Z5440 u56 56) u91 91) u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R Z2344 u125 125),Z6821,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3357,Z7513,Z3357,Z3357⟩⟩,⟨⟨Z774,(R Z4919 u84 84),Z774,Z774⟩,⟨(R u114 Z1752 114),Z5628,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u121 Z2544 121),Z6931,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3547,(R Z7692 u28 28),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3608,(R Z7743 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z856 65),(R (R Z4955 u91 91) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1797,Z5680,Z1797,Z1797⟩,⟨Z2620,(R Z6999 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3821,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R (R Z5084 u84 84) u90 90),Z1088,Z1088⟩,⟨Z1937,(R (R Z5844 u56 56) u120 120),Z1937,Z1937⟩,⟨(R u62 Z2780 62),Z7202,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R Z386 u80 80),Z4199,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5304 u56 56) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2171,Z6752,Z2171,Z2171⟩,⟨(R u126 Z3201 126),Z7377,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z649,(R Z4540 u102 102),Z649,Z649⟩,⟨(R Z1600 u91 91),(R (R (R Z5500 u56 56) u91 91) u120 120),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u126 Z2393 126),Z6858,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3425,Z7572,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,Z7777,(R u65 Z30 65)⟩,⟨Z942,(R Z4991 u102 102),Z942,Z942⟩,⟨Z1828,(R (R Z5717 u102 102) u107 107),Z1828,Z1828⟩,⟨Z2648,Z7059,Z2648,Z2648⟩⟩,⟨⟨Z294,Z3866,Z294,Z294⟩,⟨Z1115,(R (R Z5129 u84 84) u107 107),Z1115,Z1115⟩,⟨(R u7 Z1997 7),(R Z6195 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 Z2868 127),Z7258,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z440,(R (R Z4280 u90 90) u107 107),Z440,Z440⟩,⟨Z1358,(R Z5353 u90 90),Z1358,Z1358⟩,⟨(R u44 Z2244 44),Z6777,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7424 u28 28) u80 80),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z687,Z4623,Z687,Z687⟩,⟨(R Z1656 u80 80),(R (R Z5548 u56 56) u120 120),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u127 Z2441 127),Z6885,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3470,Z7599,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,Z7825,(R u65 Z62 65)⟩,⟨Z986,(R Z5012 u107 107),Z986,Z986⟩,⟨Z1854,(R Z5756 u107 107),Z1854,Z1854⟩,⟨Z2674,Z7099,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z318 71),Z4071,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1143 7),(R Z5167 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2041,Z6509,Z2041,Z2041⟩,⟨(R u121 Z2962 121),(R Z7301 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4342 u91 91),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1481,(R Z5393 u90 90),Z1481,Z1481⟩,⟨Z2316,Z6801,Z2316,Z2316⟩,⟨Z3324,(R Z7486 u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4722 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1704 65),(R (R Z5595 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2504 u80 80),Z6909,(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3519,(R Z7643 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3750,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1058,(R (R Z5039 u56 56) u120 120),Z1058,Z1058⟩,⟨Z1879,(R Z5797 u107 107),Z1879,Z1879⟩,⟨Z2738,Z7161,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z335 7),(R Z4139 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1184,Z5254,Z1184,Z1184⟩,⟨(R u57 Z2089 57),(R Z6716 u80 80),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,Z7337,Z3071,Z3071⟩⟩,⟨⟨Z609,Z4439,Z609,Z609⟩,⟨(R Z1547 u90 90),(R (R Z5454 u91 91) u102 102),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2348,(R Z6829 u28 28),Z2348,Z2348⟩,⟨Z3375,Z7520,Z3375,Z3375⟩⟩,⟨⟨Z782,(R Z4926 u102 102),Z782,Z782⟩,⟨(R Z1760 u102 102),Z5636,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u114 Z2589 114),(R Z6937 u80 80),(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨Z3563,Z7703,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,(R Z7752 u28 28),(R u1 Z18 1)⟩,⟨Z875,(R (R (R Z4963 u56 56) u91 91) u120 120),Z875,Z875⟩,⟨(R Z1816 u107 107),(R (R Z5690 u56 56) u120 120),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2633,Z7016,Z2633,Z2633⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3830,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1098 u30 30),(R (R (R Z5091 u84 84) u91 91) u102 102),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1949,(R (R Z5866 u56 56) u120 120),Z1949,Z1949⟩,⟨(R u126 Z2807 126),Z7216,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4227,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1245 57),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6757,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u126 Z3208 126),Z7386,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z653,Z4559,Z653,Z653⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5521 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2403,Z6863,Z2403,Z2403⟩,⟨Z3441,Z7582,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,Z7800,(R u65 Z34 65)⟩,⟨(R Z966 u84 84),Z4995,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u44 Z1832 44),(R Z5727 u102 102),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2655,Z7063,Z2655,Z2655⟩⟩,⟨⟨(R Z298 u102 102),Z3875,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1123,(R (R Z5138 u84 84) u102 102),Z1123,Z1123⟩,⟨(R u71 Z2012 71),(R Z6325 u80 80),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2936 57),Z7267,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1364 u28 28),(R Z5361 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2250 44),(R Z6782 u80 80),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R Z7451 u28 28) u80 80),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z4640 u56 56) u120 120),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u1 Z1663 1),Z5559,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u44 Z2459 44),Z6889,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3475,Z7607,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3696,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,(R (R Z5018 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1863,Z5764,Z1863,Z1863⟩,⟨(R (R Z2687 u50 50) u56 56),(R Z7118 u28 28),(R (R Z2687 u50 50) u56 56),(R (R Z2687 u50 50) u56 56)⟩⟩,⟨⟨(R u71 Z322 71),Z4084,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2055 u56 56),(R Z6543 u28 28),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7309,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z4358 u56 56) u91 91) u120 120),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1490,(R Z5401 u90 90),Z1490,Z1490⟩,⟨Z2323,(R Z6808 u28 28),Z2323,Z2323⟩,⟨Z3328,Z7494,Z3328,Z3328⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4906 u84 84) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,(R (R (R Z5605 u56 56) u102 102) u120 120),Z1723,Z1723⟩,⟨(R u57 Z2518 57),Z6920,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3525,Z7660,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3756,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1070,(R (R Z5054 u56 56) u120 120),Z1070,Z1070⟩,⟨Z1909,(R (R (R Z5808 u56 56) u107 107) u120 120),Z1909,Z1909⟩,⟨Z2751,Z7172,Z2751,Z2751⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4148 u84 84) u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1199,(R Z5268 u107 107),Z1199,Z1199⟩,⟨(R u57 Z2102 57),Z6723,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3106,Z7346,Z3106,Z3106⟩⟩,⟨⟨Z621,(R Z4469 u102 102),Z621,Z621⟩,⟨Z1565,(R Z5465 u91 91),Z1565,Z1565⟩,⟨(R u62 Z2358 62),Z6833,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3382,Z7539,Z3382,Z3382⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4934 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1770,(R Z5655 u102 102),Z1770,Z1770⟩,⟨(R u114 Z2598 114),(R Z6941 u80 80),(R u114 Z2598 114),(R u114 Z2598 114)⟩,⟨Z3569,Z7712,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,Z7722,(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R (R Z4943 u90 90) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1779,Z5667,Z1779,Z1779⟩,⟨(R (R u114 Z2608 114) u122 122),Z6966,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨(R u76 Z182 76),Z3789,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1076,(R (R Z5064 u84 84) u107 107),Z1076,Z1076⟩,⟨(R Z1921 u102 102),Z5819,(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2764,Z7179,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z344 7),(R Z4163 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1210,(R Z5278 u107 107),Z1210,Z1210⟩,⟨(R u121 Z2128 121),(R Z6733 u80 80),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7356 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z631,(R (R Z4502 u56 56) u120 120),Z631,Z631⟩,⟨Z1581,(R (R Z5476 u91 91) u107 107),Z1581,Z1581⟩,⟨(R u62 Z2367 62),(R Z6842 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3390,Z7550,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3619,(R Z7761 u28 28),(R u65 Z23 65)⟩,⟨Z917,(R (R Z4976 u56 56) u120 120),Z917,Z917⟩,⟨Z1821,(R (R Z5705 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2640,Z7026,Z2640,Z2640⟩⟩,⟨⟨Z268,Z3841,Z268,Z268⟩,⟨Z1105,(R Z5111 u84 84),Z1105,Z1105⟩,⟨(R u7 Z1986 7),Z6029,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2850 u56 56) u63 63),Z7232,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4259 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1296,(R Z5340 u90 90),Z1296,Z1296⟩,⟨(R u44 Z2196 44),Z6767,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u127 Z3246 127),(R Z7406 u80 80),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z665,(R (R Z4580 u56 56) u120 120),Z665,Z665⟩,⟨Z1639,(R Z5534 u102 102),Z1639,Z1639⟩,⟨(R Z2426 u63 63),Z6869,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3449,(R Z7590 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,Z7809,(R u1 Z39 1)⟩,⟨Z973,(R (R Z5003 u102 102) u107 107),Z973,Z973⟩,⟨Z1837,(R Z5734 u102 102),Z1837,Z1837⟩,⟨Z2660,(R Z7074 u80 80),Z2660,Z2660⟩⟩,⟨⟨(R u7 Z308 7),Z3881,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1128,(R Z5150 u84 84),Z1128,Z1128⟩,⟨(R u71 Z2021 71),Z6379,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2945 57),Z7282,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4331 u91 91),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1461,(R (R Z5371 u90 90) u102 102),Z1461,Z1461⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6793,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u126 Z3306 126),(R Z7468 u80 80),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z705,(R (R Z4664 u56 56) u120 120),Z705,Z705⟩,⟨(R u65 Z1692 65),(R (R Z5578 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u44 Z2472 44),Z6894,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3500,Z7620,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3729,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,(R (R (R Z5026 u56 56) u107 107) u120 120),Z1046,Z1046⟩,⟨(R Z1869 u108 108),Z5772,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u114 Z2695 114),Z7139,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨(R u71 Z328 71),Z4095,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2078 u102 102),Z6577,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u57 Z3022 57),Z7325,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R (R u76 Z594 76) u80 80) u108 108),(R Z4379 u102 102),(R (R (R u76 Z594 76) u80 80) u108 108),(R (R (R u76 Z594 76) u80 80) u108 108)⟩,⟨(R Z1499 u125 125),(R (R Z5422 u91 91) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2336,Z6816,Z2336,Z2336⟩,⟨Z3352,Z7505,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z751 71),(R Z4914 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1740,Z5615,Z1740,Z1740⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6926,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3534,Z7676,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3595,(R Z7739 u28 28),(R u1 Z11 1)⟩,⟨(R u65 Z851 65),(R Z4948 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,(R Z5676 u107 107),Z1789,Z1789⟩,⟨Z2613,(R Z6993 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3801,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R (R Z5076 u84 84) u90 90),Z1082,Z1082⟩,⟨Z1928,(R (R Z5832 u56 56) u120 120),Z1928,Z1928⟩,⟨(R Z2770 u125 125),(R Z7189 u80 80),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5289 u56 56) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u44 Z2151 44),(R Z6749 u80 80),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7370,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z644,(R Z4524 u102 102),Z644,Z644⟩,⟨(R u127 Z1589 127),(R Z5489 u91 91),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2384 126),Z6851,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3417,Z7559,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3633,Z7770,(R u65 Z27 65)⟩,⟨Z938,Z4984,Z938,Z938⟩,⟨Z1825,(R Z5713 u102 102),Z1825,Z1825⟩,⟨Z2645,Z7055,Z2645,Z2645⟩⟩,⟨⟨Z285,Z3860,Z285,Z285⟩,⟨Z1109,(R Z5123 u84 84),Z1109,Z1109⟩,⟨(R u7 Z1993 7),(R Z6063 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2864,(R Z7248 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z430 65),(R Z4275 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5345 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2206,Z6772,Z2206,Z2206⟩,⟨(R u127 Z3256 127),(R Z7416 u80 80),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z683,(R (R (R Z4611 u56 56) u107 107) u120 120),Z683,Z683⟩,⟨(R Z1653 u80 80),(R Z5542 u107 107),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2431,Z6875,Z2431,Z2431⟩,⟨Z3456,(R Z7595 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3683,Z7820,(R u1 Z43 1)⟩,⟨Z980,(R Z5008 u102 102),Z980,Z980⟩,⟨Z1848,(R (R (R Z5747 u56 56) u102 102) u120 120),Z1848,Z1848⟩,⟨Z2664,Z7089,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z315 7),(R Z4063 u91 91),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1137 7),(R (R Z5158 u84 84) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2031,Z6469,Z2031,Z2031⟩,⟨(R u121 Z2956 121),(R Z7298 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4336 u91 91) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1472 u30 30),(R Z5380 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2304,Z6798,Z2304,Z2304⟩,⟨Z3321,(R Z7477 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4711 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1700 65),(R Z5589 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2501 u108 108),Z6899,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3506,Z7625,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3738,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1053,(R (R Z5033 u56 56) u120 120),Z1053,Z1053⟩,⟨Z1874,(R Z5792 u107 107),Z1874,Z1874⟩,⟨Z2719,Z7153,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z332 71),Z4108,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1174 71),Z5243,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2082 u102 102) u120 120),Z6665,(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7334,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u108 108),Z4408,(R (R (R u76 Z598 76) u80 80) u108 108),(R (R (R u76 Z598 76) u80 80) u108 108)⟩,⟨(R u126 Z1541 126),(R (R Z5445 u91 91) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2345 u125 125),Z6822,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3359,Z7515,Z3359,Z3359⟩⟩,⟨⟨(R Z779 u12 12),(R Z4921 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1753,(R (R Z5629 u56 56) u120 120),Z1753,Z1753⟩,⟨(R u121 Z2548 121),(R Z6933 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3548,(R Z7694 u28 28),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3609,(R Z7746 u28 28),(R u1 Z15 1)⟩,⟨Z859,(R Z4956 u91 91),Z859,Z859⟩,⟨(R Z1813 u107 107),Z5683,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2623,Z7003,Z2623,Z2623⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3823,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1089,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z1089,Z1089⟩,⟨Z1943,(R (R Z5847 u56 56) u120 120),Z1943,Z1943⟩,⟨(R u62 Z2781 62),Z7203,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z387,(R Z4212 u102 102),Z387,Z387⟩,⟨Z1235,(R (R Z5307 u56 56) u120 120),Z1235,Z1235⟩,⟨Z2180,Z6753,Z2180,Z2180⟩,⟨(R u126 Z3202 126),Z7378,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z650,(R (R (R Z4543 u56 56) u102 102) u120 120),Z650,Z650⟩,⟨Z1606,(R Z5501 u91 91),Z1606,Z1606⟩,⟨(R Z2396 u102 102),Z6860,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3427,Z7576,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,Z7782,(R u65 Z31 65)⟩,⟨Z943,Z4992,Z943,Z943⟩,⟨(R u44 Z1829 44),(R (R Z5718 u102 102) u107 107),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2649,Z7060,Z2649,Z2649⟩⟩,⟨⟨(R Z295 u102 102),Z3868,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1118,(R Z5131 u84 84),Z1118,Z1118⟩,⟨Z1998,Z6245,Z1998,Z1998⟩,⟨(R u127 Z2869 127),Z7259,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z446,(R Z4283 u90 90),Z446,Z446⟩,⟨Z1359,(R (R Z5354 u90 90) u107 107),Z1359,Z1359⟩,⟨(R u44 Z2245 44),(R Z6779 u80 80),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7428 u80 80),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨Z695,Z4624,Z695,Z695⟩,⟨(R Z1657 u80 80),(R Z5551 u107 107),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u127 Z2443 127),(R Z6886 u80 80),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3471,Z7603,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3691,Z7834,(R u65 Z63 65)⟩,⟨Z989,Z5013,Z989,Z989⟩,⟨Z1856,(R (R (R Z5758 u56 56) u107 107) u120 120),Z1856,Z1856⟩,⟨Z2675,Z7101,Z2675,Z2675⟩⟩,⟨⟨(R u71 Z319 71),(R Z4079 u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1145 7),(R Z5168 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2052,Z6511,Z2052,Z2052⟩,⟨(R u121 Z2963 121),(R Z7302 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4343 u91 91),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1484,(R (R (R Z5394 u56 56) u90 90) u120 120),Z1484,Z1484⟩,⟨Z2318,Z6804,Z2318,Z2318⟩,⟨Z3325,Z7489,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4723 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1712,(R (R Z5599 u102 102) u107 107),Z1712,Z1712⟩,⟨(R (R Z2505 u80 80) u108 108),Z6911,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,⟨Z3521,(R Z7646 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3752,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1060,(R (R Z5048 u56 56) u120 120),Z1060,Z1060⟩,⟨Z1893,(R Z5798 u107 107),Z1893,Z1893⟩,⟨Z2744,Z7162,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z336 7),(R Z4142 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1187,(R (R Z5255 u56 56) u120 120),Z1187,Z1187⟩,⟨(R u57 Z2091 57),Z6717,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u44 Z3079 44),Z7338,(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z611,Z4443,Z611,Z611⟩,⟨Z1553,(R (R Z5457 u91 91) u102 102),Z1553,Z1553⟩,⟨(R u62 Z2351 62),Z6830,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3376,(R Z7525 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R Z783 u12 12),Z4929,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1765,(R (R Z5647 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u114 Z2590 114),(R Z6938 u80 80),(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨Z3564,Z7705,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R Z7753 u28 28),(R u65 Z19 65)⟩,⟨(R Z887 u50 50),(R Z4964 u91 91),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R Z1817 u107 107),Z5691,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2634,Z7017,Z2634,Z2634⟩⟩,⟨⟨Z247,Z3833,Z247,Z247⟩,⟨(R Z1100 u30 30),(R (R Z5097 u84 84) u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1950,(R (R Z5869 u56 56) u120 120),Z1950,Z1950⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z7217 u28 28),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4240,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1248 57),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2187 u122 122),Z6758,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u126 Z3209 126),(R Z7398 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z654,Z4560,Z654,Z654⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5524,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2405,Z6864,Z2405,Z2405⟩,⟨Z3443,Z7583,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z35,Z3649,Z7801,Z35⟩,⟨(R (R Z967 u84 84) u91 91),Z4998,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u44 Z1833 44),(R Z5728 u102 102),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2656,(R Z7069 u80 80),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z302 7),Z3876,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1124,(R (R Z5141 u84 84) u102 102),Z1124,Z1124⟩,⟨(R u71 Z2013 71),(R Z6327 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2938 57),Z7273,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1365 u28 28),(R (R (R Z5364 u90 90) u102 102) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u44 Z2253 44),(R Z6785 u80 80),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R Z7455 u80 80),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R Z701 u80 80),Z4654,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u1 Z1666 1),Z5562,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u44 Z2461 44),Z6890,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3489,Z7612,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3713,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1025,Z5019,Z1025,Z1025⟩,⟨(R Z1865 u108 108),(R (R Z5765 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R (R Z2689 u50 50) u56 56),Z7122,(R (R Z2689 u50 50) u56 56),(R (R Z2689 u50 50) u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4087 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5187 u56 56) u84 84) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2056 u56 56),(R Z6545 u28 28),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7313,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z4359 u56 56) u91 91) u120 120),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1495 u125 125),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2325,Z6810,Z2325,Z2325⟩,⟨Z3333,Z7495,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z745 71),(R Z4909 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1734,(R Z5608 u107 107),Z1734,Z1734⟩,⟨(R u57 Z2521 57),(R Z6922 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3527,Z7661,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z164,Z3757,Z164,Z164⟩,⟨Z1072,(R (R Z5057 u84 84) u90 90),Z1072,Z1072⟩,⟨Z1911,(R Z5809 u107 107),Z1911,Z1911⟩,⟨Z2755,(R Z7173 u80 80),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z340 7),(R Z4151 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1203,Z5270,Z1203,Z1203⟩,⟨(R u121 Z2115 121),Z6724,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3115,Z7347,Z3115,Z3115⟩⟩,⟨⟨Z623,Z4473,Z623,Z623⟩,⟨Z1574,(R Z5468 u91 91),Z1574,Z1574⟩,⟨(R u62 Z2360 62),Z6834,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3384,Z7540,Z3384,Z3384⟩⟩,⟨⟨(R u1 Z817 1),Z4935,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1771,(R Z5656 u102 102),Z1771,Z1771⟩,⟨(R u114 Z2599 114),Z6947,(R u114 Z2599 114),(R u114 Z2599 114)⟩,⟨Z3570,Z7713,Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39545 ok39545)
