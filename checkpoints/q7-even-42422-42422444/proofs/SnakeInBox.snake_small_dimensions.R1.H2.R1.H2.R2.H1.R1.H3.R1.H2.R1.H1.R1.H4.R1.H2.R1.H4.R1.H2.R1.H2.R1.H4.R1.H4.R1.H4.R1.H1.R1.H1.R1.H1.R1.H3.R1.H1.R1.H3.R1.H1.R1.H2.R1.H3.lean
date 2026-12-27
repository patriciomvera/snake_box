import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s16963 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 116561118150740) (lf 155659) (lf 155659)) (node (lf 1859683) (lf 12348604438) (lf 1859683) (lf 1859683)) (lf 3506553) (lf 123158188490848)) (node (node (lf 1417386) (lf 136347495612488) (lf 1417386) (lf 1417386)) (node (lf 139654084813034) (lf 999900283486847014) (lf 139654084813034) (lf 139654084813034)) (lf 116561118134283) (lf 1008906378532012072)) (node (node (lf 55531042054213) (lf 1117009263874310228) (lf 55531042054213) (lf 55531042054213)) (lf 1720444884563509310) (lf 11544002584) (lf 954863188104085558)) (node (node (lf 53332287348821) (lf 118753161543692) (lf 53332287348821) (lf 53332287348821)) (lf 3391821) (lf 123151745384472) (lf 139649520484452))) (node (node (node (lf 1677893651) (lf 139650862661718) (lf 1677893651) (lf 1677893651)) (node (lf 61029808136231) (lf 12348325920) (lf 61029808136231) (lf 61029808136231)) (lf 116553869885451) (lf 139648446742600)) (node (node (lf 450611) (lf 131948912345160) (lf 450611) (lf 450611)) (node (lf 811091) (lf 104465953243198) (lf 811091) (lf 811091)) (lf 6711476235) (lf 116553870278696)) (node (node (lf 99740291233317385788735498) (lf 128649974808662) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3547567) (lf 12885229592) (lf 128655746760810)) (node (node (lf 66526963769417) (lf 15569649676) (lf 66526963769417) (lf 66526963769417)) (lf 3424599) (lf 139646433148952) (lf 100061330079798))) (node (node (node (lf 14698127515) (lf 136352327729252) (lf 14698127515) (lf 14698127515)) (node (lf 16644964585) (lf 15569911840) (lf 16644964585) (lf 16644964585)) (lf 10469687307) (lf 128653330301014)) (node (node (lf 12886417590) (lf 1117009263874179148) (lf 12886417590) (lf 12886417590)) (node (lf 8121147495) (lf 15569911878) (lf 8121147495) (lf 8121147495)) (lf 119852807929867) (lf 981901273039798312)) (node (node (lf 5302214727) (lf 1144034160576069722) (lf 5302214727) (lf 5302214727)) (lf 3178785) (lf 119858310889496) (lf 123156845822028)) (node (node (lf 12765570287405265141786) (lf 12348588052) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3391845) (lf 1144050653250650136) (lf 1080963973643943990))) (node (node (node (lf 6644097059) (lf 139646433067080) (lf 6644097059) (lf 6644097059)) (node (lf 16175177963) (lf 118753161953316) (lf 16175177963) (lf 16175177963)) (lf 116559775957003) (lf 12886310952)) (node (node (lf 12953575607) (lf 1117021358502264908) (lf 12953575607) (lf 12953575607)) (lf 206716307161176) (lf 126450683117579) (lf 1144034160575987752)) (node (node (lf 14631469267) (lf 9372063010803357253738) (lf 14631469267) (lf 14631469267)) (lf 3424567) (lf 131954281152536) (lf 136350985551958)) (node (node (lf 69825498701915) (lf 101165404733462) (lf 69825498701915) (lf 69825498701915)) (lf 3342703) (lf 11544002660) (lf 12885721160)))) (node (node (node (node (lf 188423) (lf 1035944475413495892) (lf 188423) (lf 188423)) (node (lf 6778806307) (lf 15570763798) (lf 6778806307) (lf 6778806307)) (lf 3416479) (lf 131954281513072)) (node (node (lf 1933485) (lf 1035947767908483144) (lf 1933485) (lf 1933485)) (node (lf 62129856716849) (lf 972868784883286054) (lf 62129856716849) (lf 62129856716849)) (lf 12885721095) (lf 1144014369366392872)) (node (node (lf 98530627489893313900199942) (lf 9372062998708729348180) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 140203773386943) (lf 10469605400) (lf 100067101671478)) (node (node (lf 53332287348809) (lf 91262015422476) (lf 53332287348809) (lf 53332287348809)) (lf 3178833) (lf 136347495530520) (lf 1144050656337707128))) (node (node (node (lf 47832447000599) (lf 1053962172457893978) (lf 47832447000599) (lf 47832447000599)) (node (lf 135805726957799) (lf 12348424224) (lf 135805726957799) (lf 135805726957799)) (lf 6711083019) (lf 123155772080204)) (node (node (lf 3422855189) (lf 1080990361923141704) (lf 3422855189) (lf 3422855189)) (node (lf 2007219) (lf 118759604551750) (lf 2007219) (lf 2007219)) (lf 139646433034251) (lf 128649974579240)) (node (node (lf 44535388921925) (lf 1080990361923141718) (lf 44535388921925) (lf 44535388921925)) (lf 3162383) (lf 119852807553048) (lf 11543347272)) (node (node (lf 136904298930389) (lf 15569911820) (lf 136904298930389) (lf 136904298930389)) (lf 3391835) (lf 1117012562409111576) (lf 1035927976699035702))) (node (node (node (lf 14765236378) (lf 1117021363334217834) (lf 14765236378) (lf 14765236378)) (node (lf 1630363545429098570) (lf 101166210138148) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 126454307012619) (lf 119857237229658)) (node (node (lf 16644571321) (lf 131948912230476) (lf 16644571321) (lf 16644571321)) (node (lf 8523800663) (lf 127557845057616) (lf 8523800663) (lf 8523800663)) (lf 128649974693899) (lf 1117009263874179112)) (node (node (lf 53331750395977) (lf 9372063002007264231514) (lf 53331750395977) (lf 53331750395977)) (lf 3408169) (lf 136350985551896) (lf 116559775973460)) (node (node (lf 120410684874907) (lf 5369266196) (lf 120410684874907) (lf 120410684874907)) (lf 3539301) (lf 10469572648) (lf 1116992771199893558))) (node (node (node (lf 56628540153895) (lf 116554944118856) (lf 56628540153895) (lf 56628540153895)) (node (lf 1957999) (lf 118753162035236) (lf 1957999) (lf 1957999)) (lf 126455380754443) (lf 11543429160)) (node (node (lf 139650863194294) (lf 1035944469373567060) (lf 139650863194294) (lf 139650863194294)) (lf 136905775325369) (lf 139646433263623) (lf 1117015860944044072)) (node (node (lf 1531272257522516036) (lf 1476558860) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3350935) (lf 116553870278680) (lf 1035947772606201946)) (node (node (lf 140202833862875) (lf 122052099211286) (lf 140202833862875) (lf 140202833862875)) (lf 3482023) (lf 100066027700278) (lf 136352327729224)))) (node (node (node (node (lf 221195) (lf 1144030866470584404) (lf 221195) (lf 221195)) (node (lf 55531981545509) (lf 15569829910) (lf 55531981545509) (lf 55531981545509)) (lf 3441023) (lf 10469687368)) (node (node (lf 7449485359) (lf 1144034160575987784) (lf 7449485359) (lf 7449485359)) (node (lf 132507192107241) (lf 8191327237512327004198) (lf 132507192107241) (lf 132507192107241)) (lf 128655746220043) (lf 12885606440)) (node (node (lf 48933166964805) (lf 1080983764853276758) (lf 48933166964805) (lf 48933166964805)) (lf 1148553160883421374) (lf 123155772080152) (lf 12886310984)) (node (node (lf 48934106505241) (lf 15569436684) (lf 48934106505241) (lf 48934106505241)) (lf 3375445) (lf 1053958868151468056) (lf 981890284097585206))) (node (node (node (lf 48929945346069) (lf 1035951072483262560) (lf 48929945346069) (lf 48929945346069)) (node (lf 1108013067185963174) (lf 118753161773088) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 10469310471) (lf 1035944472997576788)) (node (node (lf 34638307581975) (lf 1144042956669141064) (lf 34638307581975) (lf 34638307581975)) (node (lf 1859795) (lf 999917876880851032) (lf 1859795) (lf 1859795)) (lf 128649974611979) (lf 116553870311464)) (node (node (lf 1495239061920104516) (lf 1117024657037197398) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 3326223) (lf 131948911853592) (lf 123156845822024)) (node (node (lf 1794139) (lf 122052099096596) (lf 1794139) (lf 1794139)) (lf 3318163) (lf 1117015860944044056) (lf 1144014369366540342))) (node (node (node (lf 6375612447) (lf 116553870311496) (lf 6375612447) (lf 6375612447)) (node (lf 131407546245291) (lf 118759604551716) (lf 131407546245291) (lf 131407546245291)) (lf 4832165899) (lf 1117012564825276506)) (node (node (lf 12752142490) (lf 1080983764853276748) (lf 12752142490) (lf 12752142490)) (lf 7986667575) (lf 1035947767908483083) (lf 126450683002920)) (node (node (lf 12396644407632502292552) (lf 9372063005305799114848) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 3244337) (lf 12885491736) (lf 1053958872580833364)) (node (node (lf 15101305051) (lf 118753161953300) (lf 15101305051) (lf 15101305051)) (lf 3457383) (lf 123155772080168) (lf 9371999931821271629878))) (node (node (node (lf 15436529831) (lf 1117009263874179144) (lf 15436529831) (lf 15436529831)) (node (lf 69826438324327) (lf 127558247759908) (lf 69826438324327) (lf 69826438324327)) (lf 139649520484363) (lf 128654404042792)) (node (node (lf 1581240) (lf 981901273710936148) (lf 1581240) (lf 1581240)) (lf 1121531563521802424) (lf 1117019159478976523) (lf 1144040757645852712)) (node (node (lf 1098999269854716114) (lf 91262015406092) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3227975) (lf 6711476248) (lf 1144034163663290458)) (node (node (lf 17047486687) (lf 91264163037206) (lf 17047486687) (lf 17047486687)) (lf 3473779) (lf 1008906382558887990) (lf 119859653066828)))) (node (node (node (node (lf 147339658502154) (lf 126456722931798) (lf 147339658502154) (lf 147339658502154)) (node (lf 195719848296484) (lf 127558247759894) (lf 195719848296484) (lf 195719848296484)) (lf 10469179403) (lf 126454307012680)) (node (node (lf 167129056133160) (lf 1080987063388209224) (lf 167129056133160) (lf 167129056133160)) (node (lf 16175186152) (lf 122058139484208) (lf 16175186152) (lf 16175186152)) (lf 116553870278667) (lf 128655746220072)) (node (node (lf 1477229061658452036) (lf 1035951066443415638) (lf 1477229061658452036) (lf 1477229061658452036)) (lf 3318163) (lf 131951865233432) (lf 119859653738586)) (node (node (lf 53332287332377) (lf 118753161674764) (lf 53332287332377) (lf 53332287332377)) (lf 3490133) (lf 123151745466392) (lf 1116998272918945846))) (node (node (node (lf 1261056275853262868) (lf 1144037463540351072) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 136355549880550) (lf 12348686368) (lf 136355549880550) (lf 136355549880550)) (lf 12886179851) (lf 1144030864054665300)) (node (node (lf 1107989974287311026) (lf 981901273039798348) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 2040053) (lf 118753162035268) (lf 2040053) (lf 2040053)) (lf 1008922871206674443) (lf 6711509032)) (node (node (lf 5436465227) (lf 8486511200076538052698) (lf 5436465227) (lf 5436465227)) (lf 3408153) (lf 11543314456) (lf 136350985551944)) (node (node (lf 1558297154224275530) (lf 118753161674772) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3473761) (lf 139646433263640) (lf 8634031089679745056822))) (node (node (node (lf 6375858207) (lf 6711509064) (lf 6375858207) (lf 6375858207)) (node (lf 1071986469458690250) (lf 5369266212) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 100067101294603) (lf 1144037461124431968)) (node (node (lf 69823216672815) (lf 1144037459110920268) (lf 69823216672815) (lf 69823216672815)) (lf 17114783975) (lf 1035951066443415563) (lf 139646433148968)) (node (node (lf 5839167571) (lf 9150639029324633423974) (lf 5839167571) (lf 5839167571)) (lf 3506485) (lf 119859653066776) (lf 123156845822038)) (node (node (lf 15101304989) (lf 118753162035220) (lf 15101304989) (lf 15101304989)) (lf 3457387) (lf 11544002636) (lf 116561118134344))) (node (node (node (lf 162730472685604) (lf 6711590984) (lf 162730472685604) (lf 162730472685604)) (node (lf 140203907735787) (lf 101166210383910) (lf 140203907735787) (lf 140203907735787)) (lf 1035927976698888203) (lf 105565330522152)) (node (node (lf 6644392003) (lf 8486511196778003169364) (lf 6644392003) (lf 6644392003)) (lf 16376496348) (lf 1144042956669141003) (lf 1144046255204073512)) (node (node (lf 48934106488855) (lf 4563566604) (lf 48934106488855) (lf 48934106488855)) (lf 3457353) (lf 136347495497752) (lf 1144037462198173792)) (node (node (lf 1585320401054597152) (lf 4698013718) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3408249) (lf 12886179916) (lf 128655746220108))))) (node (node (node (node (node (lf 548875) (lf 981901279884951636) (lf 548875) (lf 548875)) (node (lf 6913040483) (lf 12348686358) (lf 6913040483) (lf 6913040483)) (lf 3539321) (lf 12886179940)) (node (node (lf 15839109290) (lf 139646433149000) (lf 15839109290) (lf 15839109290)) (node (lf 139654084813030) (lf 1071957877524906022) (lf 139654084813030) (lf 139654084813030)) (lf 12885606411) (lf 100062269456424)) (node (node (lf 55531042086981) (lf 1144030862041186388) (lf 55531042086981) (lf 55531042086981)) (lf 1720444884026638398) (lf 100066027552792) (lf 100067101556790)) (node (node (lf 48934106603593) (lf 122052099080204) (lf 48934106603593) (lf 48934106603593)) (lf 3440973) (lf 6711509016) (lf 1117019162968784998))) (node (node (node (lf 5704458261) (lf 1008926176184107098) (lf 5704458261) (lf 5704458261)) (node (lf 13208400242012121219142) (lf 15569551392) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 119852807421963) (lf 116558702215244)) (node (node (lf 1499315) (lf 136347495727176) (lf 1499315) (lf 1499315)) (node (lf 811059) (lf 12348604484) (lf 811059) (lf 811059)) (lf 126450682888203) (lf 5771952168)) (node (node (lf 1786059) (lf 136347495727190) (lf 1786059) (lf 1786059)) (lf 3178765) (lf 4832165912) (lf 131954281644144)) (node (node (lf 53332287234073) (lf 12348588044) (lf 53332287234073) (lf 53332287234073)) (lf 3490135) (lf 1008926169741606936) (lf 981884780365283382))) (node (node (node (lf 14631010459) (lf 139650862661732) (lf 14631010459) (lf 14631010459)) (node (lf 1925227) (lf 999917870841004064) (lf 1925227) (lf 1925227)) (lf 119857237147659) (lf 131951865233494)) (node (node (lf 136352328261814) (lf 123151745466444) (lf 136352328261814) (lf 136352328261814)) (node (lf 8121147479) (lf 127557845057606) (lf 8121147479) (lf 8121147479)) (lf 123151745466379) (lf 1008922871206674472)) (node (node (lf 6375989323) (lf 9150639022727563657306) (lf 6375989323) (lf 6375989323)) (lf 3211553) (lf 123156845821976) (lf 128654404042828)) (node (node (lf 122610245066955) (lf 12348604436) (lf 122610245066955) (lf 122610245066955)) (lf 3424613) (lf 11544002600) (lf 1116992771199778870))) (node (node (node (lf 6778331173) (lf 116554004594760) (lf 6778331173) (lf 6778331173)) (node (lf 15906726061) (lf 122052099489828) (lf 15906726061) (lf 15906726061)) (lf 119858310889483) (lf 11543314472)) (node (node (lf 17114341567) (lf 1117024657037197388) (lf 17114341567) (lf 17114341567)) (lf 25233924214) (lf 128649974808587) (lf 1035951066443415592)) (node (node (lf 1744981) (lf 9372063014101892137072) (lf 1744981) (lf 1744981)) (lf 3522871) (lf 136352327729176) (lf 139649520484438)) (node (node (lf 53332690034719) (lf 127553683800086) (lf 53332690034719) (lf 53332690034719)) (lf 3408241) (lf 126455381196902) (lf 126456722931784)))) (node (node (node (node (lf 319495) (lf 1053958873923010644) (lf 319495) (lf 319495)) (node (lf 7181492323) (lf 118753161936918) (lf 7181492323) (lf 7181492323)) (lf 3359103) (lf 136352328024184)) (node (node (lf 3288719403) (lf 1053962166686400584) (lf 3288719403) (lf 3288719403)) (node (lf 202317723713616) (lf 1044946175365038118) (lf 202317723713616) (lf 202317723713616)) (lf 12885721099) (lf 12885491752)) (node (node (lf 98531217785703672605851654) (lf 119853479051350) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 140204243271902) (lf 116558702215192) (lf 1053942379906416694)) (node (node (lf 66526963769431) (lf 3221405708) (lf 66526963769431) (lf 66526963769431)) (lf 3211601) (lf 116554004594712) (lf 105565330669622))) (node (node (node (lf 84022336846697872777953286) (lf 1080983770222166106) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 131407277777063) (lf 4563796000) (lf 131407277777063) (lf 131407277777063)) (lf 126450682494987) (lf 131951865233484)) (node (node (lf 303125) (lf 1144040757645852744) (lf 303125) (lf 303125)) (node (lf 2023651) (lf 130854232637510) (lf 2023651) (lf 2023651)) (lf 119852807847947) (lf 131948912115752)) (node (node (lf 44535388921869) (lf 1144040757645852758) (lf 44535388921869) (lf 44535388921869)) (lf 3211535) (lf 123151745089560) (lf 116559775957064)) (node (node (lf 15034163412) (lf 12348211220) (lf 15034163412) (lf 15034163412)) (lf 3440987) (lf 1144034160575987736) (lf 1053942375476953142))) (node (node (node (lf 14765236378) (lf 1144042961098489962) (lf 14765236378) (lf 14765236378)) (node (lf 1630363545429098538) (lf 12348588068) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 128653330300939) (lf 1035947771532460122)) (node (node (lf 12819259547) (lf 136347495612492) (lf 12819259547) (lf 12819259547)) (node (lf 8523800631) (lf 130857453862992) (lf 8523800631) (lf 8523800631)) (lf 136347495612427) (lf 119852807929896)) (node (node (lf 62127843418185) (lf 1144037459110953056) (lf 62127843418185) (lf 62127843418185)) (lf 3457321) (lf 139649520484376) (lf 981901278542774356)) (node (node (lf 999920078253867162) (lf 118753161936916) (lf 999920078253867162) (lf 999920078253867162)) (lf 3359079) (lf 116558702215208) (lf 1144014369366769718))) (node (node (node (lf 88859811084653856798556166) (lf 1035944469373550664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62129856929895) (lf 122052099571748) (lf 62129856929895) (lf 62129856929895)) (lf 128654404042763) (lf 119858310889512)) (node (node (lf 12953567416) (lf 1053958868151484500) (lf 12953567416) (lf 12953567416)) (lf 136904835801273) (lf 139646433263627) (lf 131948912345128)) (node (node (lf 1531272257522515988) (lf 84664140333068) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3547567) (lf 5771952152) (lf 1053962171115716698)) (node (node (lf 15034212570) (lf 15569551382) (lf 15034212570) (lf 15034212570)) (lf 3359091) (lf 954863187030343734) (lf 139650862661704)))) (node (node (node (node (lf 352267) (lf 119859653066838) (lf 352267) (lf 352267)) (node (lf 195719848542276) (lf 127556905418774) (lf 195719848542276) (lf 195719848542276)) (lf 3473791) (lf 119857237147720)) (node (node (lf 4228243495) (lf 123152013983816) (lf 4228243495) (lf 4228243495)) (node (lf 132507124990184) (lf 1044957170481479718) (lf 132507124990184) (lf 132507124990184)) (lf 131954281152523) (lf 119859653066792)) (node (node (lf 48933703852103) (lf 1117012562409111638) (lf 48933703852103) (lf 48933703852103)) (lf 3195139) (lf 10469802008) (lf 12886310988)) (node (node (lf 66526426882073) (lf 909811792090447884) (lf 66526426882073) (lf 66526426882073)) (lf 3391829) (lf 1117009263874179096) (lf 105565330898998))) (node (node (node (lf 48930482233367) (lf 1053965470992777312) (lf 48930482233367) (lf 48930482233367)) (node (lf 1108016365787996326) (lf 15569649696) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 10469310475) (lf 1053958871507091540)) (node (node (lf 11437512784544503578646) (lf 1117024657037197384) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1859763) (lf 127557845844056) (lf 1859763) (lf 1859763)) (lf 116554004594699) (lf 5771984936)) (node (node (lf 12248998395249496195084) (lf 1144046255204073558) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 3162391) (lf 136347495235608) (lf 11543543880)) (node (node (lf 52232909905995) (lf 15569436692) (lf 52232909905995) (lf 52232909905995)) (lf 3375457) (lf 1144037459110920216) (lf 1035927976699068470))) (node (node (node (lf 2080595991) (lf 5771984968) (lf 2080595991) (lf 2080595991)) (node (lf 130307900137643) (lf 122058139484196) (lf 130307900137643) (lf 130307900137643)) (lf 5100601355) (lf 1144034162589548634)) (node (node (lf 12752076954) (lf 1117012562409111628) (lf 12752076954) (lf 12752076954)) (lf 17114800375) (lf 1053962166686400523) (lf 128649974693928)) (node (node (lf 12396716465226540220488) (lf 1117019159478976612) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 3391797) (lf 12885524504) (lf 1117009267364134996)) (node (node (lf 14832853205) (lf 15569829908) (lf 14832853205) (lf 14832853205)) (lf 3359083) (lf 131951865233448) (lf 9150666024534118629430))) (node (node (node (lf 15436529831) (lf 1144030862041055304) (lf 15436529831) (lf 15436529831)) (node (lf 110620845065368920025317422) (lf 828755801064947750) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 105565330522123) (lf 131952938975272)) (node (node (lf 4765294659) (lf 8855419056655101018196) (lf 4765294659) (lf 4765294659)) (lf 2007277) (lf 1144040757645852683) (lf 1080992560946429992)) (node (node (lf 134155184283858) (lf 93461307097100) (lf 134155184283858) (lf 134155184283858)) (lf 3260743) (lf 126450682888216) (lf 123156845854816)) (node (node (lf 1843297) (lf 91264834125846) (lf 1843297) (lf 1843297)) (lf 3506547) (lf 100066027929654) (lf 123158187999308)))) (node (node (node (node (lf 9961593105864873558022) (lf 128655746220118) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 1892455) (lf 828753601236353050) (lf 1892455) (lf 1892455)) (lf 11542921227) (lf 128653330301000)) (node (node (lf 1369155862660497448) (lf 1117015860944044104) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 16175169768) (lf 118753162035248) (lf 16175169768) (lf 16175169768)) (lf 5771952135) (lf 131954281152552)) (node (node (lf 1663051) (lf 1117015860944044118) (lf 1663051) (lf 1663051)) (lf 3449251) (lf 136349911810072) (lf 123158188621920)) (node (node (lf 66526426865737) (lf 122052099211276) (lf 66526426865737) (lf 66526426865737)) (lf 3539285) (lf 6711590936) (lf 1144019870683217974))) (node (node (node (lf 1269787) (lf 126456722931812) (lf 1269787) (lf 1269787)) (node (lf 16108036326) (lf 15569813536) (lf 16108036326) (lf 16108036326)) (lf 10469572619) (lf 123155772080214)) (node (node (lf 1107986675685277862) (lf 1008922871206674508) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 2007253) (lf 15569911876) (lf 2007253) (lf 2007253)) (lf 1035944469373550603) (lf 131948912148520)) (node (node (lf 5436465223) (lf 8855446081551400173658) (lf 5436465223) (lf 5436465223)) (lf 3522841) (lf 11543347224) (lf 139649520484424)) (node (node (lf 1558297154224275482) (lf 15569551380) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3490145) (lf 1117021358502264856) (lf 9150539923744552026166))) (node (node (node (lf 53328528793625) (lf 128649974612040) (lf 53328528793625) (lf 53328528793625)) (node (lf 1071986469458690218) (lf 118753161936932) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 12886310923) (lf 131951865233508)) (node (node (lf 69823216672799) (lf 136347495727180) (lf 69823216672799) (lf 69823216672799)) (lf 17114783927) (lf 1053965465221333003) (lf 1053962166686400552)) (node (node (lf 6107603027) (lf 9150666050922397696102) (lf 6107603027) (lf 6107603027)) (lf 3522869) (lf 12885721112) (lf 11543543894)) (node (node (lf 14832803997) (lf 15569911828) (lf 14832803997) (lf 14832803997)) (lf 3506539) (lf 116559776546900) (lf 12885606472))) (node (node (node (lf 1400875) (lf 126450683002952) (lf 1400875) (lf 1400875)) (node (lf 140203907735783) (lf 101166210400294) (lf 140203907735783) (lf 140203907735783)) (lf 1116992771199516683) (lf 100060390408232)) (node (node (lf 46734412128323) (lf 8855446078252865290324) (lf 46734412128323) (lf 46734412128323)) (lf 2089087) (lf 1117024657037197323) (lf 105565331488822)) (node (node (lf 52232641372183) (lf 4697784332) (lf 52232641372183) (lf 52232641372183)) (lf 3490121) (lf 139646433034264) (lf 128654404042852)) (node (node (lf 123709958095064) (lf 5369102358) (lf 123709958095064) (lf 123709958095064)) (lf 3424633) (lf 116561118724180) (lf 131954281152588))))) (node (node (node (node (node (lf 548883) (lf 1008922877649223764) (lf 548883) (lf 548883)) (node (lf 7181475939) (lf 118759604551702) (lf 7181475939) (lf 7181475939)) (lf 3187075) (lf 126456723374182)) (node (node (lf 15839109290) (lf 1008926169741606984) (lf 15839109290) (lf 15839109290)) (node (lf 139654017663206) (lf 91264163282982) (lf 139654017663206) (lf 139654017663206)) (lf 119859653066763) (lf 1035927976698888232)) (node (node (lf 11953868503918762827842) (lf 9150639019429028773972) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 140204310388927) (lf 12886179864) (lf 981884785868357686)) (node (node (lf 66526426882133) (lf 15569420300) (lf 66526426882133) (lf 66526426882133)) (lf 3457357) (lf 128649974611992) (lf 1117021361992040554))) (node (node (node (lf 47830433718291) (lf 119859653148762) (lf 47830433718291) (lf 47830433718291)) (node (lf 13208400242012121219110) (lf 101166210138144) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 123151744958475) (lf 10469687372)) (node (node (lf 417829) (lf 139646433263688) (lf 417829) (lf 417829)) (node (lf 679987) (lf 12348686404) (lf 679987) (lf 679987)) (lf 128649974579211) (lf 123151745351720)) (node (node (lf 1917131) (lf 139646433263702) (lf 1917131) (lf 1917131)) (lf 3195149) (lf 5100601368) (lf 136352328155256)) (node (node (lf 66526963769369) (lf 999910174259494924) (lf 66526963769369) (lf 66526963769369)) (lf 3539287) (lf 1053962166686400536) (lf 1008906378532159542))) (node (node (node (lf 1286298) (lf 1117019164310962278) (lf 1286298) (lf 1286298)) (node (lf 61030076801099) (lf 127558247759904) (lf 61030076801099) (lf 61030076801099)) (lf 123155772080139) (lf 136349911810134)) (node (node (lf 16644513974) (lf 6711590988) (lf 16644513974) (lf 16644513974)) (node (lf 8121147447) (lf 127558247759942) (lf 8121147447) (lf 8121147447)) (lf 6711590923) (lf 116554944118824)) (node (node (lf 7449862223) (lf 9371999951612480929882) (lf 7449862223) (lf 7449862223)) (lf 3227943) (lf 11543543832) (lf 136350985551948)) (node (node (lf 122610245066907) (lf 12348686356) (lf 122610245066907) (lf 122610245066907)) (lf 3457381) (lf 100066027552808) (lf 8634058111277509328950))) (node (node (node (lf 56627600613411) (lf 981901273039798344) (lf 56627600613411) (lf 56627600613411)) (node (lf 16175177901) (lf 15569829924) (lf 16175177901) (lf 16175177901)) (lf 123156845821963) (lf 11543347240)) (node (node (lf 140200686117047) (lf 1144050653250650188) (lf 140200686117047) (lf 140200686117047)) (lf 206716307161176) (lf 131948912345099) (lf 1053965465221333032)) (node (node (lf 48933972369477) (lf 16441966612) (lf 48933972369477) (lf 48933972369477)) (lf 3211583) (lf 139650862661656) (lf 1008926174841929818)) (node (node (lf 69825498701911) (lf 91262015504406) (lf 69825498701911) (lf 69825498701911)) (lf 3441009) (lf 136350985846904) (lf 128655746220104)))) (node (node (node (node (lf 581639) (lf 1080980471687282772) (lf 581639) (lf 581639)) (node (lf 7181459491) (lf 15569813526) (lf 7181459491) (lf 7181459491)) (lf 3383707) (lf 10469605448)) (node (node (lf 3288719399) (lf 1080983764853276744) (lf 3288719399) (lf 3288719399)) (node (lf 202317723713584) (lf 972868784883367974) (lf 202317723713584) (lf 202317723713584)) (lf 126456722931723) (lf 12885524520)) (node (node (lf 98531217821735768159698950) (lf 1035947767908483158) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 140204243271870) (lf 10469687320) (lf 1116992774689718326)) (node (node (lf 53332287348761) (lf 12348211212) (lf 53332287348761) (lf 53332287348761)) (lf 3244369) (lf 1008922871206674456) (lf 954868686333313078))) (node (node (node (lf 84023517438318590189256710) (lf 1117012567241195610) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1108016365787996386) (lf 4698013728) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 128649974185995) (lf 981901277469032532)) (node (node (lf 169328146415636) (lf 1080992560946430024) (lf 169328146415636) (lf 169328146415636)) (node (lf 2023635) (lf 118759604551760) (lf 2023635) (lf 2023635)) (lf 6711509003) (lf 136347495497768)) (node (node (lf 42336231399437) (lf 1080992560946430038) (lf 42336231399437) (lf 42336231399437)) (lf 3244303) (lf 6711214104) (lf 11543429192)) (node (node (lf 16644833497) (lf 4697800724) (lf 16644833497) (lf 16644833497)) (lf 3473755) (lf 123152013983768) (lf 1080963973643829302))) (node (node (node (lf 1802397) (lf 1117024661869101168) (lf 1802397) (lf 1802397)) (node (lf 1630363545428901930) (lf 12348604452) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 136349911810059) (lf 1053962170041974874)) (node (node (lf 12819194011) (lf 139646433149004) (lf 12819194011) (lf 12819194011)) (node (lf 7986798679) (lf 1071984269562069086) (lf 7986798679) (lf 7986798679)) (lf 1008926169741606923) (lf 123151745466408)) (node (node (lf 62128917192781) (lf 9150639026026098540640) (lf 62128917192781) (lf 62128917192781)) (lf 3178801) (lf 100060390408216) (lf 1008922876307046484)) (node (node (lf 999920078253801626) (lf 15569813524) (lf 999920078253801626) (lf 999920078253801626)) (lf 3408231) (lf 10469687336) (lf 9150620988537844842550))) (node (node (node (lf 1491111) (lf 1053958868151468104) (lf 1491111) (lf 1491111)) (node (lf 69826572574827) (lf 15569911844) (lf 69826572574827) (lf 69826572574827)) (lf 131952938975243) (lf 123156845821992)) (node (node (lf 12953567416) (lf 1117009263874195540) (lf 12953567416) (lf 12953567416)) (lf 1121531563521933528) (lf 1053968763756265483) (lf 136347495727144)) (node (node (lf 1531270608053633044) (lf 2147647500) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3195205) (lf 119852807815192) (lf 1080983768879988826)) (node (node (lf 139653010940122) (lf 101166210138134) (lf 139653010940122) (lf 139653010940122)) (lf 3391859) (lf 100066027814966) (lf 116561118134348)))) (node (node (node (node (lf 614411) (lf 123158187999318) (lf 614411) (lf 614411)) (node (lf 195719848542244) (lf 15569911830) (lf 195719848542244) (lf 195719848542244)) (lf 3506559) (lf 123155772080200)) (node (node (lf 7449468967) (lf 1035951066443415624) (lf 7449468967) (lf 7449468967)) (node (lf 132507124990184) (lf 12348588080) (lf 132507124990184) (lf 132507124990184)) (lf 136352327729163) (lf 123158187999272)) (node (node (lf 48933703852101) (lf 1144034160575987798) (lf 48933703852101) (lf 48933703852101)) (lf 3227907) (lf 126454307012632) (lf 116561118855252)) (node (node (lf 53332287332425) (lf 3221487628) (lf 53332287332425) (lf 53332287332425)) (lf 3424597) (lf 1144030862041055256) (lf 1053947878135644214))) (node (node (node (lf 48930482233365) (lf 1080987068757049440) (lf 48930482233365) (lf 48930482233365)) (node (lf 1108016365720846502) (lf 12348588064) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 11544002571) (lf 1080980469271363668)) (node (node (lf 11437512780695877238806) (lf 1144046255204073544) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1728691) (lf 15569829956) (lf 1728691) (lf 1728691)) (lf 981901273039798283) (lf 119852807847976)) (node (node (lf 1495239061920104460) (lf 1144050653250650198) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 3227927) (lf 139646432772120) (lf 128654404042824)) (node (node (lf 52232909840411) (lf 127553683800084) (lf 52232909840411) (lf 52232909840411)) (lf 3408225) (lf 128649974808600) (lf 1116992771199696950))) (node (node (node (lf 6375596059) (lf 119852807848008) (lf 6375596059) (lf 6375596059)) (node (lf 131407411962027) (lf 15570763812) (lf 131407411962027) (lf 131407411962027)) (lf 119852807553035) (lf 1035951070067343456)) (node (node (lf 11946770586) (lf 123152013983820) (lf 11946770586) (lf 11946770586)) (lf 16712130791) (lf 1117012562409111563) (lf 131948912230440)) (node (node (lf 12396716473473078771784) (lf 1117021358502264932) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 3424565) (lf 116561118134296) (lf 1144030865128407124)) (node (node (lf 14832853149) (lf 111056043720724) (lf 14832853149) (lf 14832853149)) (lf 3391851) (lf 12886311068) (lf 9372062982216054931510))) (node (node (node (lf 15436529831) (lf 119852807929928) (lf 15436529831) (lf 15436529831)) (node (lf 110621361574202983892762670) (lf 101166210220070) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 981884780365135883) (lf 136350985551912)) (node (node (lf 5033730115) (lf 9150566961834990714964) (lf 5033730115) (lf 5033730115)) (lf 2007261) (lf 1080992560946429963) (lf 1117021358502264872)) (node (node (lf 134155184308437) (lf 3221389324) (lf 134155184308437) (lf 134155184308437)) (lf 3293511) (lf 128649974579224) (lf 1053965469650600032)) (node (node (lf 53332689952801) (lf 972868784883023894) (lf 53332689952801) (lf 53332689952801)) (lf 3252619) (lf 1080963976596946998) (lf 12885721164)))) (node (node (node (node (lf 1543675923) (lf 131954281152598) (lf 1543675923) (lf 1543675923)) (node (lf 61029808365607) (lf 1044926383350136858) (lf 61029808365607) (lf 61029808365607)) (lf 4832034827) (lf 131951865233480)) (node (node (lf 1369155862660497448) (lf 1144037459110920264) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 974947) (lf 999917870841004080) (lf 974947) (lf 974947)) (lf 5771952139) (lf 136352327729192)) (node (node (lf 58829979623499) (lf 1144037459110920278) (lf 58829979623499) (lf 58829979623499)) (lf 3482023) (lf 139648446742552) (lf 12886311012)) (node (node (lf 48933972287513) (lf 101166210138124) (lf 48933972287513) (lf 48933972287513)) (lf 3359063) (lf 126450683002904) (lf 100060658991158))) (node (node (node (lf 1270031589404983306) (lf 128655746220132) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 16644907238) (lf 15569829920) (lf 16644907238) (lf 16644907238)) (lf 10469605387) (lf 10469802070)) (node (node (lf 1107989974220161190) (lf 116554944118860) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2023543) (lf 127557845057604) (lf 2023543) (lf 2023543)) (lf 1053958868151468043) (lf 136347495530536)) (node (node (lf 6376005711) (lf 9150593986731289870426) (lf 6376005711) (lf 6376005711)) (lf 3162395) (lf 116559775957016) (lf 11543429196)) (node (node (lf 1558297154224209946) (lf 972868784883023892) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3514795) (lf 1144042956669141016) (lf 981884780365398070))) (node (node (node (lf 158331889238040) (lf 131948912148552) (lf 158331889238040) (lf 158331889238040)) (node (lf 1071986469458493610) (lf 122052099473444) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 11543314443) (lf 1117021360918298730)) (node (node (lf 1432179319744348190) (lf 139646433263692) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 16577781943) (lf 1117015860944044043) (lf 1080983764853276712)) (node (node (lf 6107619411) (lf 9372063008604333998182) (lf 6107619411) (lf 6107619411)) (lf 3359031) (lf 126456722931736) (lf 126455380754518)) (node (node (lf 1826911) (lf 999917870841004052) (lf 1826911) (lf 1826911)) (lf 3285391) (lf 11544002646) (lf 119859653066824))) (node (node (node (lf 15772000427) (lf 128649974693960) (lf 15772000427) (lf 15772000427)) (node (lf 140203773485287) (lf 909828290939273254) (lf 140203773485287) (lf 140203773485287)) (lf 12885491719) (lf 100060658843688)) (node (node (lf 46734412161093) (lf 9150593983432754987092) (lf 46734412161093) (lf 46734412161093)) (lf 1720444884563640414) (lf 1144050653250650123) (lf 100067101442102)) (node (node (lf 103367511432038939215151126) (lf 111055640625164) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195211) (lf 116553870311448) (lf 131952938975332)) (node (node (lf 15101313244) (lf 118753161773078) (lf 15101313244) (lf 15101313244)) (lf 3449251) (lf 12886179926) (lf 136352327729228))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 116561118265428) (lf 9518817198302440800262) (lf 9518817198302440800262)) (node (lf 6778806339) (lf 122058139484182) (lf 6778806339) (lf 6778806339)) (lf 3219847) (lf 128655746629738)) (node (node (lf 15839109290) (lf 119853479051336) (lf 15839109290) (lf 15839109290)) (node (lf 1974385) (lf 972868784883269670) (lf 1974385) (lf 1974385)) (lf 123158187999243) (lf 1080963973643681832)) (node (node (lf 56630687899719) (lf 9371999948313946046548) (lf 56630687899719) (lf 56630687899719)) (lf 140204310257855) (lf 10469572632) (lf 1008906383632629814)) (node (node (lf 48934106603545) (lf 130849265844236) (lf 48934106603545) (lf 48934106603545)) (lf 3490125) (lf 131948912148504) (lf 1144042959756312682))) (node (node (node (lf 47830836387863) (lf 1035947773948379226) (lf 47830836387863) (lf 47830836387863)) (node (lf 131407277777123) (lf 127554489204768) (lf 131407277777123) (lf 131407277777123)) (lf 6711083015) (lf 119857237147724)) (node (node (lf 417813) (lf 1053968763756265544) (lf 417813) (lf 417813)) (node (lf 1666396739890462770) (lf 130854232637508) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 131948912115723) (lf 6711476264)) (node (node (lf 15705260235) (lf 1053968763756265558) (lf 15705260235) (lf 15705260235)) (lf 3326221) (lf 116553870016536) (lf 139650863038590)) (node (node (lf 66526426767385) (lf 118753162035212) (lf 66526426767385) (lf 66526426767385)) (lf 3359067) (lf 1080983764853276696) (lf 100062269603894))) (node (node (node (lf 14765236378) (lf 1144040762075234406) (lf 14765236378) (lf 14765236378)) (node (lf 58830516477995) (lf 130857453862944) (lf 58830516477995) (lf 58830516477995)) (lf 10469801995) (lf 1008926173768187994)) (node (node (lf 136352328261814) (lf 126450683002956) (lf 136352328261814) (lf 136352328261814)) (node (lf 8523800679) (lf 1071984268219891786) (lf 8523800679) (lf 8523800679)) (lf 126450683002891) (lf 1080980466318344232)) (node (node (lf 53331750412361) (lf 9150666044325327929434) (lf 53331750412361) (lf 53331750412361)) (lf 3309863) (lf 128654404042776) (lf 139649520484428)) (node (node (lf 122610245001371) (lf 111055641018388) (lf 122610245001371) (lf 122610245001371)) (lf 3506533) (lf 12886179880) (lf 8855419040162426601526))) (node (node (node (lf 56628003282983) (lf 1008922871206674504) (lf 56628003282983) (lf 56628003282983)) (node (lf 131957302050988) (lf 999910174259494948) (lf 131957302050988) (lf 131957302050988)) (lf 11543543819) (lf 116559775957032)) (node (node (lf 17114325175) (lf 1008922871206690900) (lf 17114325175) (lf 17114325175)) (lf 25233924184) (lf 136347495727115) (lf 1080987063388209192)) (node (node (lf 46734814781461) (lf 16443572408) (lf 46734814781461) (lf 46734814781461)) (lf 3309887) (lf 5100863512) (lf 119858310971482)) (node (node (lf 69825364451415) (lf 118753161674774) (lf 69825364451415) (lf 69825364451415)) (lf 3457393) (lf 105565331357750) (lf 131954281152584)))) (node (node (node (node (lf 106507) (lf 1117009268706312276) (lf 106507) (lf 106507)) (node (lf 15772475619) (lf 118753161953302) (lf 15772475619) (lf 15772475619)) (lf 3408255) (lf 116558702215240)) (node (node (lf 4228259887) (lf 1117012562409111624) (lf 4228259887) (lf 4228259887)) (node (lf 202317723467824) (lf 127554489548838) (lf 202317723467824) (lf 202317723467824)) (lf 128655746220039) (lf 116561118134312)) (node (node (lf 44535120453701) (lf 1053962166686400598) (lf 44535120453701) (lf 44535120453701)) (lf 140204243140798) (lf 119857237147672) (lf 1144014372453990454)) (node (node (lf 66526426882121) (lf 118753161560076) (lf 66526426882121) (lf 66526426882121)) (lf 3342673) (lf 116554944118808) (lf 105565330784310))) (node (node (node (lf 18143619768341) (lf 123158188032096) (lf 18143619768341) (lf 18143619768341)) (node (lf 1071984270166999206) (lf 5369102368) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 136347495104523) (lf 116558702346324)) (node (node (lf 1499191) (lf 1117021358502264904) (lf 1499191) (lf 1499191)) (node (lf 2023603) (lf 130854232637520) (lf 2023603) (lf 2023603)) (lf 126450682920971) (lf 139646433034280)) (node (node (lf 44535388872717) (lf 1117021358502264918) (lf 44535388872717) (lf 44535388872717)) (lf 3293455) (lf 128649974317080) (lf 119858310889544)) (node (node (lf 136354476007636) (lf 118753161560084) (lf 136354476007636) (lf 136354476007636)) (lf 3490139) (lf 1080987063388209176) (lf 1116992771199664182))) (node (node (node (lf 2214846487) (lf 1144050657679884408) (lf 2214846487) (lf 2214846487)) (node (lf 1630361895557480490) (lf 12348686372) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 12885229579) (lf 1080983767806247002)) (node (node (lf 12752142506) (lf 1008926169741606988) (lf 12752142506) (lf 12752142506)) (lf 7986798647) (lf 119853479051275) (lf 6711590952)) (node (node (lf 62128917192777) (lf 9150666047623862812768) (lf 62128917192777) (lf 62128917192777)) (lf 3211569) (lf 1116992771199516696) (lf 116559776088148)) (node (node (lf 990912328639266970) (lf 5369282580) (lf 990912328639266970) (lf 990912328639266970)) (lf 3424615) (lf 119857237147688) (lf 9150639002936354357302))) (node (node (node (lf 1884327) (lf 1080980466318344264) (lf 1884327) (lf 1884327)) (node (lf 69826572574823) (lf 999917870841004068) (lf 69826572574823) (lf 69826572574823)) (lf 136350985551883) (lf 11543543848)) (node (node (lf 1581246) (lf 1144030862041071700) (lf 1581246) (lf 1581246)) (lf 1121531563521933496) (lf 1080990361923141643) (lf 1117019159478976552)) (node (node (lf 1531272257522401300) (lf 2416082956) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3211591) (lf 123151745351704) (lf 1117012565899018330)) (node (node (lf 139653010940122) (lf 91264028819478) (lf 139653010940122) (lf 139653010940122)) (lf 3424627) (lf 981884784794615862) (lf 12885606476)))) (node (node (node (node (lf 17985282058) (lf 12885721174) (lf 17985282058) (lf 17985282058)) (node (lf 1603336999258325028) (lf 999917870841004054) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 10469179399) (lf 10469802056)) (node (node (lf 62125695688745) (lf 1053965465221333064) (lf 62125695688745) (lf 62125695688745)) (node (lf 16175186156) (lf 12348686384) (lf 16175186156) (lf 16175186156)) (lf 139650862661643) (lf 12885721128)) (node (node (lf 12101460473106039095364) (lf 123152013983830) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 3293443) (lf 128653330300952) (lf 12886310998)) (node (node (lf 66526963769429) (lf 15569518604) (lf 66526963769429) (lf 66526963769429)) (lf 3473749) (lf 119852807929880) (lf 1080969475899916342))) (node (node (node (lf 10330573015638421454868) (lf 1117015865776078944) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 136905372803303) (lf 12348604448) (lf 136905372803303) (lf 136905372803303)) (lf 100066027552779) (lf 1117009266290393172)) (node (node (lf 105015777091751) (lf 1144050653250650184) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108019663920054450) (lf 130849266253892) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1008922871206674439) (lf 123151745384488)) (node (node (lf 1495237412451287052) (lf 1008926170010091610) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3277079) (lf 12886310936) (lf 131952938975304)) (node (node (lf 50033349713947) (lf 12348325908) (lf 50033349713947) (lf 50033349713947)) (lf 3440993) (lf 136347495727128) (lf 8265096208204882935862))) (node (node (node (lf 6375596055) (lf 123151745384520) (lf 6375596055) (lf 6375596055)) (node (lf 131407411765419) (lf 130854232637476) (lf 131407411765419) (lf 131407411765419)) (lf 123151745089547) (lf 1080987066341130336)) (node (node (lf 1564735) (lf 1117015860944044108) (lf 1564735) (lf 1564735)) (lf 16712130743) (lf 123152013983755) (lf 136347495612456)) (node (node (lf 1728595) (lf 1144042956669141092) (lf 1728595) (lf 1728595)) (lf 3473717) (lf 12885606424) (lf 119858310889558)) (node (node (lf 15101305045) (lf 127556905418772) (lf 15101305045) (lf 15101305045)) (lf 3441003) (lf 11544002632) (lf 12885524552))) (node (node (node (lf 26940786663461) (lf 123151745466440) (lf 26940786663461) (lf 26940786663461)) (node (lf 132507192090855) (lf 855785095410728998) (lf 132507192090855) (lf 132507192090855)) (lf 1008906378532012043) (lf 139649520484392)) (node (node (lf 5033746499) (lf 1008922871475208276) (lf 5033746499) (lf 5033746499)) (lf 1941725) (lf 1117021358502264843) (lf 1117024657037197352)) (node (node (lf 52232775720983) (lf 12348194828) (lf 52232775720983) (lf 52232775720983)) (lf 3408201) (lf 131948912115736) (lf 1117015864433901664)) (node (node (lf 1585320401457315920) (lf 4563795990) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375481) (lf 12886179912) (lf 126456722931788)))) (node (node (node (node (lf 1812111379) (lf 136352327729238) (lf 1812111379) (lf 1812111379)) (node (lf 56631493189671) (lf 999900282681540634) (lf 56631493189671) (lf 56631493189671)) (lf 5100470283) (lf 136349911810120)) (node (node (lf 1466419) (lf 128649974808648) (lf 1466419) (lf 1466419)) (node (lf 974931) (lf 104465953226814) (lf 974931) (lf 974931)) (lf 123151745351691) (lf 5100863528)) (node (node (lf 99739700883462732043010058) (lf 126450683117654) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3514795) (lf 11543052312) (lf 126456723505254)) (node (node (lf 66526426865689) (lf 909820588183601164) (lf 66526426865689) (lf 66526426865689)) (lf 3408215) (lf 136347495612440) (lf 954863182198407222))) (node (node (node (lf 10404368998033136959498) (lf 131954281152612) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 136355549880550) (lf 127556905418784) (lf 136355549880550) (lf 136355549880550)) (lf 116558702215179) (lf 126454307012694)) (node (node (lf 136902151184567) (lf 1080980466318344268) (lf 136902151184567) (lf 136902151184567)) (node (lf 8523817079) (lf 127556905418822) (lf 8523817079) (lf 8523817079)) (lf 1117009263874179083) (lf 116554004594728)) (node (node (lf 7449747535) (lf 1117012562409193562) (lf 7449747535) (lf 7449747535)) (lf 3244315) (lf 11543429144) (lf 119858310889548)) (node (node (lf 1558295504352788506) (lf 118753161773076) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375461) (lf 1117024657037197336) (lf 1008906378532274230))) (node (node (node (lf 2617548835) (lf 136347495530568) (lf 2617548835) (lf 2617548835)) (node (lf 1062978719843958954) (lf 15569813540) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 11543347211) (lf 100067101294632)) (node (node (lf 1432213954964602910) (lf 1117019159478976588) (lf 1432213954964602910) (lf 1432213954964602910)) (lf 2039929) (lf 1144037459110920203) (lf 1117012562409111592)) (node (node (lf 14698586323) (lf 9150666053121420951658) (lf 14698586323) (lf 14698586323)) (lf 3408183) (lf 128655746220056) (lf 128654404042838)) (node (node (lf 53332690034775) (lf 127558247759892) (lf 53332690034775) (lf 53332690034775)) (lf 3309935) (lf 119858311430234) (lf 123158187999304))) (node (node (node (lf 15704883371) (lf 131948912230472) (lf 15704883371) (lf 15704883371)) (node (lf 131957436268774) (lf 101166210482214) (lf 131957436268774) (lf 131957436268774)) (lf 12885491723) (lf 981884780365135912)) (node (node (lf 55530505183301) (lf 9371954912317672259668) (lf 55530505183301) (lf 55530505183301)) (lf 1720444884563640382) (lf 10469310488) (lf 100067101474870)) (node (node (lf 1777753) (lf 5368872972) (lf 1777753) (lf 1777753)) (lf 3375437) (lf 5771984920) (lf 136350985551972)) (node (node (lf 15101296856) (lf 12348588054) (lf 15101296856) (lf 15101296856)) (lf 3473785) (lf 119859653607514) (lf 139650862661708))))))
set_option maxRecDepth 524288 in
private def p16963 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7845a483ab075e0e8420a84c7085605742058af301ae11e405f80ec895f2cb4278846909a205fc0d4842b0976008c59f4469965a13c40ea82b905f22cdc27781c109e60054009846904c613b42578b5307b60e1c5a04b3783aa2cb427882b9166d138613082f88947128c0e084f3002200540078b4709b2138459d84bb03a612bc5a284d089c32cb427882b908d2138425d8171055a0bb417c8265047513865a384d908d2128c59684f10572065417c8265095e138427780ff02962ae25a3c46909c2128c5b38b2d09e20ae400a800f05f2099413184af09de13b407f8b4696cf075c59d84ba96cb084c5acc38107ad2d1e0a58b46969f098c17c4b4782662d3c5974b3b968e2d6459d844896b3005400783ad070a12bc0a480fd02652d160a48b49075a0e1409a4b3983a6057c0b84b2d965a0fe45ac4b2d87520dac5a28b39165a13625b1c39307822d8610982a102d12d16270836b002a003c2578b450976040c09b4b4587522d140b94b5f82be05ca5aec04100952d6e1b583b496b3070427982bf09460b940c784c696af07745864b5580fa03525a9c26d04992d4615482f8969f0f4c1bf4b4d872607945a5c3b503ed2d260f081bc968b004400a815702be2d1259fc011002a0174583c15b160e0eaa59ac36d07152cc61fc82e49653075402081ca838307041d683d916522cc459f8b3509d92cc60e083ad07b22cc2594cb29168f13640ec8448968b06fc2684b43824a07320e0cb2909b2070459c81fc966f2cdc17c41c1802200540ee81e909a2131c0ae81c09683005400781350296128a59cc011002a07440eb8b389677004400a81db03aa2ce6268805d09752cce03e825a96532ca41ed8387165b00540078b39095d2ca659684ed16520054009824d04d22ccc1864b2d96762cb459fcb3305f20aa42348b3d80fa033a59dc011002a003c22481db03aa12ec26884af00ba0eb41c28b39826a05242514b2d965a13bc59bc26508d12cb65968b30966b2cbc2704b2b802a003c5954b3196621382599c0e309192cc659784ed04c611a2597c01500260c92596c015001e0f6c1c384af1657053409a4307860e0342594c48d098e0b4c278818b057a0abc0088b2909a20d0e590834307552ca61ee804108910d0e1fd82e48667038c1864325840a093a02ec15b037d005e02e8343002d0c8e192836e803b002400b801d06660c8a593c20f04b10d9e19780dd86ce0372206c1d9009907160e2804288130aec17c440783b60be2202c3c307fb0eac0dc43f5827a0ca21f9c26104f20972141c2830502083c12f4343864a0d0a1f8c12f00310fbe15c82f887d303cc08543a387460a9a1f0c3a703710f7e1dd81f68133023403b8098879f056c07e81688133003c04c401d809e007201ec011007900fe008803e821700340854017801e005a084c00d02110436006810c80d7002c035402d801200b208fc015023d006600780188243005409043c387fa0fba1dec3fd079d0e861fe83a087030ff41e1436b88120e0218ac3f506290ca6202832886b70dac1ad433b86d60cea1ddc3bd07750ebe1de83ae87470ef41d14399877a0e621c3c3bd070d0dee1de837a87b30fa41ec43d187d20f421c2c3e907090de61f48378878b0fa41e24317881a0c5a1e9c40d07a50f2e20683ca86d30da41f043b187620f7a189c40706250db6203836c854f0fcc15343eb87e20a9a18bc3eb054d001e18b8006862b0c5400343138626001a176c2b905d905d615d817482e30aec0b84173857605ca177c2b905dd0bc615c82f086c30b541b04b2584c20a6a1b3c3b106cd0cf60f2875680570c8c202833c803b0074017802a9647018c570437d86de0cd6203837c8037006c19a802c86630cc400d43298652006a1f6c40907da0a9a1f3c00700360f9c189432b8656006a590c15d03be06ea58fc1df12950e3e0ad8168864f0e3c1b483268c67145c011863286970fa41a5431f863e0e6258ec2bf05c52c6e20783a988120ea21fdc3fd07f50cbe197801a96330e8c1de8414872710241c9440b85920794180434d881a102c586434587ea0d12192c4070649026e1a6809a962f2b641df4371842a0d1e1538347077d0cb6196801a869f0fd41b84099802e02641928407069d2c56298826d0a690cd619a83f506590cce202833287cf101c195434180ba006c1f38340868f10341f5431986320d1a589c40f07ab10241ea4b1181320d3600d834d07cf1014194431d863a0f9a587c1dd03f92b6e15f8ada86c709ec186432186420d8a18fc31f08012c3615f830086a710241a94b0b85ae0ae405f82f086c30ae41b04b09857e0b92583c39502d52c16165830086bb10341ae4b0383ee0e4c20483b4960305740dd4aff82b605aa57ec02901650fbe1f782a6872b0ff41ca4afb85a60c3257cc391074f10341d34361846e0bb218dc31b06c202ca57bc391073b10341ce4af580fe034a1aac3fd06a92bce168818d15e300a40be4aef85c207dc1fd83fd076d2bb60c18aeb82b205a21eec0e301a10cde1ee833695d30ae416982f095cf0b4c16c823895cb0b140d282e495c704741264ae185c6085456fc3f9078310241e04add823a06fa56dc2e305fe0fdc56cc40d08152b5e161819305c92b5615882ad00da08c2569c1df02ba06e2567c18902922b3a568c14b029e235a567c107022d) (ReplayFast.packedGroup 6 0x119c59783db070e04dc07f845c8707114c00a800f04ca139459783db070e04dc07f84a686ff13d4132846a849b0bdc0088015049a0e0c0ee837f075a06f42698b5d08690ee60a681f6875b093422982f7075a0e145958447085a07fa1bfc38304c610a40ee824d05ee004400a843508960dfc1c28ad9074e0ee40de84630082106c230815f039e094c26380d308b2035c0718b0508e1106e126849f08a6126422a8447029a07dc0cc841a88ab0bdc0ff444b849a127c1318453002a003c09b844b02061182225c453049a2cac22382f708be07fa1c1c383085110b6126845308be10b425e44298852098c22d4429849a12421c1c24d08a610a42238b2b07060dfc1fd839515b20e9c22584a508ae12a423280e308aa0c3a254c2f70082072c0e682b507ba034406a80d704a6132420584f888af0bdc008801504c6115c25e810300ba134c02081cb0992055c0c08168894b09342298b2b08960dfc1d382f7002200545d6811f08ca098c27c8b4909a51196008801508e22d24231444b849a10d2214c2f7085207ea21ac44b04c610d2214c24d08a6117c2328499085110b621684a489432dcc18f8ad6885b05fc00a800f029603f409a8383072a05bc011842c885305fc00a800f0942052c07e813507060e540b780230851127e22b8466893305fc2298015001e040c09b838307020e545b04465897a098c230445f82fe09342298015001e06a4232845f04c611740a580ff026a0e0c1fd838104260a74170846e88bf005400784a109ce13140a582c3026a117c1704465802a003c25284f7029604d4173845f87f60e0a22bc26309c5111e26d826308c9093622982f700220054007824d093e0f5c1ed83fb070e0ebc5958137026a115c0a584470206117c26f84b9093205c40ab815f037e133224cc17f09322c2426e4457849a115c24fc01500262cbc5a984ea88af114c1268015001e0f5c1ed83d907020e1c2098b2b026e04d40a5845704da12a222bc49f09ae08145e88456893f077417b84a905fa2ef416484cb093207fa22ac2bd05a60b8c237424d88a6004400a800f0026093412783d707b60e041c383af165604dc22a844708be127c0df815d0985111e2238b9909ad127e17b810308be111426684b9023f010408f445f85ee07f222ac011002a07740de845f17a2115c0f48454849b004400a80130542082c10281c109160b64071830d061e09a412683db070e0ebc59581bf08bf117c26b4499893e06a425081030931114e22984ac88bf07a4267445388be098c2588b2f040a0f5c1c08bd108a52dce0118b7297a3018c10a42f183520bc25e7c0e511912f360818b44966b229c455826b1161229e137826d114d178608181010d3d047e0af81ca81eb03d4094811e88f3095c092438d8b86018c2f0436f83b20dca1b6c07d0105041610184a304de11e204ac115025e04ec0798b35012a0dbc1a7836d071a04140cc8150966b04540978187031a041459a81509797061c0c6819311f92e961608203174a0b8a5e4c1b103d52f1e0268042978b071c0214bc387fe0b9a5e0c2c305c90d361a68b1c86e7099417c434b85a60bb219bc041007d00b6170831707ed00061b9834f066e0cb4000802c84670d5c1a58078845f08cc155822e977f0b9c18f8aec977b0afc17e4bbb83a60be25dcc2d305dd2ede1018212976b0b5c05f82ee9767008c0b74acd8142080c25182cf068d2b165498ac504422b325d8c2d705dd2ebe18083df87be1052571cae315e52eb607180ee9757075417c4af7971e2d2a571c39d076512360ac848d15ee2bca246c023091900fe05180d0805701540da83f1005600fa496c1d50099025607981110211017e02f809500d500fe00f803e91930b6c18647c185860b1415e87c1119224440f480e7061d232616182c50f82039c161829f057a0b1416089290f820c34134827d014624b406780d100f600ec4648add15c62ea61ec83ac974f144c011862e974b0fe41e08212974709ec5d0c2d906152e7e080816f072e0e6c1e2835b042e0a8c0564b9d82022e6e1028212973307640fe4b9781fe084a5c9c1e117260a8414f8b9584922c4c17e4b9383c213b45c64b9180c602b41ab8359078a0e6410a82a102d52e3e0ca810116c5059e1508167042d2d961028b6504912e360f081b8971708141df83d304912e261c083e486c70b641b14b8782960a2a5c2c103054f0a9c5c1c39902d12e0613482fe96ff09a41864b7d878a0d5a5bdc20504292de608e824896ef04740dc4b7583322bfa57ec2d115f92dce0ac818702d52dc608e824e96df0d6c1cd4b6d82be073a113c227056d100e162840286370c6c208440381660b9419084028d8b07840dd46b1878610421bec279052d048636286b101fe1a82086c14101ee04341be812096d70b1c17f434d869a0fda5b4c15b03752d9e10c8b4795be0b8a5a2c205042d2d06095812912f12cee1468b37863a0ffa596cb1b037513ce06082f089e306d408f401b8012006a04ec289013913be06b807b019d13b61d78415075a0f64136824909b30a7417e44d185ee011a263c0e10977028c06744af81ae03b2251c203042912360ac818102d511e611283cb077d0dc6101837088d30eec20a444983ae0be20e0c1c1089110ae13682fe8383128c23484d1165a13c40e084f30022005424684af09b2)) (q (ReplayFast.packedGroup 6 0xb240ae81e7165a0c02461c8c303ce236220dc1eb0835299e02087c51842313a3e2c3030e351db60608bb88ed3028416883c28a97065457b437b86f60f1a181cc8516b60c0c3c08c8103da13d45e9875b0e1215140c68029142e281c1758a18867b01045fd4303990a2f4c5ad8c8103da0c0c19e854b03c22f4c3af870b0a8e00a4338806313d1152e5e9833d040a2f4c092854b00c6029433481e1059205741f6851f0cbe0e7c579454b83c2152c39e811d14cd152e0f089e914ce047437f80290a750cf63c38205067a1d8c387854b02ba028416883a315e5150658b8b7a867b077c3b1430396b632040f68771067a1dac10283030eda1cfc3ab87c50ed230045f5840f082a0f041dd8541031a07dc09482128f8b08dc335806314e106060c0851c86071dc419e82050606103c1e087c48607313418144d989b2092a642cb5b190a321c39381e10e261c5c3918721023a2be4569871f07520d841da817f03ee05243884c8799021c62642cb5b19021c9c38c871304aa1c823e2cbd10cd50c0e3e2890f0f7a09b460580d706051f16164840b05fa035c1368c0b0f89165e0f081e50b2d320e102824a99032d6c627cc4f18ff07c45944af7829e2bda63ecb8f09610896034822498f7300c0be4c439752092260bc16d09b62e6a5adcb5b184201046194b5b8e3a1c846218c1716b61c425b6c1db00822db25adc71503b61c64389804102be047c0a480ff0e2e073c0ee811b03122d6a60bcc170e2131e608e8130982f1c4c29b8149023a068c60b871698ef05645844c4398e21c64390871318861c4263ac3c706f604625ecc11d02060e3c235839700760f645ec80d498e70b4c2794c71808207546278b21824a073a1d0c15d03be0e845904c6f82060e3c636c4db043131ae0a5813098c305641534c5f98be218c0c6856890ef318443b81870add31a61618342826b07d409a4c6784d207745954ae395c607da632cc0315a513ae27581b898c709b459d4c61830606742cc4c5f8312068c2c54b4d832a2d345764c11829a304262ec0fd0292065462dcb03071d31661d58395071d315e45f814f10a1313e0208c4e98ab05340a487e698a705340a4886e98a305740ef8af2989f0ad45fd4c4d84da0b2c17e4c4b81d22bd2624c0fd15d90f461ff83d10449311e134830a96eb008c5ba4bdb80f62f6a622c2af0619310e0ad811d032a03f40a48169026231061c28396987f077460d4c3d82b62b7261dc14d186f09b414546c582b61b125f4c19717d130d640281a10fb12f2e2058b050f850eb661a83ad185a164c5e588ec986b30dc5f48c34987307942464c3791ce23f40c78866986b226c0c1891a98670b4c618c1eb183530be59081df09d511760fb845d0379303608e8c0c985b06940c581a10ad530ae6158193034e21da615c56f031e1662614c76f16421d82613c2c505861e3a076c0e301d93096071842898470b4c60d4c2181c62bd23dfc2c3058a1efa60fc0a3183b039c5fe424d819e093415b4c1b81c60c3a60cc26d1779095608e8254982f077c2758ad2982b06942d0488d829a05244464c13829a05244564c1182921cda5adc13116b607da607c1a5034215d259dcb3b163930360ae81e709da06e2605c0a317f9302601d8c078146039c0684c058146039c06743a187560e845794c0387420eaa3e8c2bf058a1f42600caf9067b078419e44f583c213d233ac0630ce92ffe0f381e112352ff603f80ce97f701fc06a4bf9829207da48bc1e7122d2fde15980ce97eb2b7c1704bf39646197a5a4cad916092d1e0f083ab08222d24264c4c916192c4e5a38b9a95f32be45898bea97072e0c1e34bf182b6244e0ac89128cc3018c3304bef8206040442d4bed804605aa5f5c271058e0bf25f4c19b030a21da5f3c0a100592f96591866c97c70b941fc83c1173a1cba5f0c10316c52f7e0818b0996120e5c0b44bdd80f6021a5edc09f01a92f6603d832497af06745cf4bd580f6131a54cca99078d19de031867697a701fc2634b9383ca0bf2570c20305822b825b0c0a1059e0c5a0e4c1c9056d2d2e011850696570b4c1854b09878a2e6a583c2c105c52be6105827104912a661cc816e952f074417c4a2980c6128a485c2e507f20e4c0b780ab05ca0fe41e0839302ce05a2454c2370535229e07382db061d129611b84a48a3b040c5754511856a034227cc1a1034a15c227ac1e5121513ae1d48b4a89cf028405644e5853a0b82271c46d03c20ebc20a82fc89b70e641e344d7895a114e229841089a70a940b544cf807600fe070803e89970fe417344c981ae00ec06844c5960e11b225ec3d509630f8c14544ad858e09bc17e44a9840a2f42253c4a3051a01dc11244a585aa08b224fca97145207d454c449984da09c44544471804614721c1c199070511b60ad8b8c88d7056c02e8af902d1119e0f3891888cb2d8c1fc446380461412230c1e10699117e4a681e1128511761d383b288b304045764457914e22b217fcb5304da0f6420982fe88a70fec58e444b84de2daa223c0230a2110d615f8ae0885b06540c087da88530314076441b85a60c3a1d6c195032e06044404383832a06042b5437f84c60db212ac26d172507360ea81cc823f074c08f40f5827203d2126c25500fd04de126813704c2098c23641cd8082073209bc24d06fe114c00a800f0706) (ReplayFast.packedGroup 6 0x1dbc3c487610e8a1c342a4833d85a2057408e81e70786300c0dc41bb867a028c15a81bb0ea2091402083fd18951c063ca855f0052206a19ec1bb0e920cf439082e707ee2b641fc83c1040a1c0415f8bfd01ae0c043888b970e7e079c39e47518ea21cbc3f2820517951d260dd8c1d067a1d243a8c2e707f20f04390874b840a2e5c39f873d0dfe05745eb474985f60cf40dd872f19021c823a3c205172d1d0e15f82c312651c063a38b970e7519ae02081ce89a307640ff44cf808213420ddc02d037609140ec8174848f081412441bb848a00b40d48724805b091c3a0802d0376133c3a887d105c20fe43a18b62899f06ec12382df18490f0e0f384ce805b0814122824703761d2404f80a3175a19ac1e18af5057e00b45f143c38146081438082c507851d26102824703760cf45d6874115ea0afc3a48be317d62fca3a4c2bf040a0f0a3a0c0e101dd12c606b80ee848f1c5412380a3037612c460044f980522812123c24709f11b6e2778c82899f057457841bb899e06ea338c1030ce119ae0ec8b5c899f09140ec84cf008e032c07744cf8e4212c438c871502b62f7c58481010e5112c615a824503b2010459043fd83d22ca21d3c023173d0e7e1e084b086070ff41c741bb873e0c0c267833d0cd624bc47089611286056408181e702d20e441d381bb00762fea335c66b17f600ec36d8bd90edd1b6e46988cb049e079c0dd83ab072a2dcc2c4466b92922f6447244cf873e1d4c181c4f917a62fec01d8041060619ac0ad84cf17de1e1c1c78391074e06ec0f3875e899f2f643a3873d02b6079c267466b8e821d243aa81e702ba06ec33583aa86071d2c18187570db6018c5258a5b05d6297a3abc757060631da27ccbfb0076010427c876b10161e1c40d815b03ce06ec1d58395071e1d0e08187428e831d0448344f997f6010438c84f910022f643f744f997f600ec0ae876703ce13e45ec81bb07560e541c781010fad13e627c8765181513e60ae84f88ecf20445ec87fe8eb70b2416587c28e8323ac3dc859103ce1c1e0ae87788e0b0b240f3815d165a0bf2338c10110bd19ae10287690e0113e63f6880b0f1a200456e84d9840a2d6a267c1bb07560e541c781010f3a1de42b3430382060c0a201c9ff05d628321cfcbad048f091c390871517b21c4a123c247183e1dac382874b0eae1cfc10280a105a20d0e0ac8b848607040442a424f82b605744764247848a07360f48125039909161278773049e1dec1cf8343055e027c15a8303049e1efc61884f90ece1e043ad82bf09ea0b940ae83f907ee0ea41ea83ed15b22b4c123824509b10d0e1cf833d0606093c20187670eb60b0c1a181df02ba133c3c04403834a15121cfc24f0e390c0e614824f873e1dd41cf8303049e150c0d38730849f0c0c102839f049e028c38382c505ca0fe41e08741172e1cc2181c3030eee0e7e181839f0806303c2dd81a3115d100e127839f080619ac05183030ce21f44390876b128a1e1a338c24f073e028c1818c250e4119ae15a804118fe30843904403873e0c0c3c243c39646199a1cfc39f049e028c157809f056a100c3df8c310cd619c4102870f057e2c8c58c870302ba1bfc1e1811d07562b4a58ccbd702ba19a2387c76302ba1c3a335c66b0ee12bd66278754805b056c016440388060e7c102824f01461c643388bca8807093c02080a3073e027c38b86fb0a6e062c0148af501ae100a579c249175206f21cfc205049e028c04f82b506062d143df870d0ec21dbc16881df02ba0fb41cf8af30a911efe0208c2118fd093e127877517ce093c58c8bd3040a1efc5f24be7849e2f9a118c2b10461321602080d08993079c2644bb9832616ca58cc24f0e352b9658c817c849f2ee4338824e8dc3114c60c4671834a062c29f424f8dc22ee41278ae503c20afc17284c905422c8c3384ae5849e1b845dc87210f0e0d0c3af424f8dc22ee4102824f057e2c8c15f82e507f62d1c08e8664928b0b940f08944899f1324172424f840a1b845dc8c81049e1d8c0ae870f099e31a2127c0e3183e0d0c067853f0e0601ec57283f907aa093c08e873c990308145e58c1f0e4d2f2e38b815d17ae1bea5e1c15b09930fe41fb83a915b213240dd434385860d0c1ee494587ee2b64586891581ae10a21a1c03b06851ef65e182148dc32ee419e86e10cd71dac15f866a8dc32ee419e87bd128a245410282c316461b823decbb9067a307c3de8bca98f705645eb4bcb8ed619ae1028b230cd52ee65a28bd318f60c0c6408bb903c2034406b8bcb08221e143868761040a05746194c81968a31ec1818c81177300ec3b081b102ba2ee2640c3dd0f1131ee181833d0edd31a60c58c688f7b0b0c16287bc989f1dc40ad870f97ae1c3a619c0a105960f0a5a4c1e116920e42614c3030efd300639087190df62fae102815b17ad2da601d8b6897870f145e14adf95be0b9a5f3c3030eed2f5e1628be6979b01ec134824a97732ee41028784977330a43868b5b8ed20eaa57bc0ab15ed2d16181872495ef0b8456fcadf16f51de6168877894cf0b5411b82ee90bb0d1c5e6477980521de23e2c103020221723bccc7b03750ff626d8b4487c30f841df430386061dcc18183fd0ee91d9606b88d88eb3008c5eb43fd94ce0c0c3e28c330ef21d943ac8bd3040a079c0ae87410e0e04743b483fc91b3))) (q (q (ReplayFast.packedGroup 6 0xb245c946b984ca0222353c26115e90f0e16483c283770dd40dd44e58206065c48543b783422fe41da83b707820fec2728b9688cb119417345e183ba047a2c6c37b159d162e0ea88008ad707945d744f984ca101a278c14909db2e5c07f8c74894f09bc25384ac899307640fd43cf83360f3a228c20304490fa60c984f887cb040c28e84db04250ef61de895b04e2257a1dec26d04de25621d8c95d12c609ac4b0419f91de067c2d0439f84da0e7c5cd437586ea063c2c5437586ea064c0cf886286eb15a40c2856a86931d5443b88670b1a064447340f5817e028c07080f480f30d2403c435187ca0ef4112434f829a1ca212dc201053a2e0412d434583162f02196c1db00990cae3e2886f01fe22fa090c32b0d72048419580fd0d4d0cae2f08120852309b46414143828613c2096c997025a28ea139c70f111a234212bc14d051508fe13c830c845309dc20541c784ca0a6a0dec1030425042e01186348013002400689ac821324340f2893881eb0b5c05c409d823a13b40de405f8406244a002c15d0991000e131807d04bd00064c2897b00be261c4ba8bd912fe25b44b4804f001204ec04e8981000225dc4bc896f021e000c196834f02120502001c45100ee2bc44b8400192fe25b407a897d12d200040bd8983000600444b58bc5038e10340f5400392da25a44bf897517b204ec0278009065a0d3c0018523021609cc4b8400397a625fa000c96d12d225fc4ba8bd90276013c0008bd3000900064ba8bd912d225fc09d896d009e000c5e98000813b04ec0278033022605e411480030009017e4ba897b12fe02744b8827300bd08a60198113009e05e400041418276043c1f4409d92da03d44be813b021625d41ba8091051201bc1d8821b0451017e4bd814112e208844b7805f068a0d4404e4141813a0d441a7810b827625e408780f300de086c08541398362049a084c21b130a0bac11f8975043604244b78077028104264b6832b17b20a1c10d896d01ea25f409d800d021225cc09c898704420506037897082730a4412b808900fd0426009809a8003000408440f597a6003409c801512ea2f6407a832b065903d61a7814101ea260c0bd896881eb03d4195c04f12d103d65ec800d002a04e41958335065225ec5a081f312f22f2407a4b4182720e244bc8b41021e05425ecc08d012225c4578898697a7043c4bc427380ee25ba114c27304860492113c229044d1d6e3ad8be9034e06842c645db8a02008c2ed49d5968227224b3c96713aa04b44bf4967825e04a44be4153864e054a00dc0c312cd001600d8001000a0422318c515004618c20fcc14d03f105ae0ac818502d52f2e08e8c4303712ef6141825c846708cc0564bbb84ca0fba3b4c15d023a1da41eb824897530b0c5fa8b9a973f040c5cd4b85808200fa2bec0ff0af92d760558ae0868f0d1c10945b3804618da2d5c20305822c8a2cbc5970b5616ca579c11d15e515062a0842a96b7083c12d4225859e0892203c2bb080d2ae655d87498e922ae25a2ca6d05d6293a59bc0b700d92cce13e8bce965b0aec5dd4ae583c22ef2180c2c915ca0c020e8c1d103b2010a1f0c15b040a040c109811d07c12c860ae8b76963309b412541c98392035258bc26300fa034c06782b3178a097a584c1db02e52bd613b8b26958f06a41764abf95162afc1108ac68e13018c384440983ae1022578c22b00dd2b760d8804292ef00bc4bb465584c61d4a2f8c5f10ba201a432a4145828a04fc0fb4275828a09d2041c26501052a961c98b72863f0c7c5e046b18d620c024a4c1d507dd2516136839f16f5241e25789069267052c07f891385162e24109436780b204f41b3490788962c5c2514787827a2c421ecc3d90f0d1d9e136876701dd12f625e824891db0f041c98219015605b20a0c14101ee0422475c279052920de0a78c7c8817083c3bc431b85920c6c205451180821442183c2af055a01041838b2884b3046c12c480186e609123e8c029004626ba3dfc28d166e0b8a3dcc0a316791e261ea878797ba320a3c2c2650529129e101840f0822104c1e083bd063a129a3bdc77900fa2fda3bcc263166504161638104813b024404e466b83aa19aa000c009000107f60e881fc8eef2eb43ca4775878208620fec1e903f91dce0f08b048ed73164236476781ae2b6a3b2c0e101891d86361806911f11d7e06280f0849f093c48988f4853330b46154285850a0a623adc75b0ad20694433475b833e065c2b745638a8e158a3abc5990fd2203c0ca88368b3330d40cd81970fbd165e2cb85a303ce16623aac38318bd16ae2d581df0b411d4e0ec83ee8ea3098c1f7474b857e1d6a3a4c2eb15491cfe0f08c5c8e1f053c44688548e1b05740df445388a62ef2385c1d905f11b6e38586db033a060c2ab470b90021f640c885548ac7158c40745478a8e06142a3819f0aad1b6e2a881870fb5133e36d842a8377133c0dd819d030e22022b1c81f030e158a2c5c19b034e162a2a3c7d9031e2002267c8ed0b26064443841bb8af2060c2cf402d837600b43a08c71175a133c15f82e507ee0e74386876b0e160afc2a3470d857e0b941fc83c10e961bf439485390e5e0cf439644cf8f0e081426745478ebe0f0c2a344cf8e1e1dc2016c1bb0e8206ec12281d9005a07fc5d6824503521c3412281d90576133c17c470d8f0a) (ReplayFast.packedGroup 6 0x15f616282e107f20f042be86968b17118c2fd4557858a0b841fc83c10aae180a2bec2c50aaf0814591868d0e8e1a2a250c4a1102d14763f6811d100514460a788d489eb012c43944a18942201a062c2df0189084e0cb821289a70b0c3e244a7858e129a265c04b11491326008890a87eb01441fa447f831e2ea223ec02d0e390f0e0d383c288cf04042be43c3831e155a1b4c26d0e1d07ee27a81fa821304240f0846686cf056c5bb434f848a178a198c2e507f20e4c1a984d301590c9636381850da905560aa86e684a7028c00241fb919e24da0d7c2bb02be0ada05cc0a3017106960d38882833f067c0c281930b29062e0c58c151239062e0c58bb881b71f043a140bd8146039c05e40c5818a0c9439b80db0bae0914016817f09a1036e02580db03f610041dd83f7073a0d7406283250662175c37e80a104a61cc40d7834f03ee069429c434f83ba047e0f0811f0e5d094e268817f0a721cb41e18afd0e5e035c12943318bae0d3c3ad8330869f13440bf83318e56132c394425b81ae096a0d7c34f0e6103160d780c50c3906be06d8325057e06bc06281db05760be4131828d915a081406ccb230d5503161bf80d901b60c943b382410d52031432c41af809607ec1fc8325035e21bc288886f06562d8a0d7c0db064a036414683ad01b2036c192828d048206bc0628ab2851b03bc3b380d7066205fc1bf886d0996216a145c28d15b6114c145808f06cd0c9606d80d9009607ec45083f715b20afc399837f113e0a0e258842a81b7012c45287b103f60fe41e0828311560ea41628621064a21cc0ed83690e762dec4588173056a057c06d8890864b0da45b3810310c10a0e1018bd10d5d036e205826300fa2d54141803b02361c3444140d98bee0c943f083d90f160b143f3847f08fa1c4426480db01b2147426387e48a3b2c741ff831d07f20f0413686e109521e1c3df44c784c6101a192c7e107b21e2c19284c68a23061443f432580820b1458e83f907aa1f9c38884c901ae1444069811b00f601f419287e489932c741fb8ad915b6112c21582690fc6102c3f244c7963a0fe43ee87d902b623b408187d687b3012c3f5436980c61aba18dc02906350d3613683d8866313241a641fb85c62c7416287b083770574202404b975a012a092c4f90576076c4bc404b8bee06ec02584f90e21012e025861d066204940fd804b0c2e185416980e318362bec13485c90bae2c5c30d84a907820f8c12b860c866306ec0fd81d783ae099e0d481fe83f7012c0fd861f024a175c07182670c320b6413e80ed061a186c1348205018a17242638bd100f609d61df83d31905099e10182c1164617220fdc04b0c2d07a617b8088824b012c2fb405b85b6239a025cbad00b61f7c3eb8c550e2206ec3ed87df0aa206340ed812500961f7401d8c2e80b7016c0dd81a9080e1f840f482670a3a31ca0f4c1e90fba076c3eb81a903f607743ed815d080e098c3f28205179609a463980e715f504960ed804116da25bc092405b80b61c4211ac8a30ae2064c43c405b83760bec3f0847f08fa1f9c3f48551046a1f7c3eb81a505ce10041dd83ff063a0fe41e08c5504ae07e41dc828f028a024402d8b110662018c254836915c209d211ac1db05760be411a87db04c61f74161819315ae05743f283f9040a0a7456f43fd8326214a11ac15f07f90736158823483772eb43ec8a49039a1f840dd85f70572162c3eb87dd132e1f941f98710949307343f087e90eae1f5c10987de947f09142ea458b929209842c54a0b8052282a1f9c07d07e528860948aee879b0f34112442d87aa0f3214fc1d906de138401641bb8fb207343ef81bb0fae1f9c3f0842d053d07363f081bb0bee073432a8710839b1f5c3f28997039a1f7250cc041180d14760738c0504a22bea18fc1030acd06ee3ed87e103761f5c3f4831f0a391396081860c837b0a840de429f82062d8c1da83e30772319c12b429d814a0fb2109c10309ca0a7414f8b83042503ae5f08b3081cb02fc07280ea9427018c566435f86be2bf24f1c11b0d4d0fce09183f2935b048c35349a9823a2d924cbc103023a0f846338b6489972f84265499397da15c24c8c07d17ee000a129c2bb00822db45d5825301a51446288866a930f0ad4335467190e219c445141e983a606a40f481fa84fb09f4205487782061f621dec3bd10ed23ae13088ea930b09f45d04983986610424c0cb6f09cd25fe18e87878f0e0a2a264c1dd099125f60ee8c4692f7288452981f5149d25e6270824492ef074c5af49758362048a4b9c17b13e91efe16287be92e32934524822114ad0f4610183d092df098c5a88b5492db057c021496b83b605d2124c249051525a616d82451273039c11f465980c62952323c6470c76079c32c4917948226a400e89da92272af4561810f1591242e00780151325070e0e18122825b04b451f4327864e0062477c1d702e905560cb86c68057283450a899113c626cc50c802b142504fe09f828902a9239e0738c05179a0c32468c12300050fc607f8c6a86470c8c1f848cf922e252a124c129049122fe07180ce8217042c28c43bd8532226c0c6857887630ef41d8488d82062a640de48778532167c44081a31235218e1018b968c73065c57f447188e218e22d9c5b30a35200656c8b6a8f8b1d2c16887d48eab053c0a588ce8e1f)) (q (ReplayFast.packedGroup 6 0x43c53c466b819a286a30ec04112dd15de42287830aee184611e81c68b2b1d04214457781de254c3c1837f12b6038c4ae87410f9a0b2c06b89590856103c1e08576837b085c1cc81bc8aef12a437744bb9696183a1efc1e507be1c3a24dc02914220bac50743d185820f4458341b1836207b2202c8df11c612b4472432b8cea1dfa146c2810bc904a6066804881b304a445980d901890a2e0f380de825315dc14588990252012c45a87e701ea1eb4050831b01bd0a2e30e87e703b203d43d6828b0ea21cda145c8a1115a081402588b50596028445080df09a205fc0d4886f06563182104c15d03ce1012094c4b10fcd036609488a1009622d439b8263057e0b8c1fb8ad901b216543dc4129809622d415f828d1141037e43c80df0096220c43d8203025221f43518063042a0efc1e582090f4208b6051847e82531f6c3518063025221fc396808380fa020a094c04b1106037c43d8287045a041411d8069176a1e8206fc72d01be0dfc43e40df8fb621e40258883097621fc351861110a6018c24d826905160e744a287a10236047409482cb014221d406f81570cd512ee025888310f2126c134827710fa1d9c44082bf0e862b6c17180d707f20f54641807b09751d9e11b81c70e59126e24d840b0e59129610784a4893b0a8c5e8449b8d4621f424d8879009608140318883086a220411b887910fa0814031804b110610d4440849d176a1f6a24ec49b0e86220411b87850e59126e43f887d09361e8405088790096081403184a911060efc1e2826d0596184456c83eb05fa0e740ab81b303ba2ca443a449b8fb62f3c441826d10f20a2e0318bd504e908b6025888311020a1c0628241015e2c741ff831d051609a4137826d10f621f410782dd04590a2e24e849b05151d964c680b1133905de544817713e10d7e552835e8eb7198438e4699964a0a12282c4f90a0916be03186988a0b141415d8117147e16bc14f4743822e02ca397c0630cc5141615d81db09c107ee28281fb12490c8e07f8b87171208620d2c3f907ee0ea456c81a482830c8c0a0450583f61412019c03313f227ec4c5809513ed1b365378a9d00ee2a42019c033145e26545158095145913d602584cb09ea2182340c68100521b32386c9c51382043c4e147019482291c1448a328dfb09fc59546e1922e2852355c1e116062bfa288c511029a2162178c2d705e110b6216824a88d307dc23484ac8d2b018c3394555834606542aa44ef80c6147a23fc27108fe13bc13a458d81fe163443145e382be178a33cc18302b20b34153467182922d321dec8e5020624221a8c3bd129e0d4445944ed8146039c59e40b985b602e202ac10101fe1fb2029c05309da2782029c05300aa281a32cc2690815069657281a51719165603e825a88ff128c40083be8503045c30181170bf2045c2fe82810bed089616182248503045c2ea80ff08fe0a0430385950bf518ae081816c8c53012c430458f8b06163c07e8570863f119c18f40bd85b602f22b5c2c90ad5178e50c8c7e8b5f05fc4b545a182fe2ce22cdc0ef0eca03c22cac97711a20acc0218b548b230dfc3194145878205122c3c0630ee9112615d84488b0309a43bd424984da0922224c2630891045e3a08580821b218c0d08bf9029203fc3a381e103ca04c40868116828b040c0a244f5820603fc27a45858206086224cc48f0931160616f875e8503066c5df40b981ce02e20e6c28103990ff616d893884b32e1c63581a584d209620c7c1a50326063c2bd41a5834a16820bec17d034e0ff22bfc1490c550c262d4811d0b1109d613a8b7a852f099418482968afb01b44fa43a385a20e8a2b7c6970d1a1a54109868e86fb09841be43cd840a1e241e643a3874631422b4cbf102d9151e07e85828a23052c28843538a8e19c214cc14f029618a2147c29906a508d616f828f0469139630784e50c2d0c7e2b4831f0ae1152e489854b1576044c55a456782962aea2a5c11502222b022a3c547120203f408088da8a8f03fc08088c0877b2b441de4505963e2502276c057143d12860ef88cc893323dc07e88d4891f03fc08088ba88af259c4ea89c6877b22cc42f814d11350d4e2bb8567029a15ba14cc2990b5e052c2c0418983120ef2150c35305410a660a4814f0b0d062614c818887872a24543810f15190ee62c885b50b4a31bc2c2439d97162dea1a9cb3506a506261ce81a30312167a1cec5b10322246a1b2c14b09d90d760808a9917390d4e24c88b486a305244714341820231b422c4313906e25f42a542a188ae22c212bc35104ad0a3e0d3818f0b3507e63f98103100906f6150816c828b06f44764051829a095c0fc83b9051e05140488051068108960c280ea8413082c1388224840f03fc43b40df840a0d1a059c0b301be14da059c0b3034e064c06f872c82fb15fc0c7856681bf05f406f850482fb02cc0d385f701bf02cc2a380b30576076c1b983c3018902ce25087950942157c05984a10c0d02ce250883d094212442478699058a0b841fb839d06ba0fe41c98353078202845e880630542081c10484e717da00844058313161225dc1b282b510521c0440d80b5016605f4002809300b2037a250c4a10f2619e410280630f79155e1208a088943155c16282e107f20f042be8595065a12822cac4a90ab512862be82c505c20fe41e084a90941) (ReplayFast.packedGroup 6 0x1b3c01883650da6098c334436580620d9406d86b301fe052c1cf8bad0db10d961ac81db00622eec334435980621732193c19d0202272a119c2770975064e03184e504320f2c1e382a501420e640b6879e8063064c2ee819300620d8411982b903d22d3c32180df0a1a1904312820506ca068c0ff863a8467064c31e40358a06008c2f540318326143406f832703262c2c11985ed00d201cc1e1803500622792119c32703262c2c2f68069014208cc031863c864f18fc0c9c193064e0d5e1b086b90eb906f60318103015a0d5c1ac83c503790dd603183a6864f037c2a584d10476094c19382f700990c9e15c8bab01de07ac0228245024626140668bbc84a707a402641938436064c06f823b0a9508d603d88be8327086c06f804d03b607641a48b0b0d7201cc1e180690e0505f60ae832682ab08d41d1817d06ea0e843a1815503260b0c2de825305c505560aa881a874705f41d18193175a206a1d1cbad0abd05f60be80c985be1d0c05cc0b9175a03220c7c1eb114d05f60be8b13057e063a0bec3a301fe05f21bac5a106e90e8e0d9819301bd0e8648781930b490d7e0ef8652836f0e8414881b7074500ce0198a3113fa00bc4df43459446289c03b8a3286730cb40d54327831a2b8a043c2f7010d035602080d4864b13bc0d9853f064a086407f853a864b06cc1e383990a76312429e83b30a0106ce29c81b306fe15d20d9c551064a0c9c06c816b0096011c2bd82050952018c13683bf073a2b6407a854d01420b2c62683170366141c496856c864f0c9419382690a72012c2bd82710ae608dc3c243278aa214e41328047064a05ac07a854d079a15cc11b81c6864b15e402580470af6081421a82fd80c605aa154c0230b9509de5d380ff0202188a0b5c52109fe147c154828b02d614ac292837f0a5e09dc0928265175a252429385350e7e14a213bc2770a590aa627f81d90a3e1484296828b055219545dd85250a5e09de06d8205126609a413b8b14855314840b5c1170a6505563a0874281b71a6c2e980db02d61bdc0aa82a785a624b461841558daa055434385d30a6200a406d86e70df2079449681ed136202ac4f4416b822e1a6a0aac1550ba6036c37386bb02d61b544bb8b090dba0ac40ef88d10de62c841d583fb068a1bdc07a869a82d71d0439141558d3605543a0868682ab1b1c06d816b0dee055436a82c505ca0fe41c980d918921aea0b5c6c70daa036406d86e7054e1be40b586ba854f1a6c36a86c701b61b9c06c819501ca1a1c29881ab0fa105ae07e867082c7080c081834681b71a6c17e85d301b60ecc36340db8daa174c06d86f703b20aa4379815901ea1a1c35d86eb01420b440818205054e061c29840db82c61b5406d832505ca174c1fc81d907260aa40b586f315ee1baa154c2a905fb045c37b42a98ea219ca145c52301be0a2c33d802905521a840118187154a0ce401c42a9818a17241d9828b0cf6037c2e480c50d4a063402586af18721a840ed812501b21a7c0a683270cc61d44354428b818a03d434541f796922dd2062c68b022e1ab2023c733018a228c30b804704ca020c44f82b91292101c3a9828b110e21a444983ab02b610b41ca8992818b011c13284cb03ee227c58e83f90752185c203886905160aa417e81dd018a2e6444942fd87ee2b642658b0d1786035c64288868517011c132840710d22eac145888706ce2162145c70b018a224a0fbc22905be1842023c04707be1e9a023c4cb008e0a2c0fb86170bc2011a145c28b110d07de17e8869014215c41af80de818b0fd426540478c2e02bc06288a303ee224c02383b383521342023c04705fb035c07787e0808f21a40fb889303b2132c582840f075224b40238b69110d07de0f980d90a2207dc2b8818d01bd07de26582cb01b22ebc0fb80d707661ccc56c8c4d05fa160444f442d833215c21fac1e501bd0f7e3a087e087a3082c5bc4259863a0e141e28b9701fe080412c424d81ce028c12681c5180d0f2e031821916fa02b21c5c9c505d627621c4c02313022eca19ac0630782128a194c06900e60032193c26d07bd0c2603186de85233194628427781c62bea137c45909b6218a111c2770949088606480b8834b0c242dd4153814219e20a8c20b085a088a0a1c7090cbd04fe33b8780825713bc2a2412986562952082c04104da0a44123807b023603564c380d4810b04a404240f782b60692048c805011b04143a686b90d861edc07b88f911ee080c0488805011a2f4416983bf0796038c5bf845081ef23dc45d8091025623ec433814b091e03dc1a4874882571d3413288a90121041607a809081ef219c45d84990acd024647e81171009023e0ea861c811b23e447f84b7097223ec137808f11fa2b8456d84d7163a2cec1e8805907fe023403b897e811f1b0c03188f9120e041405f87610f6d022e3ad82410192295202bca8f159608845604019827604bc0878153003100360068a7b133a29e453f812f0cea012c53f813b0cea07c40f9832702a100360068a7f150207d4512400d950229ec4ce8a25001e003453f813d0cea015c1fa838902a204bc53c405780ae29fc09e8a75011e022c53b8a7301220e2c19a847914fa03dc09581430cd5024633a8a7f02a204ac23c8a7c80af2a0c53a800f001a29fc09e8675012204fc1c4832900ae27b233aca7f14f6)))) (q (q (q (ReplayFast.packedGroup 6 0xdc0768094806f02d404c80370196038400381a905d619fc36580290eaa2852070c0c1019702d405f8692816b075c04c803700c602d406588230182053c52740cb8196293c00382eb14d9032e3aa8098816b063c04a4037812a02d40d480370195033608c858706ed032e05a85a7122206a449d87c70052032c13982eb1405032e05a89110b4e1f1c01481a9127609cc50a40b5800e20aa04cc04b012b1dc4129865280f301a419a806300f1021634286f10da21b8c014831b03ca0a94180406b85b20b4c2bb82db01860ca2030c2db05a610a201bc0e70835004e009801591ea045c401401390ca004c048814f10ca23c4401800702fe22e407f8ab88027103431640118026005400881ad1671004600885bb0b1200dc2df80130b6216a412a85c1034a063c2cf85b70a9e057426c8ad2806f005400981250a3500562db8015078e0e642c980130b6216240c0859e802b164c00885bb173e1622009c40d0a3500461bf8548801f004408b800e8023116c00880370926003c00a801300c20fe41fb83d515b2021424b8b5309221ee406b8adb089601aa042c06107f20f5400884ed09222cbc2454061801e0b8c16184828023116c0078473058a02cc008801505020b8c1fc83a9011e12140df815d090500de01b837f08b500de01b848b03e610e40078011002a1244597845b07ae0f6c27c83fb075e120458e805d00c100de042803709150216042849109162dec5ac8b2e810b121c21c800f091600cc22d80a307fa023c59e8497090a035c230403780c6113a007c00f006e10e2035c6590381003e01b8495006e01ac007406580460242007c45b125a003c1bf8126801f003c49680150026267c26480cd0836003c00a892d03de269424b848503c2121a01bc03700ca01ac01b8065010a001c0bf82b9026e2a5c20c8023167e110a042c03700ca001c0d4843e80d704dc3a94065889a11bc032837f09ed019623780ef01ae00dc0ec80150026038c07084fd08f60b2c17f84fb04ca021201bc06500d600dc217806b00ca00dc26a8137012a12fc203844c812b008c0cc8b3e806f00dc09b80950132108420384188133025409b80990966101c2204099800e005414881ab01ea101c21b4095802a004402e83ab072a001c0bf846b16ea107c07e841c806f13042118037096a110c09b8406806f001c0bf8015001e008c5b9839707360e1419d80f508ea00a42468037026a12aa035c06509ba1334261800702fe004407a809508ee0b4c60d81dd00d5025626f80f508ee130c003817f0022079c035c70708490196032806b057204dc5d5841880d7001c0bf82b900d604dc5d58445002a003c21d843d0046052407e816f188204ca035c2b900d604dc596406b826e2eac21f4067855205aa032c92d08990186242849703fa121a019c2810e86009c15d81db169e045c38d8033022e009c37d8117058a01841db871080c307741408743022e0184032811f0e75019617183f907fe10041e0836b06f20eec086872680c3012c07f8ba5130a1c7a019c1170e260a0401381db05762d3c3a140318562057c46840278e86045c16f8757004e00c43f687150f1a1f641038263058a05245d282e510120fe41ff836b04b204c44f1880c8063045c10987d700aa1192013c11705be1d5c0fc846501210096131808f0fe2078407b82b317850086140860a80331a543be40098e96134c49a4007961601b40c9809500120b5417682b9000e03bc496804d008a094c06581610246091417b8227164d001e0c980950692018401880070012025416a836101f2064c1a48089010203bc17b8263019a2eb40f881cd00d6072c0f6400980622c2c0398193012a00640108007006602d400089af13b226f44e589d10012003c0138029004a04bc09d80f30f66019403383e6806700cc0c982a6806700c40c9809500320084585800703e200cc0358071038a01dc4b9817680332c2c04a8193069206cc03883c301320a3c14386b90256298452d8019133102664d38a6901322a6a04ac96b02e2064c003803103d6025459c8597043e27a4537817914c5087e0318512812b07ac0b88b3902ea0bdc0c98031012a02241c6409583da29ac5318a6f1336025452e41ed8c8e07941af41eb82e2308a0e2c6cd13ce05ec530417182e2064c0e981ea82e3064c0e28171056a057c1ee81ec838b07140b8419391de13440038031161603e40c984bb006a09dc0c88a0a83272c2c018800701f2087c0c98046843f00c45858191064e060e0f481fe81f306cc07c850b0306272c233854681f32e9c03183410a1502d601a863100d200a44fa89f113de262404a89f280d7277450b802f148501861c685db137100860c3818d0119001e018816b06ca03c41ac8b0b0b8a0284018816b073e2ce42e783a10042001c47785d0800f00a41688433086231440db8291074a03e41908afd016a024c0308007063201ac10f849a87430e840b5439f961600c41ac839f02d60aa41d0c5c5005226ba1cfc16b06b200c40c385ca86b305ac018835906cb0644145435986b22c2c4f3898f13fa02642be435989a22c2c018816b005219f4341868101de2c2c018835901b60d84342858d05150d6606b8b0b006205342b580e30d110c9e4d789b90052050a018c0310d9e00c41ac86bf02d6008c193828a86b300c41458359080e) (ReplayFast.packedGroup 6 0x35415c86211756101c04c887309ea056c1c7839101ea2d843d84087818a055406a83ef00fa021a0b0c15b0d61055638880d502aa101c2eb4155818a001c06a82b903561c2c2eb40d5808e0554388815507b2098c0aa87e5018a0bdc5dd80d904da05840aa828b00c609d41ce807b0bee046c08e80d50fb905863eb815582c2055413182530c350586145804700c6055406280070e6a1ca413081610e6230445a24161818a06a4192872b004603ca0aac0c505ee055406c8bbb008e1cbc0b082370366288c4dd802f13d50586062800702aa036407882eb0096090c142415582aa0a2c09b80c5000e05fc02580470f62081403180a10c4218a4496809918de21cc0d481b3113a06dc06f4155808e09b409b828b02aa018c13a839d00f6046c3ce811d0f4603542f4415585160b2c07780d700c6150209bc0f5018903ae3a08710818b03ac1bf80c481d704dc08b8710818b04dc07580c5050103ae09b80470e86047c1fc83c1009622c40758b7a818b011c09b8155040a0afc59180c482ab04dc3a1811f0fca2e14051888b000a037a0a9c26d027904de09b87e8827b0f5c20884ce826f1d043d7859501c622dc16580d7027a036439c828b008e018c2a08136827b04f43a087e8827b1ce4132813d10e2101c30f413d809622dc09e888f02a6226c0f0828b0e721fa43d780a10596011c0ad8a130aee08a44578205122a1ac20a9c0470516018c3d780a10e72099402588b7059604f4447840910e2056c5098577045222bc42f820502b6217209ec92d0c3d04de1bf88ae81d7018c06240ab8356001a035c01b0501014608b82df09da0ff4045401b80a2045c00d802705be022a013c37f0e85006e028874300d6045c00d80270e3901ae04783f280a301ac1fe805080d7014408b82df09da022a028c01b022e166408b810d022e006c08f83f914320bec1c983c100a2056c57f8bed0156156c5bd83b880a302644118b8f1049006e035828100a203ac0ec8743169e045c13e82df0472006a075c1370152045c38b82250e2502a608b871c80a302a435c805081530df43a140518502045c02883fd08f901ae08b82df0441018638585d480ab04f408b805500c207f416d82d9057a0bec075819b030a026406e815b00d61c743c787ef0142058a035c06b015103ae054806b027a045c02a82db05b20af40a981170e3a03ac232873d0dfe084463d415386621c745ae871e827b0b4c03081fd05b202a40aa827905b601d409e824f0aee01540258353020e2a145768ab7043a0e445b0815304de1ed20aac13d05a60b642bb804b15ce041c1a98ab4827b0b4c03081fd049e0b642bb82db0f86248c50986d681530b6c3a1804b05a60b642bb813d00c207f41278055057a0d4c0a98155068e028405483410f85054e3e48153124505560fe8743020215a460b839116c21dda09bc1170e29015603081fd05a60b6c16c80550aee093c3dd890114261b2202ac2db022e0152030c06105b6045c02a813700c20b6c0138155022e2094183860282ab056c08b82bd05ca0fe41c983a902d205543fa881703be28845694155822e20ba035c2ab055e01aa09ec2030416255209dc2450bc901ae59e83050ef1018609d82d305b61f24376806100d504ee09d813d05a61b2436b80a1026e1af416982d90aee080c15e8342827b0b4c16c85771426093c183863702b2191209dc2d305b215dc101813705b61eec3e183e50f6904de16983ac826b06b41a88189155901860718060821306840ca88f481bb2064368891f01ba018c09a88c681bb03745d6892b124e04dc48c834f123e018c5bd83c10c7e0f8c4638c3b12520994092894911d2243408483e0826f0374003817f0352167447480df00460d7448f413581ba001c0bf82b90eba2d3c131863f03b62eac4748c6f1219037608b857680b304f402c80dc821b1c5412985fa81bb03740864055900e1f6409988090f1a0b3c17183f9078201545db41338d1e1f64098880d026602440a7880700c6015452c41338e2a04cc408868f03fa201c13e880b026220343ec84a9078e0e1c3f680550a3a31aa099c8070266202c1bf8714826704c440687d9040a09b449987ec826304c43478135101e201c09985ab101104d638a826505721c2c2fd41338266203c403868f00c61c5409a8811163a0fe411483c116f6202a09ac363052e2e8a099c22310160d840bf82b90fb2201c099829f0bf504ce102809109e21fb2098c7ed0fb202442aa81490d1e201c10380cc825f047c1fc8393022e1c4c38a871718921c42093c1d90bed047e08f82e702aa0b8c161812f1666049a097c11f05ce055417182c1058613b43ae412789da1c5a08fc2e7163a067c58e82e703162c7417182c30ec60b9c224815480a30ff40aa400f801e0142086c00f065d03e600783148137003c04d40f780c60a2a079c10300c606f415182a5042e136c315403781e600dc38c40f385f6038607080ee81db09ec11b822e806f0bec35c803681cb0bac0e340e181c6025205ac00709e500de01b8099016a23cc415800702fe036c03183a70b4d02d605a8693006e1b0404a80e502d619fc04c8101000e100c01486ca816b00dc04c801300c602d404c8063000e05fc04a82d306260e9c2d1840d0a1d02d63ac8558806f025401b80b4819706a400340b5975a156201bc0b50d26)) (q (ReplayFast.packedGroup 6 0x4a0b0c71b006605546048c6882ab1c9c58e8717000a028c04a40ed94ce03b459b836281fb03f4023414b8fa61f3c12a87b4820b041442041378202022a082c75f0e822102025c92d00250116031855a8087012c0d4804303fa041409180450bb6115c2ec4133800e1752082c1fd03a22f1a025c00700861154025404383d207fc0f4809903fa07a4023804d008606a40098263020a2eb460380c10e1a008c0d4810c820b145c289850b132e1422030c1331036018408288170e2e09943f785fd0226038427c8013102a043408e8103132e20840f0876b15f205fc1ab41058bfa205c099881b040a20743f78691026e12a41f183bf07a6052c410826d020a09244d48012829704cc40d8817103a12a41e383870fde052c40a814d125a004c02380ff18f1052e40b881d09520f1c1c387ef03fa011c009811d07e1018640f82df012a205c030810d0ac6047c1fc8be10fdd018640b814b0166206c08f83f9078201845bd414b8bfa076c08a8716827b066401186aa826f018c1e08b7b103604ce1bf871680c3018c348404b80960182093c04b049904560258b4e8227012c5d5410980960a7a080c04b09c103de02581c881d7012c1b940df80960ada06cc6b7023a1b92066c047053215fc32b409980960be204ac079004f011c08b802701321c4c07f8c2705c20fe41e080948133069c29b40958cc2086203cc117102e045c3c980790ab60b7c06381ad07d101e608b871d0096045c3c9828105be0dbc40b80c70ab600a42ab405184f20c2a00dc08f00250056025836e8027006c0098825008e0054415814b0fe100560098693002601443c88015018201e453388268037004c41280470036004c2ac80470d26204c0c880cc8027004c00a8007067210340094051802a03d402386930ab2025441181a3013201440864099865a004a04ac015002607641338693008e1564086819d00a30dd4412401b81fe1fc200ac01501b2004c0288095003613e407b401581d6012c06c80df002a02cc028801300660764270401581d6026406c811f07f20f0402880df0026141400a8b9f0fe1026604c80f781be1c6204cc04b0132014400981db01be138441440998096036408f805101be004c1b788251052043441182130049014606c80df00a202cc08f83f9078203dc17d8099104a20a43a387f081ef037c41580d9012a0afc06f80510166047c1fd8825105209b4051813c80a3014407580f70096036413180130e1600ca07bc0df011503ae06f882480a3037c41280df0116014407584c7002503ae06c811f07f2018c35a81450d81014606f808b04c6036408f83f715b20fe41e0821500a201f43dc825b01290386025870a81bf045c06cc93f061220b4469893f008e1dbc06c894706460dfc4a1826d01c10366025893f008e1dbc009836f09f224f447a8109074e0042044c101008d00de0a580468027177c2ff80890ca2001c01b82eb0026071c3274013811219442ff850f0b9e001c023864900c605fc1d380130352189c3aa80ff019900de2ff84af011219442ef80d90c92037c3258a670c9e011c2e780630bde00dc04a82cb0a821934131807d16b609a4191862681bf17bc03c85ce81b317fc07a86510113045c2ff404b81b20bd415c82bb05e6013404485b30095036617a804d050103562238090818b044c023408d822a011a043cb97008d012e1958964808f012c0628087000e06cc0d4817f011a03d414580470bd2183c2728388811b012c06280d50ea5021e043804a808f018c0234087824e0552025c04b01aa101c07b404b8096037c1ec404b8096031404380f50fb1021e02580c501ea03ac04380d9011a0612043c087008e012c0628a67051602fc0d9802301e61f5a075c0eb01aa0db2075c0eb0095021e043804b018a03d43f140f78bee037e09b804a811b012c09b81810bed012e062808d0366001c0d580df018a0234003817f009603541f7840703a618542f480a10c42184c306833d052206dc30d811b0402000c2eb408d8bee023407b813303b6055606a83ef018903de3c587df00961fac04680470e220284165815506aa03da0aac16107560f5c0c087dd02aa11b436280d7023600ec069899100f61f945b887d681ef0b2c3888161070230cc07b816709cd058610082050fca023c20580030fba09a408d84e282ab07840b0408d810e1f8c04387a9009602340438619010e21ac06288ab112a035415c8bab111206cc25881f6811b03542038619010f0234043861b0516011c0b18271011a05c406280f50bd205dc0aa41718bee0236023808d0516018c043813702c608b43f2408d818a03543a98179010e05c406c816303020614203808d10b6215442b8851041607840ad898309590236062800702fe012c043821b054203640b1808d1116225c0f08c1308d1023606c820b011a221412b828a811b082c12a83d1011a0f5c0ad8c32830b1f943ee87df04aa1f5a0c0c0d5129203120bcc08702e203640b180d5018a0ae43d5879d0ea61e9412a8bab0f4505c60b180d5018a0ae44a481790f4605c40f0870b0f4905c606280d5129205e43d1816302e209c40238203058e2e5408e879c82f3058c0b8827102aa0a2c023817781aa0f320b8c0c502aa021c145804701aa25243d5888b09f221b40ad8a1282c7012c3f5804b018a001c0bf80470406) (ReplayFast.packedGroup 6 0x9541368705019100ce054811d01ce03fa008c0110e82002435c803301f2076c0a6812f021900ce07c811504aa0092008c00903c21ae401d80c900ea2c6c58040098d720024008801381ee0122004c01100b204141bf8025040a047403c803f006602840808051001206ea008c0130082004403e820f04c625d412f4011808200ec02c8025023a045c008803d020201440c6845c802701640a280f7008204dc08286b900d6045c1bf8025022604ec02f811b0026048a0a2c145028f0dfc012414580b2047435c813b8486041409b820300d6045c08984bc82632bcc059412f827a004208bc06b029a00f2085c26b01f103d64eb89df036a26d2033c31f0b1d00d601a86b9081a04bc2ed4035825e10342ed812f081a045c021847101ea00d4165810b00ce2e9c0988591069a104c1414131822e010c23882f704c618cc1028bd1077e2b645878c4c825f032c0978105026223bc0bf8108826304bc06586b9051904be0658011048204bc0178a0d142a043c508412f948228ec0878a3c8253280c0178a3882330e1463c4013800a004a080c101007a077c02840478232011a087c10f008d049e0a38046823f067402341118222011a083c107008d004e0e780128083010400940f783aa004a076c1d30025039e16482088187015437e40b580aa1a6203ac0a900b207943878369025e09a4205802480ab039c03a805501860b4c09281ab0169039e35c80c300aa25a2061c6b9175a175203ac0c300ea08f2061c1c70186015416988eb0275030e0618bad01820bbc09440c380aa23ac12282db01ce229c09388c8810f2a4c54581b5143901d61b180e30d7203b404740558086015435c80f680ab010c0618055010e01d4071823e810f030c02a8043020a07f40098025040a047408f8131061607740dc83ab0702021a098c04303fa004c012811d020a09a413d8247026204da061c1fd0026010c08280c304d209ec13c8137004a0474123813187ae0e0443180468187010c2048265011e0ccc2048261008e010c16c8137055e07f40098025020a081443183bf07a608d45b84075828a09e40fe83fd135a01d409b8131018625c20a2c1fd07e502660a48046804b009404c40038006052a082c003020904d600181348253000c094413b800604ea008c003002100260018008826f000c2bb413180060caa097c0030809048e00183bc823f000c1274117800616ca089c003076104060018bfe81ff000c49840fb8006246a07cc003109903de00187448193000c46540b380061ff2054c00311c5029600188d68133000c424409780061e6204ac0030dd1023e00187248117000c4a740798006213a035c00312c5016600188e480a3000c49a403d80062542019c0030fa900c600187d2805b000c34e4025800623840188013005a10344a6802512c2117c0198011007a257c0a6817d125d00f6001801111c200b42068125120a041401180f30de900ce00187410f9d00c6001892d0cb900b6001865c804b000c5d68848800b057c0094003800a0a04001806b03b6040408b82df005a022a001c00506fe001404a874105be022c1308003047a0a541408005012a1d0416f808b04c203840518003047a0094134803101ae32140f781fb08a604fc5384031804a2b6c4214003804a01e4051800300620b7c08b808a8063000c002826100620384140403185ba083c06f86a70386014408d8157023e0fe41d48025025e06bc01880128007001410782dd0006048c001807d01ed00c60fd81b8804f056c025401f829e011a002c281022e03240128843057e0014059811f07ee2b641ff831d015e0094013883d091220fc6318c370856306404b8058800b00140ec80eb004a02a2002c0c9004a09141328031000a026427c81d5002600cc3e584e912ae237448182c5032e056c17283f907260ea431c838f06ce30f400f80fb03c600f419f80f9041a2f5a019c0b305be24542304005819200c408f80a307ee2b6408b8033000a004c19b81d50082035c5ab8b4280670094421400587f600940028b47118a04744904031819200944a58b1d07f20e4c122826511aa026427c81d50122004c1e78046805b13b404a4027804a045c34b4025804e047c1fc83c10066023c08b8027023e009407f802d00620fdc0ab80a5040a16ba052c0a500c20b0c18b40ff804a2c24140408f8432017607f80468067045c019405b92ee004a019c05d006602cc08f80a307f20fec1ea808f040a051402d87fe811f1fe4019c7ef005a098c0128409005a098c012803309da028c3dc8b5501ae2cb401d801311b231a441c405d804a045c3fd802d09f20a02012c027004a04dc089802d04c6047c1fc83a901461ee403e8b5501ae00ec56d826904ba046c02e8013011e0a02089c11702610096012811f026e045c08983fb01461fe43fd8131028b0afc0a94137822e0432012c02d05020054140811702620afc08f810d0ade044c5918205004904c6035810d02261ffa012c02d02621fcc01287f88227047c0a283f880ff044c009402d822e0b7c2ea815503b200b409b8742805b175403f806b0e4e0afc38a811f07f20f040b0802d0e4208145cd8b7b02ca0a720b0c1550baa076416f813682ab01fc38a871b04261c4a03fc161012a1754496801302aa038460280e700fe094446441618066175438b81610bc6))) (q (q (ReplayFast.packedGroup 6 0x4c03880e30d72015c0a18a4d021e292a006c00b005204940b58051024227fc0178a34801700a402180b100b601a40098add17920a1c02a807300a6038c00685f1018a002c093849f12f6024c03b809a816300a403cc10b00d303340094057801a01a404680c501621d9407881411401010e01481ab011900a6072802902d6010c4db4029811a015c20680e5135600a42f589c1011201e2014c029008103960468057081a03fa062ca9f021e2a82046c013011a03a452880c5149902360c180e5002603140468aa281cb039408681f115610436554804102f62812019c03302e903f601a808901fa02a2021c0630129000e02180028217299c0014007800e1db400141058446000a081c2f1000504065d8800281ff001c2c540fb800e1bea07cc007147d03ce003871e81e3100c00140ef800e118a074c0070eb5039e563800281cb2ba400140e3800e03a206ec0070db503661a5800281af2bec00140d586c2000a069c2d70005033e16a80028197001c3ff40c9800e179a063c0070c01030e00388308183001c41e40bf800e181205cc0070fe502d600387f88167001c3fb40ab800e1fea054c0070fe9029600386028143001c304409f800e20fa04ec007105d025e0038552812b001c2ad4091800e1582047c0070abd022e0038564810f001c4194085800e181a041c0070ab901fe003883a80fb08dc0014079800e1e4a03ac0070f2d01b6175800280d70bbc0014067800e20d2030c0070f35017e003884280bb001c4254059800e211a02bc1a90005012e003868c8093001c2e34041800e018201ec00313b60e2c4e48111139d00e6003871c806b001c0864025800e17f408385148027001c012801302d5009609489c4802f001c29b4011800e1752007c0070bf100260608007804a001c35c8016800f009435c800300220024078800f000e02fc0bf85190bea196c013c06301120e2200bc0170022002431a4025800603c400b8011000e0bac01285db137500961c68011881a0122007c0030012001c07882eb01b6003c0e38664801f000c078800901b6001c175800f038e170a007c00301e2002406d800705d6071c008800f04890046001800901b6001c0bf86b90b860424337400f8012036c130800f01c21ae42e1400f8012036c00780830b85003e00180f10012036c130816b0022008c02a8007017e05fc03f8aff07360d6c007866d004a04fc2738688804b000c003817f02d6004401180990d55004600b8667000603c400480db01ca001a007c0090106036a004c003004a002400b800f012203c400382eb002222f4031801f14d9004600180270012005c0078091029a001c07882eb0021009e00480170e9e094c31740258082003e00180f1006a001c175803d1399002601280030012008c0b58017006a001c0bf80d50a12105c5d381030b0e0ed41f1800e804b009c0048035004616b42c1802500960dfc0ad85b50006053400380f105d205fc08e825509d630fc2dc40278012005c011831f00060024011816b00c6001c0bf8219078e0e640138168804b000c0788009004600d400382eb0256150c29d814d14d900260018039081a0094003817f00be2fb40048041800603c400382eb002e01040908aba8013000c2068397078a001c0bf803f0012015a01cc003000e05fc012805f17da0e5c1e280f1017e00e405085c5007e17ca01cc003000e05fc012805f17da0e6c19d800301e2001c17580bf00ba00e402c85c48073000c07880bf000e05fc5c885f3005200e202fc2a502b2009c02ec003000e05fc2e68b910c790096001800702fe005c012805d00ce05ba02ec00302d6001c0bf839707260f1418e83b5007e16b42c18427001d00960b58017081a00942894059805226ca02bc00301e2001c17589da80a327044e2810f1385013e6298c568093000c00b80aa807b000c17589d3021e276a012c50b01e6142200bc003000e00940018bb5065a032c02d8bc915ba01b402c817315aa02d4028875101de04e413f80c301ae00f41a28049010e00ac07a8077009e00bc00b89a0807b05ac06d803d0e022b1455f805703ea036202cc32d03d201461c6804994be29b40878a64808b2a9c557810f1555010600f80370d6d00fe24e8b90807b0374371818d010900ee56e8bfa806707a400181db0265008607e8aea8007166c0018020806304641cb402d81fa0e0c1c7402585d603c2009c045149d004602e8aba8013007c01b88d48007023c00180b9000600240718055081a031c09a4009800630940a38003002200240098041188a0342009c05500260c4416c810b026d004e08281dd040a025c05980610142047416881ba801304140a38205001201ec12583d7070212a40164011820a051c1028269002600440204013820a051c1348013040a004604b80b30ed20182004c0cf055e034c020803b020a051c1028003061e0c340ee82690261000e206804b06fe1ae40128011000600240458033006200fc07c403381520474082820500660a9404f8b8d01a20ebc06b84150ee50046004800306fe009400880a5181a03ea008c025020a081412a80c904aa0a1c0ae82c900ea103c1ea83ed17b62c62001c003012a002401d86b90006022c08280a5020203ec04e84a70e0a009432c813680071ae401d8009020a00441bf8025040a009400180a10066) (ReplayFast.packedGroup 5 0xd4014804b00c60c0a006c001006a022400180c3017201f4082808701f209940638293005209a44d4400b8002002401a80890006002c06180b901aa04140bf808701f2031c0148031071d002e00480190016041400680010016041401a80cb001e025c09e802901f1003607c8001006a02240058105001a00a41c18013010900360008035070600b41cb838518f2007402e400b800200d40018059017e020c09e802901e50026004801900bd002604a8007015200e4000800300fe04140608035023e008c052800104ca00d4014811d098a038404e40038002002400b80350036002c001809500be02a4006809f0052005404e80990279006e00480a4802f00e4004c001006a006400480250046022a004c0250046005c0138009004a008403180a3058e008c053847f06e2023c0ad801a804f03bc01240098012032400c8025004200241018007014e03ec514806100520f14163815b07d50096010806314520f1c1e4839906b602b4152808902d900860b5811f0046080c446804a803f01f414d401d83c2316a009c08917360dec023400d850e001e0008007006a025404b82fd0b0a0f1c1cc804101ba0082003c001000e008c01a40078002001c01a8041030e2dcc1cb83c5081a012401f80a4800f007401e4001800205cc1968007019e000407681e9001a037c107803a801b028c0054007865a001602080bf059a041c008837f03d20204075808500f6028413581508003004c156832d12da0ad400282310002002a002c013000e1a6400982ad065a25b400280e7000e06c44ba80cd001a03d40158ac1005e0092003c013000d000600080d08027004c01940078006001a00ec01f004d00360d88a45025a003200cc0030015003600688c2800302dc000401380da0002004c001015e0022006c1e10941000e05e80010006036405b8af101ad000e0008003035601b402a80af065a0334370400b80120006000810b00850006005804f020200040218037002608ac022801d002e00340878a4b152a0a2400c401d8016040c0f4801d009a08ca000c00b020208ec10d8001138627040a08012809f010c028832d0216004c147804f01fa2702028c0790085013e03280130046013a00ec00b015e27fc4e089a3003a28d201bc00b01a600da021c00b01a601bc01bc0a30175007e00f8099015500a607b80ea801b280451b802f1385002e0098029001600340858027817200dc033400b801a002c085804300e9002e0058027065a00d2013c00d004e042c0218090804f0034085808d02fe010c06d8027013d010e00f8012801b003411d80290016023403582ad161206aa006c00d00aa)) (q (ReplayFast.packedGroup 1 0x401a8003000a05fc08f80d50105001600481090022099400f80048017000400480350112000c003800b001a0e0c04c80b3020a02d400780f90002) (ReplayFast.packedGroup 0 0xb000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16963 : (runProg 6 (evenMask 217) (s16963,get4 s16963 0) p16963).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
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
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h52 h64 h68 h76 h84 h90 h93 h100 h102 h107 h114 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u66 := (R (R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84) u100 100)
  have u72 := (R (R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84) u100 100)
  have u69 := (R u72 (R u71 Z318 71) 72)
  have u79 := (R u72 (R u71 Z320 71) 72)
  have u87 := (R u72 (R u71 Z321 71) 72)
  have u103 := (R u72 (R u71 Z322 71) 72)
  have u8 := (R u72 Z334 72)
  have u70 := (R u72 (R u71 (R u68 Z361 68) 71) 72)
  have u80 := (R u72 (R u71 (R u68 Z365 68) 71) 72)
  have u88 := (R u72 (R u71 (R u68 Z366 68) 71) 72)
  have u104 := (R u72 (R u71 (R u68 Z367 68) 71) 72)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u74 := (R u68 (R u66 (R u65 Z63 65) 66) 68)
  have u82 := (R u68 (R u66 (R u65 Z64 65) 66) 68)
  have u98 := (R u68 (R u66 (R u65 Z65 65) 66) 68)
  have u75 := (R (R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79) u107 107)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have good : Claims4 f s16963 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5608 u32 32) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z2507,(R (R (R Z7250 u28 28) u75 75) u99 99),Z2507,Z2507⟩,Z3863,(R (R Z4984 u14 14) u32 32)⟩,⟨⟨(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94),(R (R Z5678 u100 100) u107 107),(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94),(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94)⟩,⟨(R (R Z2875 u87 87) u103 103),(R Z7594 u28 28),(R (R Z2875 u87 87) u103 103),(R (R Z2875 u87 87) u103 103)⟩,(R Z4431 u32 32),(R Z5095 u84 84)⟩,⟨⟨Z1726,(R Z5777 u114 114),Z1726,Z1726⟩,(R (R Z3234 u61 61) u64 64),(R (R (R Z4734 u14 14) u22 22) u76 76),(R Z5212 u22 22)⟩,⟨⟨Z2243,(R (R Z6897 u70 70) u74 74),Z2243,Z2243⟩,Z3672,(R (R Z4852 u76 76) u102 102),(R (R Z5302 u22 22) u114 114)⟩⟩,⟨⟨⟨(R u26 Z443 26),(R (R Z5624 u32 32) u107 107),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨Z2632,(R (R (R Z7401 u28 28) u80 80) u82 82),Z2632,Z2632⟩,(R Z4011 u76 76),(R (R Z5001 u14 14) u100 100)⟩,⟨⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5695 u100 100) u114 114),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u57 Z2945 57),(R (R Z7734 u28 28) u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4491 u100 100) u114 114),(R (R Z5128 u84 84) u100 100)⟩,⟨⟨Z1897,(R (R Z5803 u107 107) u114 114),Z1897,Z1897⟩,Z3339,(R (R (R Z4755 u32 32) u76 76) u84 84),(R (R Z5243 u22 22) u32 32)⟩,⟨⟨Z2259,(R (R (R Z6990 u52 52) u70 70) u88 88),Z2259,Z2259⟩,Z3719,(R (R Z4875 u76 76) u107 107),(R (R Z5445 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u93 Z635 93),(R (R Z5641 u32 32) u114 114),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z7481 u52 52) u80 80) u104 104),(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩,(R (R Z4087 u14 14) u107 107),(R (R Z5025 u14 14) u107 107)⟩,⟨⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5715 u102 102),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z3020 57),(R (R (R Z7825 u52 52) u99 99) u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4591 u107 107),(R Z5149 u84 84)⟩,⟨⟨(R u7 Z1990 7),(R Z5827 u114 114),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3469,(R (R Z4776 u22 22) u76 76),(R (R Z5261 u22 22) u102 102)⟩,⟨⟨(R Z2321 u61 61),(R (R (R Z7129 u28 28) u74 74) u98 98),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3776,(R Z4903 u76 76),(R Z5478 u107 107)⟩⟩,⟨⟨⟨(R u1 Z827 1),(R (R Z5662 u100 100) u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u126 Z2800 126),(R (R Z7548 u82 82) u99 99),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4215 u22 22),(R (R (R Z5060 u22 22) u32 32) u84 84)⟩,⟨⟨(R u93 Z1580 93),(R Z5748 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4675 u114 114),(R Z5171 u84 84)⟩,⟨⟨(R (R (R Z2131 u73 73) u97 97) u107 107),Z5871,(R (R (R Z2131 u73 73) u97 97) u107 107),(R (R (R Z2131 u73 73) u97 97) u107 107)⟩,Z3575,(R (R Z4835 u32 32) u76 76),(R (R Z5283 u22 22) u107 107)⟩,⟨⟨Z2404,(R (R Z7178 u28 28) u75 75),Z2404,Z2404⟩,Z3825,(R (R (R Z4931 u14 14) u22 22) u114 114),(R (R (R Z5592 u32 32) u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5612 u32 32),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z2516 57),(R (R (R Z7255 u28 28) u52 52) u75 75),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3875,(R (R Z4988 u14 14) u32 32)⟩,⟨⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94),(R Z5682 u100 100),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94)⟩,⟨Z2888,(R Z7614 u99 99),Z2888,Z2888⟩,(R (R Z4445 u32 32) u114 114),(R Z5101 u84 84)⟩,⟨⟨Z1787,Z5788,Z1787,Z1787⟩,Z3257,(R (R (R Z4740 u14 14) u76 76) u102 102),(R (R Z5216 u22 22) u114 114)⟩,⟨⟨Z2247,(R (R Z6904 u70 70) u75 75),Z2247,Z2247⟩,Z3689,(R (R Z4857 u76 76) u102 102),(R Z5312 u22 22)⟩⟩,⟨⟨⟨Z503,(R Z5628 u32 32),Z503,Z503⟩,⟨Z2644,(R (R (R Z7434 u28 28) u80 80) u88 88),Z2644,Z2644⟩,(R (R Z4027 u76 76) u114 114),(R (R Z5005 u14 14) u102 102)⟩,⟨⟨(R u26 Z1296 26),(R Z5699 u100 100),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u121 Z2953 121),(R (R Z7750 u28 28) u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4511 u100 100),(R (R Z5134 u84 84) u100 100)⟩,⟨⟨Z1925,(R Z5808 u107 107),Z1925,Z1925⟩,Z3382,(R (R Z4760 u76 76) u84 84),(R (R (R Z5247 u22 22) u100 100) u102 102)⟩,⟨⟨Z2280,(R (R (R Z7029 u52 52) u70 70) u104 104),Z2280,Z2280⟩,Z3735,(R Z4881 u76 76),(R Z5449 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z702 u70 70) u80 80) u94 94),(R Z5648 u32 32),(R (R (R Z702 u70 70) u80 80) u94 94),(R (R (R Z702 u70 70) u80 80) u94 94)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z7491 u28 28) u82 82),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4103 u14 14),(R (R Z5030 u14 14) u114 114)⟩,⟨⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5722 u102 102) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z3030 57),(R (R Z7844 u52 52) u104 104),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4607 u107 107),(R Z5155 u84 84)⟩,⟨⟨Z2041,Z5837,Z2041,Z2041⟩,Z3509,(R (R Z4782 u22 22) u76 76),(R (R Z5268 u22 22) u107 107)⟩,⟨⟨Z2339,(R (R (R Z7147 u74 74) u98 98) u104 104),Z2339,Z2339⟩,Z3783,(R (R (R Z4909 u14 14) u84 84) u100 100),(R Z5497 u114 114)⟩⟩,⟨⟨⟨Z926,(R (R Z5666 u100 100) u114 114),Z926,Z926⟩,⟨Z2825,(R (R Z7557 u82 82) u104 104),Z2825,Z2825⟩,(R Z4235 u22 22),(R (R (R Z5064 u22 22) u84 84) u107 107)⟩,⟨⟨(R (R Z1604 u79 79) u87 87),(R Z5756 u107 107),(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,Z3107,(R Z4689 u114 114),(R Z5176 u84 84)⟩,⟨⟨(R (R Z2157 u46 46) u58 58),(R (R (R Z6884 u70 70) u74 74) u75 75),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3613,(R (R Z4839 u76 76) u100 100),(R Z5287 u22 22)⟩,⟨⟨Z2430,(R (R Z7212 u75 75) u82 82),Z2430,Z2430⟩,Z3830,(R (R Z4954 u14 14) u100 100),(R (R Z5596 u32 32) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5616 u32 32),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z2570,(R (R (R Z7276 u52 52) u75 75) u99 99),Z2570,Z2570⟩,Z3883,(R (R (R Z4993 u14 14) u100 100) u107 107)⟩,⟨⟨(R u7 Z1139 7),(R Z5686 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2905,Z7627,Z2905,Z2905⟩,(R Z4455 u32 32),(R (R (R Z5118 u32 32) u84 84) u107 107)⟩,⟨⟨Z1820,(R Z5793 u107 107),Z1820,Z1820⟩,(R Z3263 u125 125),(R (R Z4744 u14 14) u76 76),(R (R (R Z5235 u22 22) u32 32) u100 100)⟩,⟨⟨Z2251,(R (R (R Z6915 u52 52) u70 70) u75 75),Z2251,Z2251⟩,Z3707,(R Z4864 u76 76),(R Z5435 u32 32)⟩⟩,⟨⟨⟨Z550,(R Z5633 u32 32),Z550,Z550⟩,⟨(R Z2663 u99 99),(R (R Z7440 u80 80) u88 88),(R Z2663 u99 99),(R Z2663 u99 99)⟩,(R (R Z4049 u14 14) u84 84),(R Z5016 u14 14)⟩,⟨⟨Z1358,(R Z5704 u100 100),Z1358,Z1358⟩,⟨(R u121 Z2961 121),(R Z7763 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4539 u102 102),(R (R Z5138 u84 84) u102 102)⟩,⟨⟨(R (R Z1945 u46 46) u54 54),(R Z5814 u107 107),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3390,(R (R Z4765 u76 76) u84 84),(R (R Z5251 u22 22) u100 100)⟩,⟨⟨Z2295,(R (R Z7050 u74 74) u75 75),Z2295,Z2295⟩,Z3756,(R Z4887 u76 76),(R Z5453 u100 100)⟩⟩,⟨⟨⟨(R u7 Z714 7),(R (R Z5653 u100 100) u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z2749,(R (R Z7527 u28 28) u82 82),Z2749,Z2749⟩,(R (R Z4143 u84 84) u100 100),(R Z5034 u14 14)⟩,⟨⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5729 u102 102),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R u57 Z3034 57),Z4631,(R (R Z5160 u84 84) u107 107)⟩,⟨⟨(R Z2052 u8 8),Z5852,(R Z2052 u8 8),(R Z2052 u8 8)⟩,Z3547,(R (R (R Z4826 u32 32) u76 76) u100 100),(R Z5273 u22 22)⟩,⟨⟨(R u126 Z2377 126),(R (R Z7154 u74 74) u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3789,(R (R Z4914 u14 14) u84 84),Z5505⟩⟩,⟨⟨⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R Z5670 u100 100),(R (R (R Z967 u67 67) u81 81) u84 84),(R (R (R Z967 u67 67) u81 81) u84 84)⟩,⟨Z2836,(R (R Z7564 u52 52) u82 82),Z2836,Z2836⟩,(R Z4251 u22 22),(R (R Z5069 u22 22) u84 84)⟩,⟨⟨(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),(R Z5762 u114 114),(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128)⟩,(R Z3120 u128 128),Z4703,(R Z5186 u84 84)⟩,⟨⟨(R Z2183 u98 98),(R (R Z6888 u70 70) u74 74),(R Z2183 u98 98),(R Z2183 u98 98)⟩,Z3645,(R (R (R Z4843 u76 76) u100 100) u114 114),(R Z5291 u22 22)⟩,⟨⟨(R (R (R Z2452 u79 79) u103 103) u107 107),(R (R Z7220 u75 75) u99 99),(R (R (R Z2452 u79 79) u103 103) u107 107),(R (R (R Z2452 u79 79) u103 103) u107 107)⟩,Z3839,(R Z4959 u14 14),(R (R Z5600 u32 32) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z271 u8 8) u14 14) u22 22),(R (R Z5620 u32 32) u107 107),(R (R (R Z271 u8 8) u14 14) u22 22),(R (R (R Z271 u8 8) u14 14) u22 22)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z7290 u52 52) u75 75),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,(R (R Z3975 u14 14) u76 76),(R (R Z4997 u14 14) u100 100)⟩,⟨⟨(R (R (R Z1203 u8 8) u22 22) u32 32),(R Z5690 u100 100),(R (R (R Z1203 u8 8) u22 22) u32 32),(R (R (R Z1203 u8 8) u22 22) u32 32)⟩,⟨(R (R (R Z2929 u88 88) u104 104) u128 128),(R (R Z7694 u28 28) u88 88),(R (R (R Z2929 u88 88) u104 104) u128 128),(R (R (R Z2929 u88 88) u104 104) u128 128)⟩,(R Z4475 u100 100),(R (R Z5123 u32 32) u84 84)⟩,⟨⟨(R (R Z1844 u4 4) u52 52),(R Z5797 u107 107),(R (R Z1844 u4 4) u52 52),(R (R Z1844 u4 4) u52 52)⟩,Z3326,(R (R Z4748 u14 14) u76 76),(R (R Z5239 u22 22) u32 32)⟩,⟨⟨Z2255,(R (R Z6955 u70 70) u82 82),Z2255,Z2255⟩,Z3713,(R (R Z4869 u76 76) u107 107),(R Z5441 u32 32)⟩⟩,⟨⟨⟨(R (R Z570 u4 4) u28 28),(R Z5637 u32 32),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨(R (R Z2713 u100 100) u114 114),(R (R (R Z7448 u28 28) u80 80) u104 104),(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,(R (R Z4071 u14 14) u32 32),(R Z5020 u14 14)⟩,⟨⟨(R Z1390 u75 75),(R Z5709 u102 102),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7808 u98 98) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4563,(R (R (R Z5142 u84 84) u102 102) u114 114)⟩,⟨⟨(R u7 Z1981 7),Z5818,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3433,(R (R (R Z4772 u22 22) u76 76) u100 100),(R (R Z5256 u22 22) u100 100)⟩,⟨⟨(R (R Z2316 u46 46) u61 61),(R (R Z7091 u74 74) u82 82),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3761,(R (R Z4893 u76 76) u114 114),Z5469⟩⟩,⟨⟨⟨(R u7 Z725 7),(R (R (R Z5657 u100 100) u102 102) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z2766 u125 125),(R (R (R Z7541 u82 82) u98 98) u104 104),(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4195 u22 22),(R Z5041 u14 14)⟩,⟨⟨Z1571,(R Z5737 u102 102),Z1571,Z1571⟩,(R u121 Z3055 121),Z4655,(R (R Z5164 u84 84) u107 107)⟩,⟨⟨(R u57 Z2086 57),Z5864,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3569,(R (R Z4830 u32 32) u76 76),(R (R Z5278 u22 22) u107 107)⟩,⟨⟨(R u126 Z2390 126),(R (R Z7163 u74 74) u104 104),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3806,(R (R (R Z4926 u14 14) u22 22) u102 102),(R (R Z5588 u32 32) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z5674 u100 100) u107 107) u114 114),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨Z2853,(R (R Z7589 u28 28) u98 98),Z2853,Z2853⟩,Z4351,(R (R Z5089 u32 32) u84 84)⟩,⟨⟨(R u1 Z1678 1),Z5769,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z4719,(R Z5191 u84 84)⟩,⟨⟨Z2198,(R (R (R Z6893 u70 70) u74 74) u98 98),Z2198,Z2198⟩,Z3656,(R (R Z4847 u76 76) u100 100),(R Z5297 u22 22)⟩,⟨⟨(R (R Z2480 u46 46) u64 64),(R (R (R Z7241 u75 75) u88 88) u99 99),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3859,(R (R (R Z4980 u14 14) u32 32) u102 102),(R (R Z5604 u32 32) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5609 u32 32),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u57 Z2509 57),(R (R (R Z7252 u28 28) u75 75) u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3864,(R (R (R Z4985 u14 14) u32 32) u114 114)⟩,⟨⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R Z5679 u100 100) u107 107),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨(R (R Z2876 u87 87) u103 103),(R Z7596 u28 28),(R (R Z2876 u87 87) u103 103),(R (R Z2876 u87 87) u103 103)⟩,(R (R Z4435 u32 32) u107 107),(R (R Z5096 u84 84) u114 114)⟩,⟨⟨Z1729,(R Z5778 u114 114),Z1729,Z1729⟩,(R (R Z3235 u61 61) u64 64),(R (R Z4736 u14 14) u76 76),(R (R Z5213 u22 22) u107 107)⟩,⟨⟨Z2244,(R (R Z6898 u70 70) u74 74),Z2244,Z2244⟩,Z3674,(R (R (R Z4853 u76 76) u102 102) u114 114),(R Z5305 u22 22)⟩⟩,⟨⟨⟨(R u26 Z456 26),(R Z5625 u32 32),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R Z2634 u52 52),(R (R (R Z7409 u52 52) u80 80) u82 82),(R Z2634 u52 52),(R Z2634 u52 52)⟩,(R Z4019 u76 76),(R (R Z5002 u14 14) u102 102)⟩,⟨⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5696 u100 100) u114 114),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u57 Z2946 57),(R (R (R Z7741 u28 28) u98 98) u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4495 u100 100),(R (R (R Z5129 u84 84) u100 100) u107 107)⟩,⟨⟨(R (R (R (R Z1919 u69 69) u97 97) u102 102) u103 103),(R (R Z5805 u107 107) u114 114),(R (R (R (R Z1919 u69 69) u97 97) u102 102) u103 103),(R (R (R (R Z1919 u69 69) u97 97) u102 102) u103 103)⟩,Z3372,(R (R (R Z4756 u76 76) u84 84) u100 100),(R (R Z5244 u22 22) u32 32)⟩,⟨⟨Z2260,(R (R (R Z6993 u28 28) u70 70) u98 98),Z2260,Z2260⟩,Z3722,(R Z4876 u76 76),(R Z5446 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z647 u69 69) u73 73) u79 79),(R (R Z5642 u32 32) u114 114),(R (R (R Z647 u69 69) u73 73) u79 79),(R (R (R Z647 u69 69) u73 73) u79 79)⟩,⟨Z2719,(R Z7483 u80 80),Z2719,Z2719⟩,(R Z4091 u14 14),(R (R Z5026 u14 14) u107 107)⟩,⟨⟨(R (R Z1442 u84 84) u90 90),(R (R Z5718 u102 102) u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z3021 57),(R (R Z7828 u52 52) u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4595 u107 107),(R Z5150 u84 84)⟩,⟨⟨(R u7 Z1992 7),Z5833,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3470,(R (R Z4777 u22 22) u76 76),(R (R Z5264 u22 22) u102 102)⟩,⟨⟨Z2332,(R (R (R Z7130 u28 28) u74 74) u99 99),Z2332,Z2332⟩,Z3778,(R (R (R Z4904 u14 14) u22 22) u84 84),(R Z5479 u107 107)⟩⟩,⟨⟨⟨(R u26 Z879 26),(R (R Z5663 u100 100) u107 107),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u126 Z2807 126),(R (R Z7549 u82 82) u99 99),(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z4223 u22 22),(R (R (R Z5061 u22 22) u84 84) u100 100)⟩,⟨⟨(R u93 Z1583 93),(R Z5750 u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4679 u114 114),(R Z5173 u84 84)⟩,⟨⟨Z2136,Z5872,Z2136,Z2136⟩,Z3579,(R (R Z4836 u32 32) u76 76),(R (R Z5284 u22 22) u107 107)⟩,⟨⟨Z2405,(R (R Z7186 u52 52) u75 75),Z2405,Z2405⟩,Z3827,(R (R Z4932 u14 14) u22 22),(R (R Z5593 u32 32) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5613 u32 32),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z2518 57),(R (R Z7268 u75 75) u98 98),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3880,(R (R Z4989 u14 14) u32 32)⟩,⟨⟨(R u7 Z1132 7),(R Z5683 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7621 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z4447 u32 32) u114 114),(R (R (R Z5115 u32 32) u84 84) u100 100)⟩,⟨⟨Z1788,(R (R Z5790 u107 107) u114 114),Z1788,Z1788⟩,(R (R Z3258 u125 125) u128 128),(R (R Z4741 u14 14) u76 76),(R Z5218 u22 22)⟩,⟨⟨Z2248,(R (R (R Z6906 u70 70) u75 75) u88 88),Z2248,Z2248⟩,Z3690,(R (R Z4859 u76 76) u107 107),(R (R Z5431 u32 32) u100 100)⟩⟩,⟨⟨⟨Z514,(R Z5629 u32 32),Z514,Z514⟩,⟨Z2646,(R (R (R Z7436 u80 80) u88 88) u98 98),Z2646,Z2646⟩,(R Z4031 u76 76),(R (R Z5009 u14 14) u102 102)⟩,⟨⟨(R u30 (R u26 Z1305 26) 30),(R Z5701 u100 100),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨(R u121 Z2955 121),(R (R Z7753 u28 28) u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4523 u102 102),(R (R Z5135 u84 84) u100 100)⟩,⟨⟨Z1928,(R Z5810 u107 107),Z1928,Z1928⟩,Z3384,(R (R Z4761 u76 76) u84 84),(R (R Z5248 u22 22) u100 100)⟩,⟨⟨(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z7043 u28 28) u74 74) u75 75),(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,Z3737,(R Z4882 u76 76),(R Z5450 u100 100)⟩⟩,⟨⟨⟨(R (R (R Z703 u70 70) u74 74) u94 94),(R Z5649 u32 32),(R (R (R Z703 u70 70) u74 74) u94 94),(R (R (R Z703 u70 70) u74 74) u94 94)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R (R Z7523 u28 28) u82 82) u98 98),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4107 u14 14),(R Z5031 u14 14)⟩,⟨⟨(R u93 Z1485 93),(R (R Z5723 u102 102) u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u57 Z3031 57),(R (R Z7848 u52 52) u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4615 u107 107),(R (R Z5157 u84 84) u107 107)⟩,⟨⟨Z2042,(R Z5842 u114 114),Z2042,Z2042⟩,Z3512,(R (R Z4783 u22 22) u76 76),(R Z5269 u22 22)⟩,⟨⟨(R Z2344 u125 125),(R (R Z7148 u74 74) u98 98),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3784,(R (R Z4911 u14 14) u84 84),(R Z5498 u114 114)⟩⟩,⟨⟨⟨Z940,(R Z5667 u100 100),Z940,Z940⟩,⟨Z2826,(R (R Z7558 u82 82) u104 104),Z2826,Z2826⟩,(R Z4239 u22 22),(R (R Z5065 u22 22) u84 84)⟩,⟨⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R Z5757 u107 107),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,Z3117,(R Z4691 u114 114),(R (R Z5180 u84 84) u114 114)⟩,⟨⟨(R (R Z2159 u46 46) u58 58),(R (R Z6885 u70 70) u74 74),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3620,(R (R (R Z4840 u76 76) u100 100) u107 107),(R Z5288 u22 22)⟩,⟨⟨(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z7213 u52 52) u75 75) u82 82),(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,Z3833,(R Z4956 u14 14),(R (R Z5597 u32 32) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5617 u32 32) u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z7281 u52 52) u75 75),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3884,(R (R Z4994 u14 14) u100 100)⟩,⟨⟨(R u7 Z1146 7),(R (R Z5687 u100 100) u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2925 u104 104) u128 128),(R Z7630 u52 52),(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩,(R Z4459 u32 32),(R (R Z5119 u32 32) u84 84)⟩,⟨⟨Z1823,(R Z5794 u107 107),Z1823,Z1823⟩,Z3319,(R (R (R Z4745 u14 14) u76 76) u114 114),(R (R (R Z5236 u22 22) u32 32) u102 102)⟩,⟨⟨Z2252,(R Z6926 u70 70),Z2252,Z2252⟩,Z3708,(R Z4866 u76 76),(R (R Z5437 u32 32) u114 114)⟩⟩,⟨⟨⟨Z553,(R Z5634 u32 32),Z553,Z553⟩,⟨(R Z2664 u99 99),(R (R (R Z7442 u52 52) u80 80) u88 88),(R Z2664 u99 99),(R Z2664 u99 99)⟩,(R (R Z4051 u14 14) u84 84),(R Z5017 u14 14)⟩,⟨⟨(R Z1364 u28 28),(R Z5705 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2962 121),(R (R Z7764 u28 28) u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4555 u107 107),(R (R (R Z5139 u84 84) u102 102) u107 107)⟩,⟨⟨(R Z1946 u46 46),(R Z5815 u107 107),(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z3422,(R (R Z4766 u76 76) u84 84),(R (R (R Z5252 u22 22) u100 100) u114 114)⟩,⟨⟨Z2306,(R (R (R Z7051 u52 52) u74 74) u75 75),Z2306,Z2306⟩,Z3758,(R Z4888 u76 76),(R Z5459 u102 102)⟩⟩,⟨⟨⟨(R u7 Z716 7),(R (R (R Z5654 u100 100) u102 102) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2755,(R (R Z7528 u28 28) u82 82),Z2755,Z2755⟩,(R (R Z4147 u84 84) u102 102),(R Z5035 u14 14)⟩,⟨⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5730 u102 102),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R u121 Z3045 121),Z4635,(R (R Z5161 u84 84) u107 107)⟩,⟨⟨(R Z2053 u8 8),(R Z5855 u114 114),(R Z2053 u8 8),(R Z2053 u8 8)⟩,Z3564,(R (R (R Z4827 u32 32) u76 76) u102 102),(R Z5275 u22 22)⟩,⟨⟨(R u126 Z2380 126),(R (R (R Z7156 u52 52) u74 74) u99 99),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3801,(R (R Z4918 u14 14) u84 84),Z5506⟩⟩,⟨⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5671 u100 100),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2848,(R Z7568 u28 28),Z2848,Z2848⟩,(R Z4319 u32 32),(R (R Z5070 u22 22) u84 84)⟩,⟨⟨(R u1 Z1663 1),Z5765,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z3204 126),Z4707,(R Z5187 u84 84)⟩,⟨⟨(R (R Z2187 u74 74) u98 98),(R (R Z6889 u70 70) u74 74),(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,Z3647,(R (R Z4844 u76 76) u100 100),(R (R Z5292 u22 22) u114 114)⟩,⟨⟨Z2454,(R (R Z7222 u75 75) u104 104),Z2454,Z2454⟩,Z3840,(R (R Z4960 u14 14) u114 114),(R (R Z5601 u32 32) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R u7 Z317 7) u8 8),(R (R Z5621 u32 32) u107 107),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z2613,(R Z7322 u28 28),Z2613,Z2613⟩,(R (R Z3983 u22 22) u76 76),(R (R Z4998 u14 14) u100 100)⟩,⟨⟨(R (R Z1205 u8 8) u22 22),(R Z5691 u100 100),(R (R Z1205 u8 8) u22 22),(R (R Z1205 u8 8) u22 22)⟩,⟨(R (R (R Z2930 u88 88) u104 104) u128 128),(R (R Z7723 u88 88) u104 104),(R (R (R Z2930 u88 88) u104 104) u128 128),(R (R (R Z2930 u88 88) u104 104) u128 128)⟩,(R (R Z4477 u100 100) u107 107),(R (R Z5124 u32 32) u84 84)⟩,⟨⟨Z1871,(R Z5800 u107 107),Z1871,Z1871⟩,Z3333,(R (R Z4749 u14 14) u76 76),(R (R Z5240 u22 22) u32 32)⟩,⟨⟨Z2256,(R (R Z6956 u70 70) u82 82),Z2256,Z2256⟩,Z3715,(R (R (R Z4870 u76 76) u107 107) u114 114),(R Z5442 u32 32)⟩⟩,⟨⟨⟨Z599,(R (R Z5638 u32 32) u114 114),Z599,Z599⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z7466 u52 52) u80 80) u98 98),(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩,(R (R Z4075 u14 14) u100 100),(R (R Z5022 u14 14) u107 107)⟩,⟨⟨(R Z1391 u75 75),(R Z5710 u102 102),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R (R Z7810 u52 52) u98 98) u104 104),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4571,(R (R Z5145 u84 84) u102 102)⟩,⟨⟨(R u7 Z1984 7),Z5820,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3439,(R (R (R Z4773 u22 22) u76 76) u102 102),(R (R Z5257 u22 22) u100 100)⟩,⟨⟨(R (R Z2318 u46 46) u61 61),(R (R (R Z7093 u52 52) u74 74) u82 82),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3762,(R Z4899 u76 76),Z5471⟩⟩,⟨⟨⟨Z765,(R (R Z5659 u100 100) u102 102),Z765,Z765⟩,⟨(R Z2767 u125 125),(R (R Z7542 u82 82) u98 98),(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R (R Z4203 u22 22) u32 32),(R (R Z5044 u14 14) u114 114)⟩,⟨⟨Z1572,(R (R Z5741 u102 102) u114 114),Z1572,Z1572⟩,(R u121 Z3057 121),Z4659,(R Z5168 u84 84)⟩,⟨⟨(R u57 Z2089 57),Z5866,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3570,(R (R (R Z4832 u32 32) u76 76) u114 114),(R (R (R Z5279 u22 22) u107 107) u114 114)⟩,⟨⟨(R u126 Z2393 126),(R (R (R Z7165 u52 52) u74 74) u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3808,(R (R Z4927 u14 14) u22 22),(R (R (R Z5589 u32 32) u100 100) u107 107)⟩⟩,⟨⟨⟨Z1023,(R (R Z5675 u100 100) u107 107),Z1023,Z1023⟩,⟨Z2856,(R (R Z7590 u28 28) u99 99),Z2856,Z2856⟩,Z4363,(R (R Z5090 u84 84) u100 100)⟩,⟨⟨Z1717,Z5771,Z1717,Z1717⟩,Z3211,Z4723,(R (R Z5209 u22 22) u32 32)⟩,⟨⟨Z2207,(R (R (R Z6894 u70 70) u74 74) u99 99),Z2207,Z2207⟩,Z3658,(R (R Z4848 u76 76) u100 100),(R (R Z5299 u22 22) u114 114)⟩,⟨⟨(R (R Z2503 u80 80) u128 128),(R (R (R Z7243 u75 75) u88 88) u104 104),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3860,(R (R Z4981 u14 14) u32 32),(R (R Z5605 u32 32) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5610 u32 32),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z2512 57),(R (R Z7253 u28 28) u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3866,(R (R Z4986 u14 14) u32 32)⟩,⟨⟨(R (R (R Z1126 u70 70) u88 88) u94 94),(R Z5680 u100 100),(R (R (R Z1126 u70 70) u88 88) u94 94),(R (R (R Z1126 u70 70) u88 88) u94 94)⟩,⟨(R (R Z2877 u87 87) u103 103),(R (R Z7605 u98 98) u99 99),(R (R Z2877 u87 87) u103 103),(R (R Z2877 u87 87) u103 103)⟩,(R Z4439 u32 32),(R Z5097 u84 84)⟩,⟨⟨(R Z1734 u2 2),Z5784,(R Z1734 u2 2),(R Z1734 u2 2)⟩,Z3255,(R (R (R Z4738 u14 14) u32 32) u76 76),(R Z5214 u22 22)⟩,⟨⟨Z2245,(R (R (R Z6899 u52 52) u70 70) u74 74),Z2245,Z2245⟩,Z3675,(R (R Z4855 u76 76) u102 102),(R Z5308 u22 22)⟩⟩,⟨⟨⟨Z497,(R (R Z5626 u32 32) u114 114),Z497,Z497⟩,⟨(R Z2635 u52 52),(R (R Z7413 u28 28) u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4023 u76 76),(R (R (R Z5003 u14 14) u102 102) u107 107)⟩,⟨⟨(R u30 (R u26 Z1293 26) 30),(R (R Z5697 u100 100) u114 114),(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨(R u57 Z2947 57),(R (R (R Z7743 u28 28) u98 98) u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4499 u100 100),(R (R Z5131 u84 84) u100 100)⟩,⟨⟨(R (R (R (R Z1920 u69 69) u97 97) u102 102) u103 103),(R (R Z5806 u107 107) u114 114),(R (R (R (R Z1920 u69 69) u97 97) u102 102) u103 103),(R (R (R (R Z1920 u69 69) u97 97) u102 102) u103 103)⟩,Z3373,(R (R (R Z4757 u76 76) u84 84) u102 102),(R (R Z5245 u22 22) u32 32)⟩,⟨⟨Z2261,(R Z7024 u70 70),Z2261,Z2261⟩,Z3724,(R Z4879 u76 76),(R Z5447 u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z699 u70 70) u74 74) u80 80) u94 94),(R Z5645 u32 32),(R (R (R (R Z699 u70 70) u74 74) u80 80) u94 94),(R (R (R (R Z699 u70 70) u74 74) u80 80) u94 94)⟩,⟨Z2731,(R (R Z7486 u52 52) u80 80),Z2731,Z2731⟩,(R Z4095 u14 14),(R (R Z5027 u14 14) u107 107)⟩,⟨⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5719 u102 102) u107 107) u114 114),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u57 Z3022 57),(R (R Z7830 u52 52) u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4599 u107 107) u114 114),(R (R Z5151 u84 84) u114 114)⟩,⟨⟨(R u7 Z1997 7),Z5834,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3501,(R (R (R Z4778 u22 22) u76 76) u114 114),(R (R Z5266 u22 22) u102 102)⟩,⟨⟨Z2334,(R (R (R Z7132 u28 28) u74 74) u104 104),Z2334,Z2334⟩,Z3780,(R (R Z4906 u14 14) u84 84),Z5484⟩⟩,⟨⟨⟨Z921,(R Z5664 u100 100),Z921,Z921⟩,⟨(R u126 Z2813 126),(R (R (R Z7550 u52 52) u82 82) u99 99),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4227 u22 22),(R (R (R Z5062 u22 22) u84 84) u102 102)⟩,⟨⟨Z1586,(R Z5752 u102 102),Z1586,Z1586⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4683 u114 114),(R Z5174 u84 84)⟩,⟨⟨Z2138,(R (R Z6114 u74 74) u82 82),Z2138,Z2138⟩,Z3608,(R (R Z4837 u32 32) u76 76),(R Z5285 u22 22)⟩,⟨⟨Z2407,(R (R Z7189 u75 75) u80 80),Z2407,Z2407⟩,Z3828,(R (R Z4935 u14 14) u22 22),(R (R Z5594 u32 32) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5614 u32 32),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z2525 57),(R (R (R Z7270 u52 52) u75 75) u98 98),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3881,(R (R (R Z4991 u14 14) u100 100) u102 102)⟩,⟨⟨(R u7 Z1135 7),(R Z5684 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7623 u104 104),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4451 u32 32),(R (R (R Z5116 u32 32) u84 84) u102 102)⟩,⟨⟨Z1791,(R Z5791 u107 107),Z1791,Z1791⟩,(R (R Z3259 u125 125) u128 128),(R (R (R Z4742 u14 14) u76 76) u107 107),(R Z5220 u22 22)⟩,⟨⟨Z2249,(R (R (R Z6907 u28 28) u70 70) u75 75),Z2249,Z2249⟩,Z3691,(R Z4861 u76 76),(R Z5433 u32 32)⟩⟩,⟨⟨⟨Z515,(R Z5630 u32 32),Z515,Z515⟩,⟨(R Z2660 u99 99),(R (R (R Z7437 u80 80) u88 88) u99 99),(R Z2660 u99 99),(R Z2660 u99 99)⟩,(R Z4035 u76 76),(R Z5013 u14 14)⟩,⟨⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5702 u100 100),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u121 Z2956 121),(R (R Z7759 u28 28) u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4531 u102 102) u114 114),(R (R Z5136 u84 84) u100 100)⟩,⟨⟨Z1931,(R Z5811 u107 107),Z1931,Z1931⟩,Z3385,(R (R (R Z4762 u76 76) u84 84) u114 114),(R (R (R Z5249 u22 22) u100 100) u107 107)⟩,⟨⟨(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z7046 u74 74) u75 75) u99 99),(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,Z3738,(R (R Z4883 u76 76) u114 114),(R Z5451 u100 100)⟩⟩,⟨⟨⟨(R (R (R (R Z704 u70 70) u74 74) u80 80) u94 94),(R Z5650 u32 32),(R (R (R (R Z704 u70 70) u74 74) u80 80) u94 94),(R (R (R (R Z704 u70 70) u74 74) u80 80) u94 94)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R (R Z7524 u28 28) u82 82) u99 99),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,(R Z4115 u14 14),(R Z5032 u14 14)⟩,⟨⟨(R u93 Z1487 93),(R (R Z5724 u102 102) u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u57 Z3032 57),(R Z7852 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4623,(R (R Z5158 u84 84) u107 107)⟩,⟨⟨Z2044,Z5848,Z2044,Z2044⟩,Z3545,(R (R Z4801 u76 76) u100 100),(R Z5270 u22 22)⟩,⟨⟨(R Z2345 u125 125),(R (R (R Z7150 u52 52) u74 74) u98 98),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3786,(R (R (R Z4912 u14 14) u84 84) u107 107),Z5501⟩⟩,⟨⟨⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R Z5668 u100 100),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87)⟩,⟨Z2827,(R (R (R Z7559 u52 52) u82 82) u104 104),Z2827,Z2827⟩,(R Z4243 u22 22),(R (R Z5066 u22 22) u84 84)⟩,⟨⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5759 u107 107),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,(R Z3118 u128 128),Z4695,(R (R Z5181 u84 84) u114 114)⟩,⟨⟨(R (R Z2161 u46 46) u58 58),(R (R (R Z6886 u70 70) u74 74) u80 80),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3633,(R (R Z4841 u76 76) u100 100),(R Z5289 u22 22)⟩,⟨⟨(R (R Z2450 u79 79) u107 107),(R (R Z7217 u28 28) u75 75),(R (R Z2450 u79 79) u107 107),(R (R Z2450 u79 79) u107 107)⟩,Z3835,(R (R Z4957 u14 14) u107 107),(R (R Z5598 u32 32) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5618 u32 32) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z7285 u52 52) u75 75) u104 104),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3885,(R (R Z4995 u14 14) u100 100)⟩,⟨⟨(R u7 Z1148 7),(R Z5688 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2926 u88 88) u128 128),(R (R (R Z7689 u28 28) u88 88) u98 98),(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩,(R Z4463 u32 32),(R (R Z5120 u32 32) u84 84)⟩,⟨⟨Z1829,(R Z5795 u107 107),Z1829,Z1829⟩,Z3321,(R (R Z4746 u14 14) u76 76),(R (R Z5237 u22 22) u32 32)⟩,⟨⟨Z2253,(R (R (R Z6935 u70 70) u80 80) u88 88),Z2253,Z2253⟩,Z3710,(R Z4867 u76 76),(R Z5439 u32 32)⟩⟩,⟨⟨⟨Z559,(R Z5635 u32 32),Z559,Z559⟩,⟨(R Z2665 u99 99),(R (R (R Z7445 u28 28) u80 80) u98 98),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R (R Z4055 u14 14) u22 22),(R Z5018 u14 14)⟩,⟨⟨(R Z1365 u28 28),(R Z5706 u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2963 121),(R (R (R Z7801 u52 52) u98 98) u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4559,(R (R Z5140 u84 84) u102 102)⟩,⟨⟨(R (R Z1948 u46 46) u54 54),(R Z5816 u107 107),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z3425,(R (R Z4767 u76 76) u84 84),(R (R Z5254 u22 22) u100 100)⟩,⟨⟨Z2310,(R (R Z7066 u52 52) u74 74),Z2310,Z2310⟩,Z3759,(R (R Z4890 u76 76) u114 114),(R Z5462 u102 102)⟩⟩,⟨⟨⟨(R u7 Z720 7),(R (R Z5655 u100 100) u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2758,(R (R (R Z7529 u28 28) u52 52) u82 82),Z2758,Z2758⟩,(R Z4159 u84 84),(R Z5037 u14 14)⟩,⟨⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5732 u102 102) u114 114),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R u121 Z3046 121),Z4643,(R (R Z5162 u84 84) u107 107)⟩,⟨⟨(R Z2055 u8 8),(R Z5858 u114 114),(R Z2055 u8 8),(R Z2055 u8 8)⟩,Z3566,(R (R Z4828 u32 32) u76 76),(R Z5276 u22 22)⟩,⟨⟨(R u126 Z2384 126),(R (R Z7158 u74 74) u104 104),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3803,(R (R (R Z4924 u14 14) u22 22) u32 32),Z5508⟩⟩,⟨⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R (R Z5672 u100 100) u107 107),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨Z2851,(R (R Z7578 u28 28) u88 88),Z2851,Z2851⟩,Z4339,(R (R Z5071 u22 22) u84 84)⟩,⟨⟨(R u1 Z1666 1),Z5766,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z3205 126),Z4711,(R Z5188 u84 84)⟩,⟨⟨(R (R Z2188 u74 74) u98 98),(R (R (R Z6890 u70 70) u74 74) u88 88),(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,Z3649,(R (R Z4845 u76 76) u100 100),(R Z5294 u22 22)⟩,⟨⟨Z2463,(R Z7223 u75 75),Z2463,Z2463⟩,Z3854,(R Z4963 u14 14),(R (R (R Z5602 u32 32) u102 102) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z389 1),(R (R Z5622 u32 32) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z2626,(R Z7330 u52 52),Z2626,Z2626⟩,(R (R Z4003 u76 76) u100 100),(R (R Z4999 u14 14) u100 100)⟩,⟨⟨(R (R Z1207 u8 8) u32 32),(R Z5692 u100 100),(R (R Z1207 u8 8) u32 32),(R (R Z1207 u8 8) u32 32)⟩,⟨(R u57 Z2939 57),(R Z7727 u88 88),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4479 u100 100) u107 107),(R (R Z5125 u32 32) u84 84)⟩,⟨⟨Z1879,(R Z5801 u107 107),Z1879,Z1879⟩,Z3335,(R (R Z4750 u14 14) u76 76),(R (R (R Z5241 u22 22) u32 32) u114 114)⟩,⟨⟨Z2257,(R (R Z6961 u28 28) u70 70),Z2257,Z2257⟩,Z3716,(R (R Z4871 u76 76) u107 107),(R (R Z5443 u100 100) u102 102)⟩⟩,⟨⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5639 u32 32) u114 114),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z7472 u52 52) u80 80) u99 99),(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩,(R (R Z4079 u14 14) u102 102),(R (R (R Z5023 u14 14) u107 107) u114 114)⟩,⟨⟨(R Z1393 u75 75),(R (R Z5711 u102 102) u114 114),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z3018,(R (R Z7813 u52 52) u98 98),Z3018,Z3018⟩,Z4575,(R (R Z5146 u84 84) u102 102)⟩,⟨⟨(R u7 Z1986 7),Z5821,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3441,(R (R Z4774 u22 22) u76 76),(R (R (R Z5259 u22 22) u102 102) u107 107)⟩,⟨⟨(R (R Z2319 u46 46) u61 61),(R Z7103 u74 74),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3763,(R Z4900 u76 76),(R Z5473 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z779 u8 8) u14 14) u32 32),(R (R Z5660 u100 100) u102 102),(R (R (R Z779 u8 8) u14 14) u32 32),(R (R (R Z779 u8 8) u14 14) u32 32)⟩,⟨(R Z2769 u125 125),(R (R Z7543 u82 82) u98 98),(R Z2769 u125 125),(R Z2769 u125 125)⟩,(R (R Z4207 u22 22) u100 100),(R Z5052 u14 14)⟩,⟨⟨(R (R Z1574 u29 29) u32 32),(R (R Z5742 u102 102) u114 114),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,(R u121 Z3059 121),Z4667,(R Z5169 u84 84)⟩,⟨⟨(R u57 Z2095 57),Z5868,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3572,(R (R Z4833 u32 32) u76 76),(R (R Z5280 u22 22) u107 107)⟩,⟨⟨Z2401,(R Z7167 u74 74),Z2401,Z2401⟩,Z3823,(R (R (R Z4928 u14 14) u22 22) u107 107),(R (R Z5590 u32 32) u100 100)⟩⟩,⟨⟨⟨(R u93 Z1058 93),(R (R Z5676 u100 100) u107 107),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2862,(R Z7591 u28 28),Z2862,Z2862⟩,(R (R Z4421 u32 32) u100 100),(R (R Z5091 u84 84) u102 102)⟩,⟨⟨Z1723,Z5772,Z1723,Z1723⟩,(R (R Z3232 u61 61) u64 64),Z4731,(R (R Z5210 u22 22) u100 100)⟩,⟨⟨Z2212,(R (R Z6895 u70 70) u74 74),Z2212,Z2212⟩,Z3663,(R (R Z4849 u76 76) u102 102),(R (R Z5300 u22 22) u114 114)⟩,⟨⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R Z7244 u75 75) u88 88),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,Z3861,(R (R (R Z4982 u14 14) u32 32) u107 107),(R (R Z5606 u32 32) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z5611 u32 32) u114 114),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,⟨(R u57 Z2515 57),(R (R Z7254 u28 28) u75 75),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3868,(R (R Z4987 u14 14) u32 32)⟩,⟨⟨(R (R (R Z1127 u70 70) u82 82) u94 94),(R (R Z5681 u100 100) u114 114),(R (R (R Z1127 u70 70) u82 82) u94 94),(R (R (R Z1127 u70 70) u82 82) u94 94)⟩,⟨Z2878,(R Z7608 u98 98),Z2878,Z2878⟩,(R Z4443 u32 32),(R Z5099 u84 84)⟩,⟨⟨Z1773,Z5785,Z1773,Z1773⟩,Z3256,(R (R (R Z4739 u14 14) u76 76) u100 100),(R Z5215 u22 22)⟩,⟨⟨Z2246,(R (R Z6900 u70 70) u74 74),Z2246,Z2246⟩,Z3677,(R (R Z4856 u76 76) u102 102),(R Z5309 u22 22)⟩⟩,⟨⟨⟨Z500,(R Z5627 u32 32),Z500,Z500⟩,⟨Z2640,(R (R Z7421 u52 52) u80 80),Z2640,Z2640⟩,(R (R Z4025 u76 76) u114 114),(R (R Z5004 u14 14) u102 102)⟩,⟨⟨(R u30 (R u26 Z1294 26) 30),(R Z5698 u100 100),(R u30 (R u26 Z1294 26) 30),(R u30 (R u26 Z1294 26) 30)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7747 u28 28) u98 98),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4503 u100 100),(R (R (R Z5132 u84 84) u100 100) u114 114)⟩,⟨⟨(R (R (R Z1922 u69 69) u97 97) u102 102),(R Z5807 u107 107),(R (R (R Z1922 u69 69) u97 97) u102 102),(R (R (R Z1922 u69 69) u97 97) u102 102)⟩,Z3380,(R (R Z4758 u76 76) u84 84),(R (R Z5246 u22 22) u32 32)⟩,⟨⟨Z2262,(R (R Z7027 u70 70) u104 104),Z2262,Z2262⟩,Z3733,(R Z4880 u76 76),(R (R Z5448 u100 100) u114 114)⟩⟩,⟨⟨⟨(R (R (R Z701 u74 74) u80 80) u94 94),(R Z5646 u32 32),(R (R (R Z701 u74 74) u80 80) u94 94),(R (R (R Z701 u74 74) u80 80) u94 94)⟩,⟨Z2738,(R (R Z7488 u52 52) u80 80),Z2738,Z2738⟩,(R (R Z4099 u14 14) u114 114),(R Z5029 u14 14)⟩,⟨⟨(R (R Z1445 u76 76) u84 84),(R (R Z5720 u102 102) u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u57 Z3029 57),(R Z7842 u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4603 u107 107),(R Z5154 u84 84)⟩,⟨⟨Z2035,Z5835,Z2035,Z2035⟩,Z3505,(R (R Z4780 u22 22) u76 76),(R (R Z5267 u22 22) u102 102)⟩,⟨⟨Z2336,(R (R Z7146 u74 74) u98 98),Z2336,Z2336⟩,Z3782,(R (R (R Z4908 u14 14) u32 32) u84 84),Z5485⟩⟩,⟨⟨⟨Z924,(R Z5665 u100 100),Z924,Z924⟩,⟨(R (R Z2821 u102 102) u114 114),(R Z7554 u82 82),(R (R Z2821 u102 102) u114 114),(R (R Z2821 u102 102) u114 114)⟩,(R (R Z4231 u22 22) u114 114),(R (R Z5063 u22 22) u84 84)⟩,⟨⟨(R u93 Z1592 93),(R Z5754 u107 107),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4687 u114 114),(R Z5175 u84 84)⟩,⟨⟨Z2145,(R (R Z6562 u28 28) u52 52),Z2145,Z2145⟩,Z3611,(R (R (R Z4838 u76 76) u100 100) u102 102),(R (R Z5286 u22 22) u114 114)⟩,⟨⟨Z2413,(R (R Z7211 u75 75) u82 82),Z2413,Z2413⟩,Z3829,(R (R Z4953 u14 14) u32 32),(R (R Z5595 u32 32) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5615 u32 32),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z2544 121),(R (R Z7274 u75 75) u99 99),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3882,(R (R Z4992 u14 14) u100 100)⟩,⟨⟨(R u7 Z1137 7),(R Z5685 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z7625 u52 52) u104 104),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4453 u32 32),(R (R Z5117 u32 32) u84 84)⟩,⟨⟨Z1819,(R Z5792 u107 107),Z1819,Z1819⟩,(R (R Z3260 u125 125) u128 128),(R (R Z4743 u14 14) u76 76),(R Z5221 u22 22)⟩,⟨⟨Z2250,(R (R Z6913 u70 70) u75 75),Z2250,Z2250⟩,Z3696,(R (R Z4862 u76 76) u114 114),(R (R Z5434 u32 32) u107 107)⟩⟩,⟨⟨⟨Z547,(R (R Z5632 u32 32) u114 114),Z547,Z547⟩,⟨(R Z2662 u99 99),(R (R (R Z7439 u80 80) u88 88) u104 104),(R Z2662 u99 99),(R Z2662 u99 99)⟩,(R Z4043 u76 76),(R (R Z5015 u14 14) u114 114)⟩,⟨⟨Z1341,(R Z5703 u100 100),Z1341,Z1341⟩,⟨(R u121 Z2957 121),(R (R Z7762 u28 28) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4535 u102 102),(R (R Z5137 u84 84) u100 100)⟩,⟨⟨Z1937,(R Z5812 u107 107),Z1937,Z1937⟩,Z3388,(R (R Z4764 u76 76) u84 84),(R (R Z5250 u22 22) u100 100)⟩,⟨⟨(R (R Z2294 u76 76) u100 100),(R (R Z7049 u74 74) u75 75),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3739,(R Z4886 u76 76),(R Z5452 u100 100)⟩⟩,⟨⟨⟨(R u7 Z710 7),(R Z5652 u32 32),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R (R Z7526 u28 28) u82 82) u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,(R (R Z4139 u32 32) u84 84),(R Z5033 u14 14)⟩,⟨⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5725 u102 102),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,(R u57 Z3033 57),(R Z4627 u114 114),(R (R (R Z5159 u84 84) u107 107) u114 114)⟩,⟨⟨Z2047,Z5850,Z2047,Z2047⟩,Z3546,(R Z4811 u76 76),(R (R Z5271 u22 22) u114 114)⟩,⟨⟨(R Z2346 u125 125),(R (R (R Z7153 u74 74) u99 99) u104 104),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3787,(R (R Z4913 u14 14) u84 84),Z5504⟩⟩,⟨⟨⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R Z5669 u100 100),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87)⟩,⟨Z2830,(R Z7561 u82 82),Z2830,Z2830⟩,(R Z4247 u22 22),(R (R (R Z5067 u22 22) u84 84) u114 114)⟩,⟨⟨(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R Z5760 u107 107),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128)⟩,(R Z3119 u128 128),Z4699,(R Z5185 u84 84)⟩,⟨⟨(R (R Z2162 u46 46) u58 58),(R (R (R Z6887 u70 70) u74 74) u82 82),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3644,(R (R Z4842 u76 76) u100 100),(R Z5290 u22 22)⟩,⟨⟨(R (R Z2451 u79 79) u103 103),(R (R Z7219 u75 75) u98 98),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3837,(R Z4958 u14 14),(R (R (R Z5599 u32 32) u102 102) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z268 u2 2) u8 8) u14 14) u22 22),(R (R (R Z5619 u32 32) u107 107) u114 114),(R (R (R (R Z268 u2 2) u8 8) u14 14) u22 22),(R (R (R (R Z268 u2 2) u8 8) u14 14) u22 22)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7287 u75 75),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R (R Z3973 u14 14) u76 76),(R (R (R Z4996 u14 14) u100 100) u114 114)⟩,⟨⟨Z1189,(R Z5689 u100 100),Z1189,Z1189⟩,⟨(R (R (R Z2928 u88 88) u104 104) u128 128),(R (R (R Z7692 u28 28) u88 88) u104 104),(R (R (R Z2928 u88 88) u104 104) u128 128),(R (R (R Z2928 u88 88) u104 104) u128 128)⟩,(R Z4467 u32 32),(R (R (R Z5121 u32 32) u84 84) u114 114)⟩,⟨⟨(R Z1839 u52 52),(R (R Z5796 u107 107) u114 114),(R Z1839 u52 52),(R Z1839 u52 52)⟩,Z3325,(R (R Z4747 u14 14) u76 76),(R (R (R Z5238 u22 22) u32 32) u107 107)⟩,⟨⟨Z2254,(R (R (R Z6944 u52 52) u70 70) u80 80),Z2254,Z2254⟩,Z3712,(R (R Z4868 u76 76) u107 107),(R Z5440 u32 32)⟩⟩,⟨⟨⟨(R Z569 u28 28),(R Z5636 u32 32),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z2697,(R (R (R Z7446 u28 28) u80 80) u99 99),Z2697,Z2697⟩,(R Z4063 u14 14),(R Z5019 u14 14)⟩,⟨⟨Z1372,(R Z5707 u100 100),Z1372,Z1372⟩,⟨(R (R u121 Z2964 121) u125 125),(R (R Z7802 u98 98) u99 99),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4561,(R (R Z5141 u84 84) u102 102)⟩,⟨⟨(R (R Z1949 u46 46) u54 54),(R Z5817 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3427,(R (R (R Z4771 u22 22) u32 32) u76 76),(R (R Z5255 u22 22) u100 100)⟩,⟨⟨Z2313,(R (R (R Z7085 u28 28) u74 74) u82 82),Z2313,Z2313⟩,Z3760,(R (R Z4892 u76 76) u114 114),Z5466⟩⟩,⟨⟨⟨(R u7 Z723 7),(R (R Z5656 u100 100) u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2761,(R (R Z7530 u28 28) u82 82),Z2761,Z2761⟩,(R Z4163 u84 84),(R Z5039 u14 14)⟩,⟨⟨Z1553,(R Z5736 u102 102),Z1553,Z1553⟩,(R u121 Z3048 121),(R Z4651 u114 114),(R (R Z5163 u84 84) u107 107)⟩,⟨⟨Z2083,(R Z5859 u114 114),Z2083,Z2083⟩,Z3568,(R (R (R Z4829 u32 32) u76 76) u107 107),(R (R Z5277 u22 22) u107 107)⟩,⟨⟨(R u126 Z2386 126),(R (R Z7161 u52 52) u74 74),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3805,(R (R (R Z4925 u14 14) u22 22) u100 100),(R (R (R Z5587 u32 32) u100 100) u102 102)⟩⟩,⟨⟨⟨Z971,(R (R Z5673 u100 100) u107 107),Z971,Z971⟩,⟨Z2852,(R Z7588 u28 28),Z2852,Z2852⟩,Z4343,(R (R Z5072 u22 22) u84 84)⟩,⟨⟨(R u1 Z1672 1),(R Z5768 u114 114),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u126 Z3207 126),Z4715,(R Z5190 u84 84)⟩,⟨⟨Z2196,(R (R (R Z6891 u28 28) u70 70) u74 74),Z2196,Z2196⟩,Z3653,(R (R Z4846 u76 76) u100 100),(R Z5296 u22 22)⟩,⟨⟨(R (R Z2475 u46 46) u64 64),(R (R (R Z7240 u75 75) u88 88) u98 98),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3858,(R (R (R Z4979 u14 14) u32 32) u100 100),(R (R Z5603 u32 32) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z392 1),(R (R Z5623 u32 32) u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z2629,(R Z7359 u28 28),Z2629,Z2629⟩,(R (R Z4007 u76 76) u102 102),(R (R Z5000 u14 14) u100 100)⟩,⟨⟨Z1235,(R (R Z5694 u100 100) u114 114),Z1235,Z1235⟩,⟨(R u57 Z2940 57),(R (R Z7733 u28 28) u98 98),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4487 u100 100),(R (R (R Z5127 u84 84) u100 100) u102 102)⟩,⟨⟨Z1893,(R (R Z5802 u107 107) u114 114),Z1893,Z1893⟩,Z3337,(R (R (R Z4751 u22 22) u76 76) u84 84),(R (R Z5242 u22 22) u32 32)⟩,⟨⟨Z2258,(R Z6976 u70 70),Z2258,Z2258⟩,Z3718,(R (R Z4874 u76 76) u107 107),(R Z5444 u100 100)⟩⟩,⟨⟨⟨(R Z625 u29 29),(R (R Z5640 u32 32) u114 114),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R (R Z2717 u84 84) u100 100),(R (R Z7477 u52 52) u80 80),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,(R Z4083 u14 14),(R (R Z5024 u14 14) u107 107)⟩,⟨⟨Z1427,(R Z5714 u102 102),Z1427,Z1427⟩,⟨(R u57 Z3019 57),(R (R Z7821 u52 52) u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4583,(R (R Z5148 u84 84) u107 107)⟩,⟨⟨(R u7 Z1987 7),(R Z5826 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3445,(R (R (R Z4775 u22 22) u76 76) u107 107),(R (R Z5260 u22 22) u102 102)⟩,⟨⟨(R (R Z2320 u46 46) u61 61),(R (R Z7124 u74 74) u88 88),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3775,(R Z4901 u76 76),(R Z5474 u107 107)⟩⟩,⟨⟨⟨(R u1 Z814 1),(R (R Z5661 u100 100) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z2770 u125 125),(R (R (R Z7544 u52 52) u82 82) u98 98),(R Z2770 u125 125),(R Z2770 u125 125)⟩,(R (R Z4211 u22 22) u102 102),(R (R Z5058 u22 22) u84 84)⟩,⟨⟨(R (R Z1577 u29 29) u32 32),(R Z5745 u102 102),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,Z3071,Z4671,(R Z5170 u84 84)⟩,⟨⟨(R u121 Z2115 121),Z5869,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3574,(R (R Z4834 u32 32) u76 76),(R (R Z5281 u22 22) u107 107)⟩,⟨⟨Z2402,(R (R Z7170 u52 52) u74 74),Z2402,Z2402⟩,Z3824,(R (R Z4929 u14 14) u22 22),(R (R Z5591 u32 32) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z1072 u69 69) u81 81) u87 87),(R (R Z5677 u100 100) u107 107),(R (R (R Z1072 u69 69) u81 81) u87 87),(R (R (R Z1072 u69 69) u81 81) u87 87)⟩,⟨(R (R Z2874 u87 87) u103 103),(R (R Z7592 u28 28) u104 104),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,(R (R Z4423 u32 32) u100 100),(R Z5094 u84 84)⟩,⟨⟨Z1724,Z5773,Z1724,Z1724⟩,(R (R Z3233 u61 61) u64 64),(R (R (R Z4733 u14 14) u76 76) u84 84),(R (R Z5211 u22 22) u102 102)⟩,⟨⟨Z2242,(R (R (R Z6896 u70 70) u74 74) u104 104),Z2242,Z2242⟩,Z3671,(R (R (R Z4850 u76 76) u102 102) u107 107),(R (R Z5301 u22 22) u114 114)⟩,⟨⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z7249 u28 28) u75 75) u98 98),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,Z3862,(R (R Z4983 u14 14) u32 32),(R (R Z5607 u32 32) u102 102)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16963 ok16963)
